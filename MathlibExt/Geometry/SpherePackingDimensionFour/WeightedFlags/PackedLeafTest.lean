/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.IntegralTestColumn

/-!
# The integral test on a packed tensor of lower bounds

A tensor of Bernstein coefficients in `(η, ·)` is packed into one natural number: `n + 1` slabs of
`K` lanes of `w` bits, lane `i * K + c` holding entry `(i, c)` (index `i` of `η`, column `c`)
plus a bias `β`. The lanes are lower bounds: `lane − β ≤ S · dᵢ` for the true *normalized*
coefficients `dᵢ` of `g(η) = Σᵢ C(n,i) dᵢ ηⁱ(1−η)ⁿ⁻ⁱ`, as rounded-down de Casteljau steps
produce them (`MathlibExt.RingTheory.Polynomial.PackedDeCasteljau`).

* `laneAt w x i` reads lane `i`; `lanesDC` reads the first `k` lanes by repeated halving, so the
  kernel does `O(log k)` big operations per lane instead of one shift of the whole number
  (`lanesDC_eq`).
* `columns` cuts the packed tensor into slabs and transposes them into the `K` columns
  (`getD_columns`).
* `unnorm n β col` is the integer column `C(n,i) (laneᵢ − β)` in Jaswal's unnormalized basis,
  and `colPass` is the test of `boxMissed` on it: all coefficients nonnegative, or `bound ≥ 0`.
  `colPassW` is the same test with the weights of `bound` given (`colPassW_weight`).
* `leafPass` runs `colPassW` on every column, with the weights computed once. **Soundness**
  (`leafPass_sound`): if it passes, then `∫₀¹ g_c(η(ω)) dω ≥ 0` for every column `c` and every
  continuous `η` with `0 ≤ η(ω) ≤ 1 − θω²`, via Jaswal's `col_bound` and `col_nonneg` unchanged.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.Scalar.Dep

open Finset intervalIntegral

/-! ## Reading lanes -/

/-- Lane `i` of `x`: bits `w*i` to `w*i + w − 1`. -/
def laneAt (w x i : ℕ) : ℕ := (x >>> (w * i)) % 2 ^ w

theorem laneAt_mod {w h i : ℕ} (x : ℕ) (hi : i < h) :
    laneAt w (x % 2 ^ (w * h)) i = laneAt w x i := by
  unfold laneAt
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hj : j < w
  · have : w * i + j < w * h := by
      calc w * i + j < w * i + w := by omega
        _ = w * (i + 1) := by ring
        _ ≤ w * h := Nat.mul_le_mul_left _ hi
    simp [hj, this]
  · simp [hj]

theorem laneAt_shiftRight (w h i x : ℕ) : laneAt w (x >>> (w * h)) i = laneAt w x (h + i) := by
  unfold laneAt
  rw [← Nat.shiftRight_add, mul_add]

/-- The first `k` lanes of `x`, read by halving (`fuel` bounds the depth; past it, lane by lane). -/
def lanesDC : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, w, k, x => (List.range k).map (laneAt w x)
  | fuel + 1, w, k, x =>
    if k ≤ 1 then (List.range k).map (laneAt w x)
    else
      lanesDC fuel w (k / 2) (x % 2 ^ (w * (k / 2))) ++
        lanesDC fuel w (k - k / 2) (x >>> (w * (k / 2)))

theorem lanesDC_eq : ∀ (fuel w k x : ℕ), lanesDC fuel w k x = (List.range k).map (laneAt w x)
  | 0, _, _, _ => rfl
  | fuel + 1, w, k, x => by
    unfold lanesDC
    split_ifs with hk
    · rfl
    rw [lanesDC_eq fuel, lanesDC_eq fuel]
    have hk' : k = k / 2 + (k - k / 2) := by omega
    conv_rhs => rw [hk', List.range_add, List.map_append, List.map_map]
    congr 1
    · apply List.map_congr_left
      intro i hi
      exact laneAt_mod x (List.mem_range.mp hi)
    · apply List.map_congr_left
      intro i _
      exact laneAt_shiftRight w (k / 2) i x

/-! ## Columns -/

/-- The `n + 1` slabs of `K` lanes of a packed tensor. -/
def slabs (w K n P : ℕ) : List (List ℕ) :=
  (List.range (n + 1)).map fun i => lanesDC 20 w K (P >>> (w * (K * i)))

/-- The `K` columns of a packed tensor: column `c` lists lane `i * K + c` for `i ≤ n`. -/
def columns (w K n P : ℕ) : List (List ℕ) :=
  (slabs w K n P).foldr (List.zipWith List.cons) (List.replicate K [])

theorem foldr_zipWith_cons {K : ℕ} : ∀ (L : List (List ℕ)), (∀ s ∈ L, s.length = K) →
    (L.foldr (List.zipWith List.cons) (List.replicate K [])).length = K ∧
    ∀ c < K, (L.foldr (List.zipWith List.cons) (List.replicate K [])).getD c [] =
      L.map fun s => s.getD c 0
  | [], _ => by
    refine ⟨by simp, fun c hc => ?_⟩
    simp [List.getD_eq_getElem?_getD, hc]
  | s :: L, h => by
    obtain ⟨ih1, ih2⟩ := foldr_zipWith_cons L fun t ht => h t (List.mem_cons_of_mem _ ht)
    have hs : s.length = K := h s List.mem_cons_self
    refine ⟨by simp [List.length_zipWith, ih1, hs], fun c hc => ?_⟩
    rw [List.foldr_cons, List.map_cons, ← ih2 c hc]
    have h1 : c < (List.zipWith List.cons s
        (L.foldr (List.zipWith List.cons) (List.replicate K []))).length := by
      simp [List.length_zipWith, ih1, hs, hc]
    rw [List.getD_eq_getElem _ _ h1, List.getElem_zipWith,
      List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]

theorem getD_columns (w K n P : ℕ) {c : ℕ} (hc : c < K) :
    (columns w K n P).getD c [] = (List.range (n + 1)).map fun i => laneAt w P (i * K + c) := by
  unfold columns
  rw [(foldr_zipWith_cons (slabs w K n P) ?_).2 c hc]
  · unfold slabs
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp, lanesDC_eq]
    rw [List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map, List.getElem_range,
      laneAt_shiftRight]
    congr 1
    ring
  · intro s hs
    simp only [slabs, List.mem_map] at hs
    obtain ⟨i, _, rfl⟩ := hs
    simp [lanesDC_eq]

theorem length_columns (w K n P : ℕ) : (columns w K n P).length = K := by
  refine (foldr_zipWith_cons _ ?_).1
  intro s hs
  simp only [slabs, List.mem_map] at hs
  obtain ⟨i, _, rfl⟩ := hs
  simp [lanesDC_eq]

/-! ## The test of one column and of a leaf -/

/-- The column `C(n,i) (laneᵢ − β)`, `i ≤ n`, in the unnormalized basis `ηⁱ(1−η)ⁿ⁻ⁱ`. -/
def unnorm (n : ℕ) (β : ℤ) (col : List ℕ) : List ℤ :=
  (List.range (n + 1)).map fun i => (bin n i : ℤ) * ((col.getD i 0 : ℤ) - β)

/-- The test of `boxMissed` on one column: every coefficient nonnegative, or `bound m θ ≥ 0`. -/
def colPass (θ : ℚ) (m : List ℤ) : Bool := m.all (0 ≤ ·) || decide (0 ≤ bound m θ)

/-- `bound` with its weights given, so that a leaf computes them once for all its columns. -/
def boundW (w : List ℤ) (v : List ℤ) : ℤ :=
  let n := v.length - 1
  let step := fun (acc : ℤ × ℤ) (jv : ℕ × ℤ) =>
    let z := min acc.1 (jv.2 * (Nat.factorial jv.1 : ℤ) * (Nat.factorial (n - jv.1) : ℤ))
    (z, acc.2 + z * coef w jv.1)
  ((List.range v.length).zip v).foldl step (coef v 0 * (Nat.factorial n : ℤ), 0) |>.2

theorem bound_eq_boundW (v : List ℤ) (θ : ℚ) :
    bound v θ = boundW (weight (v.length - 1) θ) v := rfl

/-- `colPass` with the weights given. -/
def colPassW (w : List ℤ) (m : List ℤ) : Bool := m.all (0 ≤ ·) || decide (0 ≤ boundW w m)

theorem colPassW_weight (n : ℕ) (β : ℤ) (col : List ℕ) (θ : ℚ) :
    colPassW (weight n θ) (unnorm n β col) = colPass θ (unnorm n β col) := by
  have : (unnorm n β col).length - 1 = n := by simp [unnorm]
  unfold colPassW colPass
  rw [bound_eq_boundW, this]

/-- The test of a leaf: `colPass` on every column of the packed tensor, weights computed once. -/
def leafPass (w K n : ℕ) (β : ℤ) (θ : ℚ) (P : ℕ) : Bool :=
  let wt := weight n θ
  (columns w K n P).all fun col => colPassW wt (unnorm n β col)

/-- The normalized Bernstein sum `Σᵢ C(n,i) dᵢ tⁱ(1−t)ⁿ⁻ⁱ`. -/
noncomputable def bnorm (n : ℕ) (d : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ range (n + 1), (n.choose i : ℝ) * d i * bb n i t

/-- **One column of lower bounds feeds `col_bound`.** If `cᵢ ≤ S dᵢ` (`S > 0`) and the column
`C(n,i) cᵢ` passes, then `∫₀¹ Σᵢ C(n,i) dᵢ η(ω)ⁱ(1−η(ω))ⁿ⁻ⁱ dω ≥ 0`. -/
theorem colPass_sound (n : ℕ) (β : ℤ) (col : List ℕ) (θ : ℚ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hp : colPass θ (unnorm n β col) = true) {S : ℝ} (hS : 0 < S) {d : ℕ → ℝ}
    (hd : ∀ i ≤ n, (((col.getD i 0 : ℤ) - β : ℤ) : ℝ) ≤ S * d i)
    {η : ℝ → ℝ} (hc : Continuous η)
    (hη : ∀ ω, 0 ≤ ω → ω ≤ 1 → 0 ≤ η ω ∧ η ω ≤ 1 - (θ : ℝ) * ω ^ 2) :
    0 ≤ ∫ ω in (0 : ℝ)..1, bnorm n d (η ω) := by
  set m := unnorm n β col with hm
  have hlen : m.length = n + 1 := by simp [hm, unnorm]
  have h01 : ∀ ω ∈ Set.Icc (0 : ℝ) 1, 0 ≤ η ω ∧ η ω ≤ 1 := by
    intro ω hω
    obtain ⟨h0, h1⟩ := hη ω hω.1 hω.2
    have : (0 : ℝ) ≤ (θ : ℝ) * ω ^ 2 := by
      have : (0 : ℝ) ≤ θ := by exact_mod_cast hθ0
      positivity
    exact ⟨h0, by linarith⟩
  -- `bv n m t ≤ S · bnorm n d t` on `[0, 1]`
  have hpt : ∀ ω ∈ Set.Icc (0 : ℝ) 1, bv n m (η ω) ≤ S * bnorm n d (η ω) := by
    intro ω hω
    obtain ⟨h0, h1⟩ := h01 ω hω
    unfold bv bnorm
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [hm, unnorm, coef_map_range _ (by omega)]
    have hb := bb_nonneg n i h0 h1
    have hdi := hd i hi'
    rw [bin_choose]
    push_cast
    have hC : (0 : ℝ) ≤ n.choose i := by positivity
    calc (n.choose i : ℝ) * (((col.getD i 0 : ℕ) : ℝ) - β) * bb n i (η ω)
        = (n.choose i : ℝ) * bb n i (η ω) * (((col.getD i 0 : ℕ) : ℝ) - β) := by ring
      _ ≤ (n.choose i : ℝ) * bb n i (η ω) * (S * d i) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC hb)
          exact_mod_cast hdi
      _ = S * ((n.choose i : ℝ) * d i * bb n i (η ω)) := by ring
  have hbv : 0 ≤ ∫ ω in (0 : ℝ)..1, bv n m (η ω) := by
    unfold colPass at hp
    rcases Bool.or_eq_true_iff.mp hp with h | h
    · apply intervalIntegral.integral_nonneg zero_le_one
      intro ω hω
      exact col_nonneg n m h (h01 ω hω).1 (h01 ω hω).2
    · exact col_bound n m hlen θ hθ0 hθ1 (of_decide_eq_true h) hc hη
  have hcont : Continuous fun ω => bnorm n d (η ω) := by
    unfold bnorm bb
    fun_prop
  have hint := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    ((bv_cont n m hc).intervalIntegrable 0 1) ((hcont.const_mul S).intervalIntegrable 0 1) hpt
  rw [intervalIntegral.integral_const_mul] at hint
  exact nonneg_of_mul_nonneg_right (hbv.trans hint) hS

/-- **Soundness of the packed leaf test.** If `leafPass` holds and every lane `i * K + c`, less
the bias `β`, is at most `S · d c i` (`S > 0`), then for every column `c < K` and every
continuous `η` with `0 ≤ η(ω) ≤ 1 − θω²`, `∫₀¹ Σᵢ C(n,i) (d c i) η(ω)ⁱ(1−η(ω))ⁿ⁻ⁱ dω ≥ 0`. -/
theorem leafPass_sound {w K n : ℕ} {β : ℤ} {θ : ℚ} {P : ℕ} (h : leafPass w K n β θ P = true)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {S : ℝ} (hS : 0 < S) {d : ℕ → ℕ → ℝ}
    (hd : ∀ c < K, ∀ i ≤ n, (((laneAt w P (i * K + c) : ℤ) - β : ℤ) : ℝ) ≤ S * d c i)
    {c : ℕ} (hc : c < K) {η : ℝ → ℝ} (hηc : Continuous η)
    (hη : ∀ ω, 0 ≤ ω → ω ≤ 1 → 0 ≤ η ω ∧ η ω ≤ 1 - (θ : ℝ) * ω ^ 2) :
    0 ≤ ∫ ω in (0 : ℝ)..1, bnorm n (d c) (η ω) := by
  set col := (columns w K n P).getD c [] with hcol
  have hmem : col ∈ columns w K n P := by
    rw [hcol, List.getD_eq_getElem _ _ (by rw [length_columns]; exact hc)]
    exact List.getElem_mem _
  have hp : colPass θ (unnorm n β col) = true := by
    rw [← colPassW_weight]
    exact List.all_eq_true.mp h col hmem
  refine colPass_sound n β col θ hθ0 hθ1 hp hS (fun i hi => ?_) hηc hη
  have : col.getD i 0 = laneAt w P (i * K + c) := by
    rw [hcol, getD_columns w K n P hc, List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_map, List.getElem_range]
  rw [this]
  exact hd c hc i hi

end D4Packing.Scalar.Dep
