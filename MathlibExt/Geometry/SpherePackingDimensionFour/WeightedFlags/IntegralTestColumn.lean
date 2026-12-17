/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal

Ported to ATLAS from `D4Packing/Flags/Scalar/{IntegralTestValues,BernsteinBasis,ListMatrix,
IntegralTestColumn}.lean` of the package `sphere-packing-dimension-4-lean`
(doi:10.5281/zenodo.25255650, Apache-2.0). Modifications: the four files are joined, their imports
are replaced by the imports below and the file is made a `module`. Every declaration body and
docstring is unchanged.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.IntegralTest
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.List.GetD

@[expose] public section

/-!
# Real values of the integer polynomials of the test of (2.5)

The value at a real point of the integer polynomials of `IntegralTest` (coefficient lists, lowest
degree first), its behavior under the list operations, and the exact division by `1 − X`. These are
used to compare the rounded integer coefficients of the test with the exact coefficients of `R_*`
and `J_*` of Appendix A.3.
-/

namespace D4Packing.Scalar.Dep

open Finset

theorem lsum_range {M : Type} [AddCommMonoid M] (f : ℕ → M) : ∀ n : ℕ,
    ((List.range n).map f).sum = ∑ i ∈ range n, f i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, lsum_range f n, sum_range_succ]
    simp

/-- The value of an integer coefficient list at a real point. -/
noncomputable def evZ : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: l, x => c + x * evZ l x

@[simp] theorem evZ_nil (x : ℝ) : evZ [] x = 0 := rfl
@[simp] theorem evZ_cons (c : ℤ) (l : List ℤ) (x : ℝ) : evZ (c :: l) x = c + x * evZ l x := rfl

theorem evZ_padd (x : ℝ) : ∀ l m : List ℤ, evZ (padd l m) x = evZ l x + evZ m x
  | [], m => by simp [padd]
  | a :: l, [] => by simp [padd]
  | a :: l, b :: m => by simp only [padd, evZ_cons, evZ_padd x l m]; push_cast; ring

theorem evZ_psmul (x : ℝ) (c : ℤ) : ∀ l : List ℤ, evZ (psmul c l) x = c * evZ l x
  | [] => by simp [psmul]
  | a :: l => by
    have := evZ_psmul x c l
    simp only [psmul, List.map_cons, evZ_cons] at this ⊢
    rw [this]; push_cast; ring

theorem evZ_pmul (x : ℝ) : ∀ l m : List ℤ, evZ (pmul l m) x = evZ l x * evZ m x
  | [], m => by simp [pmul]
  | a :: l, m => by
    simp only [pmul, evZ_padd, evZ_psmul, evZ_cons, evZ_pmul x l m]
    push_cast; ring

theorem evZ_ppow (x : ℝ) (l : List ℤ) : ∀ n : ℕ, evZ (ppow l n) x = evZ l x ^ n
  | 0 => by simp [ppow]
  | n + 1 => by rw [ppow, evZ_pmul, evZ_ppow x l n, pow_succ]

theorem evZ_append (x : ℝ) : ∀ l m : List ℤ, evZ (l ++ m) x = evZ l x + x ^ l.length * evZ m x
  | [], m => by simp
  | a :: l, m => by
    simp only [List.cons_append, evZ_cons, evZ_append x l m, List.length_cons, pow_succ]; ring

theorem evZ_replicate_zero (x : ℝ) : ∀ k : ℕ, evZ (List.replicate k 0) x = 0
  | 0 => by simp
  | k + 1 => by simp [List.replicate_succ, evZ_replicate_zero x k]

theorem evZ_pmon (x : ℝ) (k : ℕ) : evZ (pmon k) x = x ^ k := by
  unfold pmon
  rw [evZ_append, evZ_replicate_zero, List.length_replicate]
  simp

theorem evZ_replicate_one (x : ℝ) : ∀ i : ℕ, evZ (List.replicate i 1) x = ∑ k ∈ range i, x ^ k
  | 0 => by simp
  | i + 1 => by
    rw [List.replicate_succ, evZ_cons, evZ_replicate_one x i, sum_range_succ', mul_sum]
    push_cast
    rw [add_comm]
    congr 1
    apply sum_congr rfl; intro k _; ring

theorem evZ_foldl_padd (x : ℝ) : ∀ (L : List (List ℤ)) (init : List ℤ),
    evZ (L.foldl padd init) x = evZ init x + (L.map fun p => evZ p x).sum
  | [], init => by simp
  | p :: L, init => by
    rw [List.foldl_cons, evZ_foldl_padd x L, evZ_padd, List.map_cons, List.sum_cons]; ring

theorem evZ_map_range (x : ℝ) (f : ℕ → ℤ) : ∀ m : ℕ,
    evZ ((List.range m).map f) x = ∑ k ∈ range m, (f k : ℝ) * x ^ k
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.map_append, evZ_append, evZ_map_range x f m, sum_range_succ]
    simp; ring

theorem evZ_eq_sum (x : ℝ) : ∀ l : List ℤ, evZ l x = ∑ k ∈ range l.length, (coef l k : ℝ) * x ^ k
  | [] => by simp
  | a :: l => by
    rw [evZ_cons, evZ_eq_sum x l, List.length_cons, sum_range_succ', mul_sum]
    simp only [coef, List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
    rw [add_comm]
    congr 1
    apply sum_congr rfl; intro k _; ring

/-- A coefficientwise bound `f c ≤ κ c` passes to values at `x ≥ 0`. -/
theorem evZ_map_le (f : ℤ → ℤ) (κ : ℝ) (hf : ∀ c : ℤ, (f c : ℝ) ≤ κ * c) {x : ℝ} (hx : 0 ≤ x) :
    ∀ l : List ℤ, evZ (l.map f) x ≤ κ * evZ l x
  | [] => by simp
  | a :: l => by
    have ih := evZ_map_le f κ hf hx l
    simp only [List.map_cons, evZ_cons]
    have := hf a
    nlinarith [mul_le_mul_of_nonneg_left ih hx]

/-- Exact division by `1 − X`: if the coefficients sum to zero, `(1 − x) · divOneSubX l = l`. -/
theorem evZ_divOneSubX (x : ℝ) (l : List ℤ) (h : evZ l 1 = 0) :
    (1 - x) * evZ (divOneSubX l) x = evZ l x := by
  -- the prefix sums `Q m = Σ_{i<m} lᵢ` are the coefficients of the quotient
  set Q : ℕ → ℝ := fun m => ∑ i ∈ range m, (coef l i : ℝ) with hQ
  have key : ∀ m : ℕ, (1 - x) * ∑ k ∈ range m, Q (k + 1) * x ^ k =
      ∑ k ∈ range m, (coef l k : ℝ) * x ^ k - Q m * x ^ m := by
    intro m
    induction m with
    | zero => simp [hQ]
    | succ m ih =>
      rw [sum_range_succ, mul_add, ih, sum_range_succ]
      simp only [hQ, sum_range_succ]
      ring
  have hd : evZ (divOneSubX l) x = ∑ k ∈ range (l.length - 1), Q (k + 1) * x ^ k := by
    unfold divOneSubX
    rw [evZ_map_range]
    apply sum_congr rfl
    intro k _
    simp only [hQ, lsum_range]
    push_cast
    rfl
  have hs : evZ l 1 = Q l.length := by
    rw [evZ_eq_sum]; simp [hQ]
  rcases Nat.eq_zero_or_pos l.length with h0 | hpos
  · rw [List.length_eq_zero_iff] at h0; subst h0; simp [divOneSubX]
  · obtain ⟨m, hm⟩ : ∃ m, l.length = m + 1 := ⟨l.length - 1, by omega⟩
    rw [hd, hm, Nat.add_sub_cancel, key m, evZ_eq_sum x l, hm, sum_range_succ]
    rw [hs, hm] at h
    simp only [hQ, sum_range_succ] at h
    have : Q m = -(coef l m : ℝ) := by simp only [hQ]; linarith
    rw [this]; ring

end D4Packing.Scalar.Dep

/-!
# The change to the unnormalized Bernstein basis

`change n` turns the monomial coefficients of a polynomial of degree at most `n` into its
coefficients in the basis `tⁱ(1−t)ⁿ⁻ⁱ` (`change_eval`). It is the change of basis by which the test
of (2.5) writes the cleared polynomial in Bernstein form in each of `η`, `ξ` and `B`.
-/

namespace D4Packing.Scalar.Dep

open Finset

theorem bin_choose (n k : ℕ) : bin n k = n.choose k := by
  induction k with
  | zero => simp [bin]
  | succ k ih =>
    unfold bin at ih ⊢
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil]
    exact Nat.div_eq_of_eq_mul_left (Nat.succ_pos k) (Nat.choose_succ_right_eq n k).symm

theorem coef_change (n : ℕ) (v : List ℤ) (i : ℕ) (hi : i ≤ n) :
    coef (change n v) i = ∑ j ∈ range (i + 1), ((n - j).choose (i - j) : ℤ) * coef v j := by
  unfold change coef
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range, lsum_range]
  simp only [bin_choose]

/-- `change n` is a change of basis: for a polynomial `v` of degree at most `n`,
`Σᵢ (change n v)ᵢ tⁱ(1−t)ⁿ⁻ⁱ = v(t)`. -/
theorem change_eval (n : ℕ) (v : List ℤ) (hv : v.length ≤ n + 1) (t : ℝ) :
    ∑ i ∈ range (n + 1), (coef (change n v) i : ℝ) * t ^ i * (1 - t) ^ (n - i) = evZ v t := by
  have hcoef : ∀ i ∈ range (n + 1), (coef (change n v) i : ℝ) * t ^ i * (1 - t) ^ (n - i) =
      ∑ j ∈ range (i + 1), ((n - j).choose
          (i - j) : ℝ) * (coef v j : ℝ) * t ^ i * (1 - t) ^ (n - i) := by
    intro i hi
    rw [coef_change n v i (by simp at hi; omega)]
    push_cast
    rw [sum_mul, sum_mul]
  rw [sum_congr rfl hcoef]
  set f : ℕ → ℕ → ℝ := fun j m => ((n - j).choose m : ℝ) * (coef v j :
      ℝ) * t ^ (j + m) * (1 - t) ^ (n - (j + m))
    with hf
  calc ∑ i ∈ range (n + 1), ∑ j ∈ range (i + 1),
        ((n - j).choose (i - j) : ℝ) * (coef v j : ℝ) * t ^ i * (1 - t) ^ (n - i)
      = ∑ i ∈ range (n + 1), ∑ j ∈ range (i + 1), f j (i - j) := by
        apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j hj
        simp only [mem_range] at hj
        simp only [hf]; rw [show j + (i - j) = i by omega]
    _ = ∑ j ∈ range (n + 1), ∑ m ∈ range (n + 1 - j), f j m := sum_range_diag_flip (n + 1) f
    _ = ∑ j ∈ range (n + 1), (coef v j : ℝ) * t ^ j := by
        apply sum_congr rfl; intro j hj
        simp only [mem_range] at hj
        have hb := add_pow t (1 - t) (n - j)
        rw [show t + (1 - t) = 1 by ring, one_pow] at hb
        rw [show n + 1 - j = (n - j) + 1 by omega]
        calc ∑ m ∈ range (n - j + 1), f j m
            = (coef v j :
                ℝ) * t ^ j * ∑ m ∈ range (n - j + 1), t ^ m * (1 - t) ^ (n - j -
                m) * ((n - j).choose m : ℝ) := by
              rw [mul_sum]; apply sum_congr rfl; intro m hm
              simp only [mem_range] at hm
              simp only [hf]; rw [show n - (j + m) = n - j - m by omega, pow_add]; ring
          _ = (coef v j : ℝ) * t ^ j := by rw [← hb, mul_one]
    _ = evZ v t := by
        rw [evZ_eq_sum]
        symm
        apply sum_subset (by intro k hk; simp only [mem_range] at hk ⊢; omega)
        intro k hk hk'
        simp only [mem_range, not_lt] at hk hk'
        have : coef v k = 0 := by unfold coef; exact List.getD_eq_default _ _ hk'
        rw [this]; simp

end D4Packing.Scalar.Dep

/-!
# List matrices and the unnormalized Bernstein basis

The entries of the list matrices of the test of (2.5) (`coef`, `transpose`, `flatten`), and the
values of coefficient lists, rows and tensors in the unnormalized Bernstein basis
`tⁱ(1−t)ⁿ⁻ⁱ`: a row is a flattened `(n+1) × (r+1)` matrix of coefficients in `(ξ, B)`, a tensor a
list of rows indexed by the power of `η`. Used to show that the coefficients computed by `convert`
represent the cleared polynomial of (2.5), and that the integral test of Appendix A.5 is sound.
-/

namespace D4Packing.Scalar.Dep

open Finset

theorem coef_map_range (f : ℕ → ℤ) {n k : ℕ} (hk :
    k < n) : coef ((List.range n).map f) k = f k := by
  unfold coef
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range]

theorem getD_map_range (f : ℕ → List ℤ) {n k : ℕ} (hk :
    k < n) : ((List.range n).map f).getD k [] = f k := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range]

theorem coef_col (M : Mat) (j i : ℕ) : coef (M.map fun r => coef r j) i = coef (M.getD i []) j := by
  unfold coef
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD (l := M)]
  cases M[i]? <;> simp

theorem transpose_getD (M : Mat) {n j : ℕ} (hj : j < n) :
    (transpose M n).getD j [] = M.map fun r => coef r j := by
  unfold transpose; exact getD_map_range _ hj

theorem getD_map_lt (M : Mat) (f : List ℤ → List ℤ) {i : ℕ} (hi : i < M.length) :
    (M.map f).getD i [] = f (M.getD i []) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getD_eq_getElem _ _ hi]

theorem coef_flatten (c : ℕ) {l : ℕ} (hl : l < c) : ∀ (L : Mat), (∀ r ∈ L, r.length = c) → ∀ k : ℕ,
    coef L.flatten (k * c + l) = coef (L.getD k []) l
  | [], _, k => by simp [coef]
  | r :: L, h, 0 => by
    have hr : r.length = c := h r (by simp)
    simp only [List.flatten_cons, List.getD_cons_zero, zero_mul, zero_add, coef]
    rw [List.getD_append _ _ _ _ (by omega)]
  | r :: L, h, k + 1 => by
    have hr : r.length = c := h r (by simp)
    have ih := coef_flatten c hl L (fun r' h' => h r' (by simp [h'])) k
    simp only [List.flatten_cons, List.getD_cons_succ]
    rw [← ih]
    unfold coef
    rw [List.getD_append_right _ _ _ _ (by rw [hr]; nlinarith), hr]
    congr 1
    rw [Nat.succ_mul]; omega

/-! ## The unnormalized Bernstein basis -/

/-- The unnormalized Bernstein basis polynomial `tⁱ(1−t)ⁿ⁻ⁱ`. -/
noncomputable def bb (n i : ℕ) (t : ℝ) : ℝ := t ^ i * (1 - t) ^ (n - i)

theorem bb_nonneg (n i : ℕ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ bb n i t :=
  mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _)

/-- The value of a coefficient list in the basis `tⁱ(1−t)ⁿ⁻ⁱ`. -/
noncomputable def bv (n : ℕ) (v : List ℤ) (t : ℝ) : ℝ := ∑ i ∈ range (n + 1), (coef v i :
    ℝ) * bb n i t

/-- `change n` as a change of basis with no condition on the length: only the coefficients up to
`n` enter. -/
theorem bv_change (n : ℕ) (v : List ℤ) (t : ℝ) :
    bv n (change n v) t = ∑ j ∈ range (n + 1), (coef v j : ℝ) * t ^ j := by
  set w : List ℤ := (List.range (n + 1)).map (coef v) with hw
  have hc : ∀ j, j ≤ n → coef w j = coef v j := fun j hj => coef_map_range _ (by omega)
  have h := change_eval n w (by simp [hw]) t
  rw [evZ_map_range] at h
  rw [← h]
  unfold bv bb
  apply sum_congr rfl
  intro i hi
  simp only [mem_range] at hi
  rw [coef_change n v i (by omega), coef_change n w i (by omega)]
  have : ∑ j ∈ range (i + 1), ((n - j).choose (i - j) : ℤ) * coef w j =
      ∑ j ∈ range (i + 1), ((n - j).choose (i - j) : ℤ) * coef v j := by
    apply sum_congr rfl; intro j hj
    simp only [mem_range] at hj
    rw [hc j (by omega)]
  rw [this]; ring

theorem evZ_trunc (n : ℕ) (v : List ℤ) (h : (v.drop (n + 1)).all (· == 0) = true) (t : ℝ) :
    evZ v t = ∑ j ∈ range (n + 1), (coef v j : ℝ) * t ^ j := by
  rw [evZ_eq_sum]
  have h0 : ∀ j, n < j → coef v j = 0 := by
    intro j hj
    rw [List.all_eq_true] at h
    unfold coef
    rcases lt_or_ge j v.length with hl | hl
    · rw [List.getD_eq_getElem _ _ hl]
      have hm : v[j] ∈ v.drop (n + 1) := by
        rw [List.mem_iff_getElem]
        refine ⟨j - (n + 1), by rw [List.length_drop]; omega, ?_⟩
        rw [List.getElem_drop]; congr 1; omega
      simpa using h _ hm
    · exact List.getD_eq_default _ _ hl
  have key : ∀ m, n + 1 ≤ m → ∑ j ∈ range m, (coef v j :
      ℝ) * t ^ j = ∑ j ∈ range (n + 1), (coef v j : ℝ) * t ^ j := by
    intro m hm
    symm
    apply sum_subset (by intro k hk; simp only [mem_range] at hk ⊢; omega)
    intro k _ hk
    simp only [mem_range, not_lt] at hk
    rw [h0 k (by omega)]; simp
  rcases le_total (n + 1) v.length with hl | hl
  · exact key _ hl
  · apply sum_subset (by intro k hk; simp only [mem_range] at hk ⊢; omega)
    intro k _ hk
    simp only [mem_range, not_lt] at hk
    have : coef v k = 0 := by unfold coef; exact List.getD_eq_default _ _ hk
    rw [this]; simp

/-! ## The value of a row (a flattened `(n+1) × (r+1)` matrix) and of a tensor -/

/-- The value `Σ_k Σ_l row[k(r+1)+l] ξᵏ(1−ξ)ⁿ⁻ᵏ Bˡ(1−B)ʳ⁻ˡ` of a row at `(ξ, B) = (s, t)`. -/
noncomputable def rv (n r : ℕ) (row : List ℤ) (s t : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), ∑ l ∈ range (r + 1), (coef row (k * (r + 1) + l) : ℝ) * bb n k s * bb r l t

/-- The value at `(η, ξ, B) = (e, s, t)` of a tensor whose row `i` holds the coefficients of
`ηⁱ(1−η)ᴺ⁻ⁱ`. -/
noncomputable def tv (N n r : ℕ) (U : Mat) (e s t : ℝ) : ℝ :=
  ∑ i ∈ range (N + 1), bb N i e * rv n r (U.getD i []) s t

end D4Packing.Scalar.Dep

/-!
# The integral test of Appendix A.5 for one coefficient polynomial

For one pair of Bernstein indices in `ξ` and `B`, the coefficient is a polynomial
`g(η) = Σᵢ mᵢ ηⁱ(1−η)ⁿ⁻ⁱ`. If `bound m θ` is nonnegative, then `∫₀¹ g(η(ω)) dω ≥ 0` for every
continuous `η` with `0 ≤ η(ω) ≤ 1 − θω²` (`col_bound`). As in Appendix A.5: with the running minima
`b_j = min_{i ≤ j} i!(n−i)! mᵢ`, `n! g ≥ g_* = Σ_j b_j C(n,j) ηʲ(1−η)ⁿ⁻ʲ`, which is nonincreasing,
so `g_*(η(ω)) ≥ g_*(1 − θω²)`, and `bound m θ` is a positive multiple of `∫₀¹ g_*(1 − θω²) dω`.
-/

namespace D4Packing.Scalar.Dep

open Finset intervalIntegral

/-! ## Bernstein sums with nonincreasing coefficients are nonincreasing -/

/-- The Bernstein sum `Σᵢ C(n,i) zᵢ tⁱ(1−t)ⁿ⁻ⁱ` (`BN_eq`), defined by de Casteljau's recursion. -/
noncomputable def BN : ℕ → (ℕ → ℝ) → ℝ → ℝ
  | 0, z, _ => z 0
  | n + 1, z, t => (1 - t) * BN n z t + t * BN n (fun i => z (i + 1)) t

theorem BN_eq (t : ℝ) : ∀ (n : ℕ) (z : ℕ → ℝ), BN n z t = ∑ i ∈ range (n + 1), (n.choose i :
    ℝ) * z i * bb n i t
  | 0, z => by simp [BN, bb]
  | n + 1, z => by
    rw [BN, BN_eq t n z, BN_eq t n fun i => z (i + 1)]
    have e1 : (1 - t) * ∑ i ∈ range (n + 1), (n.choose i : ℝ) * z i * bb n i t =
        ∑ i ∈ range (n + 1), (n.choose (i + 1) : ℝ) * z (i + 1) * (t ^ (i + 1) * (1 - t) ^
            (n - i)) +
          z 0 * (1 - t) ^ (n + 1) := by
      have : (1 - t) * ∑ i ∈ range (n + 1), (n.choose i : ℝ) * z i * bb n i t =
          ∑ i ∈ range (n + 1 + 1), (n.choose i : ℝ) * z i * (t ^ i * (1 - t) ^ (n + 1 - i)) := by
        rw [sum_range_succ _ (n + 1), Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), mul_sum]
        simp only [Nat.cast_zero, zero_mul, add_zero]
        apply sum_congr rfl; intro i hi
        simp only [mem_range] at hi
        rw [show n + 1 - i = (n - i) + 1 by omega, pow_succ]; unfold bb; ring
      rw [this, sum_range_succ']
      simp
    rw [e1, sum_range_succ' (fun i => ((n + 1).choose i : ℝ) * z i * bb (n + 1) i t), mul_sum,
        add_right_comm,
      ← sum_add_distrib]
    congr 1
    · apply sum_congr rfl; intro i _
      rw [Nat.choose_succ_succ]; unfold bb
      rw [show n + 1 - (i + 1) = n - i by omega]; push_cast; ring
    · simp [bb]

theorem BN_mono {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : ∀ (n : ℕ) {z z' : ℕ → ℝ}, (∀ i,
    i ≤ n → z i ≤ z' i) →
    BN n z t ≤ BN n z' t := by
  intro n z z' h
  rw [BN_eq, BN_eq]
  apply sum_le_sum; intro i hi
  simp only [mem_range] at hi
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (h i (by omega)) (by positivity)) (bb_nonneg n i h0 h1)

theorem BN_anti {s t : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t) (h1 : t ≤ 1) : ∀ (n : ℕ) {z : ℕ → ℝ}, (∀ i,
    z (i + 1) ≤ z i) →
    BN n z t ≤ BN n z s
  | 0, z, _ => le_rfl
  | n + 1, z, h => by
    simp only [BN]
    have a1 := BN_anti h0 hst h1 n h
    have a2 := BN_anti h0 hst h1 n (z := fun i => z (i + 1)) (fun i => h (i + 1))
    have a3 := BN_mono h0 (hst.trans h1) n (z := fun i => z (i + 1)) (z' := z) (fun i _ => h i)
    nlinarith [mul_le_mul_of_nonneg_left a1 (by linarith : (0:ℝ) ≤ 1 - t),
      mul_le_mul_of_nonneg_left a2 (by linarith : (0:ℝ) ≤ t),
          mul_le_mul_of_nonneg_left a3 (sub_nonneg.mpr hst)]

/-! ## `bound` -/

/-- The running minima `b_k = min_{i ≤ k} i!(n−i)! mᵢ` of Appendix A.5. -/
def zm (m : List ℤ) (n : ℕ) : ℕ → ℤ
  | 0 => min (coef m 0 * (n.factorial : ℤ)) (coef m 0 * (Nat.factorial 0 : ℤ) *
      ((n - 0).factorial : ℤ))
  | k + 1 => min (zm m n k) (coef m (k + 1) * ((k + 1).factorial : ℤ) *
      ((n - (k + 1)).factorial : ℤ))

theorem zm_le (m : List ℤ) (n : ℕ) : ∀ i, zm m n i ≤ coef m i * (i.factorial :
    ℤ) * ((n - i).factorial : ℤ)
  | 0 => min_le_right _ _
  | _ + 1 => min_le_right _ _

theorem zm_anti (m : List ℤ) (n i : ℕ) : zm m n (i + 1) ≤ zm m n i := min_le_left _ _

theorem zip_range (v :
    List ℤ) : (List.range v.length).zip v = (List.range v.length).map fun j => (j, coef v j) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h2
    simp only [List.getElem_zip, List.getElem_range, List.getElem_map, coef]
    rw [List.getD_eq_getElem _ _ h2]

theorem bound_eq (m : List ℤ) (n : ℕ) (hm : m.length = n + 1) (θ : ℚ) :
    bound m θ = ∑ j ∈ range (n + 1), zm m n j * coef (weight n θ) j := by
  have hzr := zip_range m
  rw [hm] at hzr
  unfold bound
  simp only [hm, hzr, Nat.add_sub_cancel, List.foldl_map]
  have key : ∀ k, (List.range (k + 1)).foldl (fun (acc : ℤ × ℤ) (j : ℕ) =>
      (min acc.1 (coef m j * (Nat.factorial j : ℤ) * (Nat.factorial (n - j) : ℤ)),
        acc.2 + min acc.1 (coef m j * (Nat.factorial j : ℤ) * (Nat.factorial (n - j) : ℤ)) * coef
            (weight n θ) j))
      (coef m 0 * (Nat.factorial n : ℤ), 0) = (zm m n k, ∑ j ∈ range (k + 1),
          zm m n j * coef (weight n θ) j) := by
    intro k
    induction k with
    | zero => simp [zm]
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, ih, sum_range_succ _ (k + 1)]
      simp only [List.foldl_cons, List.foldl_nil, zm]
  rw [key n]

/-! ## `weight` -/

theorem dvd_dl (n : ℕ) : 0 < (List.range n).foldl (fun a k => Nat.lcm a (2 * k + 1)) 1 ∧
    ∀ k < n, (2 * k + 1) ∣ (List.range n).foldl (fun a k => Nat.lcm a (2 * k + 1)) 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    refine ⟨Nat.lcm_pos ih.1 (by omega), fun k hk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | h
    · exact (ih.2 k h).trans (Nat.dvd_lcm_left _ _)
    · subst h; exact Nat.dvd_lcm_right _ _

theorem int_basis (n j : ℕ) (θ : ℝ) :
    ∫ ω in (0 : ℝ)..1, bb n j (1 - θ * ω ^ 2) =
      ∑ i ∈ range (j + 1), (-1) ^ i * (j.choose i : ℝ) * θ ^ (n - j + i) * (1 /
          (2 * ((n - j + i : ℕ) : ℝ) + 1)) := by
  have e : ∀ ω : ℝ, bb n j (1 - θ * ω ^ 2) =
      ∑ i ∈ range (j + 1), (-1) ^ i * (j.choose i :
          ℝ) * θ ^ (n - j + i) * ω ^ (2 * (n - j + i)) := by
    intro ω
    unfold bb
    rw [show (1 : ℝ) - θ * ω ^ 2 = -(θ * ω ^ 2) + 1 by ring, add_pow, sum_mul]
    apply sum_congr rfl; intro i _
    rw [one_pow, mul_one,
        show 1 - (-(θ * ω ^ 2) + 1) = θ * ω ^ 2
        by ring, neg_pow, pow_add θ, pow_mul, pow_add (ω ^ 2)]
    rw [mul_pow, mul_pow]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl; intro i _
    rw [intervalIntegral.integral_const_mul, integral_pow]
    congr 1
    push_cast; simp
  · intro i _; apply Continuous.intervalIntegrable; fun_prop

/-- `weight(n, θ)_j = qⁿ d C(n,j) ∫₀¹ (1−θω²)^j (θω²)^(n−j) dω`, where `θ = p/q` in lowest terms
and `d = lcm(1, 3, …, 2n+1)`. -/
theorem weight_eq (n : ℕ) (θ : ℚ) : ∃ M : ℝ, 0 < M ∧ ∀ j ≤ n,
    (coef (weight n θ) j : ℝ) = M * ((n.choose j : ℝ) * ∫ ω in (0 : ℝ)..1,
        bb n j (1 - (θ : ℝ) * ω ^ 2)) := by
  obtain ⟨hd0, hd⟩ := dvd_dl (n + 1)
  set d := (List.range (n + 1)).foldl (fun a k => Nat.lcm a (2 * k + 1)) 1 with hdd
  have hq : (0 : ℝ) < (θ.den : ℝ) := by exact_mod_cast θ.den_pos
  refine ⟨(θ.den : ℝ) ^ n * d, by positivity, fun j hj => ?_⟩
  have hθ : (θ : ℝ) = (θ.num : ℝ) / (θ.den : ℝ) := by exact_mod_cast (Rat.num_div_den θ).symm
  rw [int_basis n j]
  unfold weight
  simp only
  rw [← hdd, coef_map_range _ (by omega), lsum_range, bin_choose]
  push_cast
  rw [mul_left_comm, mul_sum ((range (j + 1))) _ ((θ.den : ℝ) ^ n * d)]
  congr 1
  apply sum_congr rfl; intro i hi
  simp only [mem_range] at hi
  have hk := hd (n - j + i) (by omega)
  have hc : (((d / (2 * (n - j + i) + 1) : ℕ)) : ℝ) = (d : ℝ) * (1 /
      (2 * ((n - j + i : ℕ) : ℝ) + 1)) := by
    rw [Nat.cast_div hk (by positivity)]; push_cast; ring
  have hc' : ((((d : ℤ) / (2 * ((n - j + i : ℕ) : ℤ) + 1) : ℤ)) : ℝ) = (d : ℝ) * (1 /
      (2 * ((n - j + i : ℕ) : ℝ) + 1)) := by
    rw [← hc]; norm_cast
  have hp : (θ.den : ℝ) ^ n * (θ : ℝ) ^ (n - j + i) = (θ.num : ℝ) ^ (n - j + i) * (θ.den :
      ℝ) ^ (j - i) := by
    rw [hθ, div_pow, show n = (n - j + i) + (j - i) by omega, pow_add]
    rw [show (n - j + i) + (j - i) - j + i = n - j + i by omega]
    field_simp
  rw [bin_choose]
  push_cast at hc' ⊢
  rw [hc']
  linear_combination (-((-1 : ℝ) ^ i * (j.choose i : ℝ) *
      ((d : ℝ) * (1 / (2 * (((n - j : ℕ) : ℝ) + (i : ℝ)) + 1))))) * hp

/-! ## One column -/

theorem bv_cont (n : ℕ) (m : List ℤ) {η : ℝ → ℝ} (h :
    Continuous η) : Continuous fun ω => bv n m (η ω) := by
  unfold bv bb; fun_prop

theorem col_nonneg (n : ℕ) (m : List ℤ) (h : m.all
    (0 ≤ ·) = true) {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1) :
    0 ≤ bv n m e := by
  unfold bv
  apply sum_nonneg; intro i _
  apply mul_nonneg _ (bb_nonneg n i h0 h1)
  rw [List.all_eq_true] at h
  unfold coef
  rcases lt_or_ge i m.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]
    have := h _ (List.getElem_mem hi)
    simp only [decide_eq_true_eq] at this
    exact_mod_cast this
  · rw [List.getD_eq_default _ _ hi]; simp

/-- The integral test of Appendix A.5 for one coefficient polynomial `g(η) = Σᵢ mᵢ ηⁱ(1−η)ⁿ⁻ⁱ`:
if `bound m θ ≥ 0`, then `∫₀¹ g(η(ω)) dω ≥ 0` for every continuous `η` with
`0 ≤ η(ω) ≤ 1 − θω²`. -/
theorem col_bound (n : ℕ) (m : List ℤ) (hm : m.length = n + 1) (θ : ℚ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hb : 0 ≤ bound m θ) {η : ℝ → ℝ} (hc : Continuous η)
    (hη : ∀ ω, 0 ≤ ω → ω ≤ 1 → 0 ≤ η ω ∧ η ω ≤ 1 - (θ : ℝ) * ω ^ 2) :
    0 ≤ ∫ ω in (0 : ℝ)..1, bv n m (η ω) := by
  have hθ0' : (0 : ℝ) ≤ θ := by exact_mod_cast hθ0
  have hθ1' : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ1
  obtain ⟨M, hM, hw⟩ := weight_eq n θ
  set z : ℕ → ℝ := fun i => (zm m n i : ℝ) with hz
  have hza : ∀ i, z (i + 1) ≤ z i := fun i => by simp only [hz]; exact_mod_cast zm_anti m n i
  -- `g_*(1 − θω²) ≤ g_*(η(ω)) ≤ n! g(η(ω))`, as `g_*` is nonincreasing
  have hpt : ∀ ω ∈ Set.Icc (0 : ℝ) 1, BN n z (1 - (θ : ℝ) * ω ^ 2) ≤ (n.factorial :
      ℝ) * bv n m (η ω) := by
    intro ω hω
    obtain ⟨h0, h1⟩ := hη ω hω.1 hω.2
    have hw2 : 0 ≤ (θ : ℝ) * ω ^ 2 := by positivity
    refine (BN_anti h0 h1 (by linarith) n hza).trans ?_
    rw [BN_eq]; unfold bv
    rw [mul_sum]
    apply sum_le_sum; intro i hi
    simp only [mem_range] at hi
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (bb_nonneg n i h0 (by linarith))
    have hle : z i ≤ (coef m i : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ) := by
      simp only [hz]; exact_mod_cast zm_le m n i
    have hf : (n.choose i : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ) = (n.factorial :
        ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : i ≤ n)
    calc (n.choose i : ℝ) * z i ≤ (n.choose i : ℝ) * ((coef m i : ℝ) * (i.factorial : ℝ) *
        ((n - i).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = _ := by rw [← hf]; ring
  have hBc : Continuous fun ω : ℝ => BN n z (1 - (θ : ℝ) * ω ^ 2) := by
    simp_rw [BN_eq]; unfold bb; fun_prop
  have hint := intervalIntegral.integral_mono_on (μ :=
      MeasureTheory.volume) zero_le_one (hBc.intervalIntegrable 0 1)
    (((bv_cont n m hc).const_mul (n.factorial : ℝ)).intervalIntegrable 0 1) hpt
  rw [intervalIntegral.integral_const_mul] at hint
  -- `bound m θ = M ∫₀¹ g_*(1 − θω²) dω` with `M > 0`
  have hl : (bound m θ : ℝ) = M * ∫ ω in (0 : ℝ)..1, BN n z (1 - (θ : ℝ) * ω ^ 2) := by
    rw [bound_eq m n hm θ]
    simp_rw [BN_eq]
    rw [intervalIntegral.integral_finsetSum, mul_sum]
    · push_cast
      apply sum_congr rfl; intro j hj
      simp only [mem_range] at hj
      rw [hw j (by omega), intervalIntegral.integral_const_mul]
      simp only [hz]; ring
    · intro i _; apply Continuous.intervalIntegrable; unfold bb; fun_prop
  have hb' : (0 : ℝ) ≤ bound m θ := by exact_mod_cast hb
  rw [hl] at hb'
  have h1 := nonneg_of_mul_nonneg_right hb' hM
  exact nonneg_of_mul_nonneg_right (h1.trans hint) (by positivity)

end D4Packing.Scalar.Dep
