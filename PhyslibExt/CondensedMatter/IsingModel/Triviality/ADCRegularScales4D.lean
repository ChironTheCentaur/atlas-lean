/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.IsingGradientRegularity4D
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.IsingCriticalAxisLower
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCBoxMixingProductReduction

/-!
# Regular Scales and a Harnack Ratio Bound at `β_c(4)`; the Source Buffer Weight

## i. Overview

Three parts, all at `β_c(4)`.

**A. Regular scales (ADC §5.6, Def 5.11, Prop 5.13 in axis form).** With `a_k = G(4^k e₀)`, the
scale `k` is *regular* when `a_k ≤ 4⁶ a_{k+1}`. Each irregular scale costs a factor `4⁶`; the
unconditional axis bounds `c / 4^{3k} ≤ a_k ≤ C / 4^{2k}` (critical axis lower bound, 4D
infrared bound) then give `6 · #{irregular in [A, B)} + 2A ≤ 3B + t` for every window, so a
positive fraction of every long window is regular (`regularScales4_card_ge`).

**B. Harnack ratio bound.** At a regular scale `k`, `G(z) ≤ 4⁶ G(z')` whenever some
`|z_i| ≥ 4^k` and every `|z'_i| ≤ 4^k` (`harnack_of_axisRegularScale4`), and across a run of `j`
regular scales `G(z) ≤ 4^{6j} G(z')` (`harnack_of_regular_run`). Route: shell domination by the
axis on one side, three diagonal reflections `G(4n e₀) ≤ G(z')` on the other.

**C. #125's `InfVol4SourceBufferWeight`, reduced to two-point statements.** By switching,
the re-rooted weight of `u` is `Z_∅⁴ Π_i ⟨σ_{x_i} σ_u⟩` (`wInt_ivRW_one_eq_prod`); no current is
left. The buffer share near `x_a` is then controlled by the Harnack-ratio inequality
`sum_mul_le_harnack`: if the three far two-point functions vary by at most `H` between the buffer
ball `|u - x_a| < ρ` and a comparison ball `|u' - x_a| < s`, and the local susceptibility ratio is
`Σ_{|u-x_a|<ρ} G ≤ κ Σ_{|u-x_a|<s} G`, then the buffer weight is at most `4 H³ κ` times
`Z[#(C₁ ∩ C₂)]` (`sourceBufferWeight_of_twoPointHarnack`). The two hypotheses form the named
Prop `InfVol4BufferTwoPointHarnack` (box two-point functions only).

## ii. What is not proved, and why (finding)

`η' → 0` needs `H` bounded (or slowly growing) for the far sources, i.e. a Harnack bound for
`G(x_b - ·)` at the scale `|x_b - x_a|`, which ranges over every value in `[L, 4R]` for an
adversarial quadruple. Part B gives that bound only at regular scales, a positive fraction of the
scales but not all of them, and the unconditional exponents `2` (upper) and `3` (lower) allow a
single-scale ratio as large as `C · scale`. So the buffer Prop is not dischargeable from
regular scales alone. Two routes:

* restrict the quadruples to separations whose scale runs are regular (re-spec of #125's
  quantifier; Part B then gives `H = 4^{6j}` in infinite volume);
* or a near-sharp lower bound `G(x) ≥ c |x|^{-2-ε}` at `β_c(4)` (Duminil-Copin–Panis 2024 state a
  lower bound sharp up to a logarithm in `d = 4`, arXiv:2404.05700; not checked against the text,
  arXiv being unreachable from this container), which with the 4D infrared bound gives
  `H ≲ R^{ε}` and `κ ≲ ρ² / s` up to `R^ε`, hence `η' → 0` on the trimmed blocks.

Both also need the box-to-`ℤ⁴` passage of the two-point function (box correlations are
translation covariant only in the limit), which is not in the tree.

## iii. References

- M. Aizenman, H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D Ising
  and φ⁴₄ models*, Ann. of Math. 194 (2021), 163–235 (arXiv:1912.07973), §§5.4–5.6, §6.
- H. Duminil-Copin, R. Panis, *New lower bounds for the (near) critical Ising and φ⁴ models'
  two-point functions*, arXiv:2404.05700.
-/

@[expose] public section

open Filter Finset
open scoped BigOperators

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared

/-! ## A. The dyadic axis sequence and regular scales -/

/-- The critical 4D two-point function on the axis at the `4`-adic scales:
`a_k = G_{β_c(4)}(4^k e₀)`. -/
noncomputable def critAxis4 (k : ℕ) : ℝ :=
  freePhysTwoPoint 4 (Ising.betaC 4) (axisPoint (0 : Fin 4) (4 ^ k))

/-- The Harnack ratio threshold `4⁶` of a regular scale. -/
def regRatio4 : ℝ := 4 ^ 6

/-- **Regular axis scale (ADC Def 5.11, axis form):** no drop by more than `4⁶` from the scale
`4^k` to the scale `4^{k+1}`: `a_k ≤ 4⁶ a_{k+1}`. -/
def AxisRegularScale4 (k : ℕ) : Prop := critAxis4 k ≤ regRatio4 * critAxis4 (k + 1)

noncomputable instance (k : ℕ) : Decidable (AxisRegularScale4 k) := Classical.dec _

/-- `G_β(m e_i) ≤ G_β(n e_j)` for `n ≤ m` (any two axes). -/
theorem freePhysTwoPoint_axisPoint_anti {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) (i j : Fin d) {n m : ℕ}
    (hnm : n ≤ m) :
    freePhysTwoPoint d β (axisPoint i m) ≤ freePhysTwoPoint d β (axisPoint j n) := by
  have hij : freePhysTwoPoint d β (axisPoint j n) = freePhysTwoPoint d β (axisPoint i n) :=
    freePhysTwoPoint_single_eq hβ j i (n : ℤ)
  rw [hij]
  refine freePhysTwoPoint_le_of_abs_le hβ fun k => ?_
  by_cases hk : k = i
  · subst hk
    simp only [axisPoint, Pi.single_eq_same]
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact_mod_cast hnm
  · simp [axisPoint, hk]

theorem critAxis4_succ_le (k : ℕ) : critAxis4 (k + 1) ≤ critAxis4 k :=
  freePhysTwoPoint_axisPoint_anti betaC_four_pos.le 0 0
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))

theorem critAxis4_anti {k l : ℕ} (hkl : k ≤ l) : critAxis4 l ≤ critAxis4 k :=
  freePhysTwoPoint_axisPoint_anti betaC_four_pos.le 0 0 (Nat.pow_le_pow_right (by norm_num) hkl)

/-- Lower bound `c₄ / 4^{3k} ≤ a_k` (ADC §5.4, from `critical_ising_axis_ge_pow`). -/
theorem critAxis4_ge (k : ℕ) :
    criticalAxisConst 4 / ((4 : ℝ) ^ k) ^ 3 ≤ critAxis4 k := by
  have h := critical_ising_axis_ge_pow (d := 4) (by norm_num) (n := 4 ^ k)
    (Nat.one_le_pow _ _ (by norm_num)) 0
  simpa [critAxis4, axisPoint] using h

theorem critAxis4_pos (k : ℕ) : 0 < critAxis4 k :=
  lt_of_lt_of_le (by have := criticalAxisConst_pos (d := 4) (by norm_num); positivity)
    (critAxis4_ge k)

/-- Upper bound `a_k ≤ C / 4^{2k}` (unconditional 4D axis infrared bound). -/
theorem critAxis4_le_exists :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, critAxis4 k ≤ C / ((4 : ℝ) ^ k) ^ 2 := by
  obtain ⟨C, hC, h⟩ := ising4d_critical_axis_le
  refine ⟨C, hC, fun k => ?_⟩
  have hk := h (4 ^ k) (Nat.one_le_pow _ _ (by norm_num))
  have he : axisPoint (0 : Fin 4) (4 ^ k) = ![((4 ^ k : ℕ) : ℤ), 0, 0, 0] := by
    funext j; fin_cases j <;> simp [axisPoint]
  simpa [critAxis4, he] using hk

/-- The irregular scales in the window `[A, B)`. -/
noncomputable def irregularScales4 (A B : ℕ) : Finset ℕ :=
  (Finset.Ico A B).filter fun k => ¬ AxisRegularScale4 k

/-- The regular scales in the window `[A, B)`. -/
noncomputable def regularScales4 (A B : ℕ) : Finset ℕ :=
  (Finset.Ico A B).filter fun k => AxisRegularScale4 k

theorem card_regular_add_irregular (A B : ℕ) :
    (regularScales4 A B).card + (irregularScales4 A B).card = B - A := by
  rw [regularScales4, irregularScales4, Finset.card_filter_add_card_filter_not, Nat.card_Ico]

/-- **Telescoping:** every irregular scale costs a factor `4⁶`:
`a_B · (4⁶)^{#irregular in [A,B)} ≤ a_A`. -/
theorem critAxis4_mul_pow_irregular_le {A B : ℕ} (hAB : A ≤ B) :
    critAxis4 B * regRatio4 ^ (irregularScales4 A B).card ≤ critAxis4 A := by
  induction B, hAB using Nat.le_induction with
  | base => simp [irregularScales4]
  | succ B hAB ih =>
    have hsplit : irregularScales4 A (B + 1) =
        if AxisRegularScale4 B then irregularScales4 A B
        else insert B (irregularScales4 A B) := by
      ext k
      simp only [irregularScales4, Finset.mem_filter, Finset.mem_Ico]
      split_ifs with hB
      · simp only [Finset.mem_filter, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨⟨h1, ?_⟩, h3⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h | h
          · exact h
          · subst h; exact absurd hB h3
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
      · simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h | h
          · exact Or.inr ⟨⟨h1, h⟩, h3⟩
          · exact Or.inl h
        · rintro (h | ⟨⟨h1, h2⟩, h3⟩)
          · subst h; exact ⟨⟨hAB, by omega⟩, hB⟩
          · exact ⟨⟨h1, by omega⟩, h3⟩
    have hR : (0 : ℝ) ≤ regRatio4 := by norm_num [regRatio4]
    have hpow0 : (0 : ℝ) ≤ regRatio4 ^ (irregularScales4 A B).card := pow_nonneg hR _
    rw [hsplit]
    split_ifs with hB
    · exact le_trans (mul_le_mul_of_nonneg_right (critAxis4_succ_le B) hpow0) ih
    · have hnot : B ∉ irregularScales4 A B := by simp [irregularScales4]
      rw [Finset.card_insert_of_notMem hnot, pow_succ]
      have hlt : regRatio4 * critAxis4 (B + 1) < critAxis4 B := lt_of_not_ge hB
      calc critAxis4 (B + 1) * (regRatio4 ^ (irregularScales4 A B).card * regRatio4)
          = (regRatio4 * critAxis4 (B + 1)) * regRatio4 ^ (irregularScales4 A B).card := by
            ring
        _ ≤ critAxis4 B * regRatio4 ^ (irregularScales4 A B).card :=
            mul_le_mul_of_nonneg_right hlt.le hpow0
        _ ≤ critAxis4 A := ih

/-- **Few irregular scales (ADC Prop 5.13, axis form).** There is `t` such that for every
window `[A, B)`, `6 · #{irregular} ≤ 3B - 2A + t` (exponents: lower bound `4^{-3k}`, upper
bound `4^{-2k}`, drop `4⁻⁶` per irregular scale). -/
theorem irregularScales4_card_le :
    ∃ t : ℕ, ∀ A B : ℕ, A ≤ B → 6 * (irregularScales4 A B).card + 2 * A ≤ 3 * B + t := by
  obtain ⟨C, hC, hup⟩ := critAxis4_le_exists
  have hc := criticalAxisConst_pos (d := 4) (by norm_num)
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (C / criticalAxisConst 4) (by norm_num : (1 : ℝ) < 4)
  refine ⟨t, fun A B hAB => ?_⟩
  set N := (irregularScales4 A B).card
  have h1 := critAxis4_mul_pow_irregular_le hAB
  have hlo := critAxis4_ge B
  have hhi := hup A
  -- c / 4^{3B} * 4^{6N} ≤ C / 4^{2A}
  have hkey : criticalAxisConst 4 * (4 : ℝ) ^ (6 * N + 2 * A) ≤
      C * (4 : ℝ) ^ (3 * B) := by
    have hR : regRatio4 ^ N = (4 : ℝ) ^ (6 * N) := by rw [regRatio4, ← pow_mul]
    have h4B : (0 : ℝ) < ((4 : ℝ) ^ B) ^ 3 := by positivity
    have h4A : (0 : ℝ) < ((4 : ℝ) ^ A) ^ 2 := by positivity
    have hchain : criticalAxisConst 4 / ((4 : ℝ) ^ B) ^ 3 * (4 : ℝ) ^ (6 * N) ≤
        C / ((4 : ℝ) ^ A) ^ 2 := by
      rw [← hR]
      exact le_trans (mul_le_mul_of_nonneg_right hlo (pow_nonneg (by norm_num [regRatio4]) _))
        (h1.trans hhi)
    rw [div_mul_eq_mul_div, div_le_div_iff₀ h4B h4A] at hchain
    have e1 : ((4 : ℝ) ^ A) ^ 2 = (4 : ℝ) ^ (2 * A) := by rw [← pow_mul, mul_comm]
    have e2 : ((4 : ℝ) ^ B) ^ 3 = (4 : ℝ) ^ (3 * B) := by rw [← pow_mul, mul_comm]
    rw [e1, e2] at hchain
    calc criticalAxisConst 4 * (4 : ℝ) ^ (6 * N + 2 * A)
        = criticalAxisConst 4 * (4 : ℝ) ^ (6 * N) * (4 : ℝ) ^ (2 * A) := by rw [pow_add]; ring
      _ ≤ C * (4 : ℝ) ^ (3 * B) := hchain
  have hfin : (4 : ℝ) ^ (6 * N + 2 * A) < (4 : ℝ) ^ (3 * B + t) := by
    rw [pow_add (4 : ℝ) (3 * B) t]
    have := (div_lt_iff₀ hc).mp ht
    have h3 : (0 : ℝ) < (4 : ℝ) ^ (3 * B) := by positivity
    calc (4 : ℝ) ^ (6 * N + 2 * A) ≤ C * (4 : ℝ) ^ (3 * B) / criticalAxisConst 4 := by
          rw [le_div_iff₀ hc]; linarith
      _ < (4 : ℝ) ^ t * criticalAxisConst 4 * (4 : ℝ) ^ (3 * B) / criticalAxisConst 4 := by
          gcongr
      _ = (4 : ℝ) ^ (3 * B) * (4 : ℝ) ^ t := by field_simp
  have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 4)).mp hfin
  omega

/-- **Positive density of regular scales:** `6 · #{regular in [A, B)} + t ≥ 3B - 4A`. -/
theorem regularScales4_card_ge :
    ∃ t : ℕ, ∀ A B : ℕ, A ≤ B → 3 * B ≤ 6 * (regularScales4 A B).card + 4 * A + t := by
  obtain ⟨t, ht⟩ := irregularScales4_card_le
  refine ⟨t, fun A B hAB => ?_⟩
  have h1 := ht A B hAB
  have h2 := card_regular_add_irregular A B
  omega

/-- **Infinitely many regular scales**, and in every window `[A, 2A + s)` with `s` large, a
number growing linearly. -/
theorem tendsto_card_regularScales4 (A : ℕ) :
    Tendsto (fun B => (regularScales4 A B).card) atTop atTop := by
  obtain ⟨t, ht⟩ := regularScales4_card_ge
  refine tendsto_atTop_atTop.mpr fun M => ⟨6 * M + 4 * A + t + A, fun B hB => ?_⟩
  have := ht A B (by omega)
  omega

/-! ## B. The Harnack ratio bound at a regular scale -/

/-- Points of `ℓ^∞`-norm at most `n` dominate the axis point `4n e₀`:
`G_β(4n e₀) ≤ G_β(z)` when `|z_i| ≤ n` (three diagonal reflections). -/
theorem freePhysTwoPoint4_axis_four_le {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} (z : Site 4)
    (hz : ∀ i, |z i| ≤ n) :
    freePhysTwoPoint 4 β (axisPoint (0 : Fin 4) (4 * n)) ≤ freePhysTwoPoint 4 β z := by
  have hzv : z = ![z 0, z 1, z 2, z 3] := by funext j; fin_cases j <;> rfl
  rw [hzv, freePhysTwoPoint4_abs hβ]
  refine le_trans ?_ (freePhysTwoPoint4_axis_le_orthant hβ _ _ _ _ (abs_nonneg _) (abs_nonneg _)
    (abs_nonneg _) (abs_nonneg _))
  have hax : axisPoint (0 : Fin 4) (4 * n) = ![((4 * n : ℕ) : ℤ), 0, 0, 0] := by
    funext j; fin_cases j <;> simp [axisPoint]
  rw [hax]
  refine freePhysTwoPoint_le_of_abs_le hβ fun k => ?_
  have h0 := hz 0; have h1 := hz 1; have h2 := hz 2; have h3 := hz 3
  have hs : |(|z 0| + |z 1| + |z 2| + |z 3|)| ≤ |(((4 * n : ℕ) : ℤ))| := by
    rw [abs_of_nonneg (show (0 : ℤ) ≤ |z 0| + |z 1| + |z 2| + |z 3| by positivity),
      abs_of_nonneg (show (0 : ℤ) ≤ ((4 * n : ℕ) : ℤ) by positivity)]
    push_cast
    linarith
  fin_cases k
  · simpa using hs
  all_goals simp

/-- A point with some coordinate `|z_i| ≥ n` is dominated by the axis point `n e₀`. -/
theorem freePhysTwoPoint_le_axis_of_coord {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} (z : Site d)
    (i : Fin d) (hz : (n : ℤ) ≤ |z i|) (j : Fin d) :
    freePhysTwoPoint d β z ≤ freePhysTwoPoint d β (axisPoint j n) := by
  rw [show axisPoint j n = Pi.single j (n : ℤ) from rfl,
    ← freePhysTwoPoint_single_eq hβ i j (n : ℤ)]
  refine freePhysTwoPoint_le_of_abs_le hβ fun k => ?_
  by_cases hk : k = i
  · subst hk; simpa using hz
  · simp [hk]

/-- **Harnack ratio bound at a regular scale (ADC P1, one scale).** If the scale `k` is regular,
then for `z` with some coordinate `|z_i| ≥ 4^k` and `z'` with every `|z'_i| ≤ 4^k`,
`G_{β_c(4)}(z) ≤ 4⁶ · G_{β_c(4)}(z')`. -/
theorem harnack_of_axisRegularScale4 {k : ℕ} (hk : AxisRegularScale4 k) (z z' : Site 4)
    (i : Fin 4) (hz : ((4 ^ k : ℕ) : ℤ) ≤ |z i|) (hz' : ∀ j, |z' j| ≤ ((4 ^ k : ℕ) : ℤ)) :
    freePhysTwoPoint 4 (Ising.betaC 4) z ≤ regRatio4 * freePhysTwoPoint 4 (Ising.betaC 4) z' := by
  have hβ := betaC_four_pos.le
  have h1 : freePhysTwoPoint 4 (Ising.betaC 4) z ≤ critAxis4 k :=
    freePhysTwoPoint_le_axis_of_coord hβ z i hz 0
  have h2 : critAxis4 (k + 1) ≤ freePhysTwoPoint 4 (Ising.betaC 4) z' := by
    have := freePhysTwoPoint4_axis_four_le hβ z' hz'
    simpa [critAxis4, pow_succ, mul_comm] using this
  have hR : (0 : ℝ) ≤ regRatio4 := by norm_num [regRatio4]
  exact h1.trans (hk.trans (mul_le_mul_of_nonneg_left h2 hR))

/-- **Harnack across a run of regular scales.** If `k, k+1, …, k+j-1` are all regular, then
for `|z_i| ≥ 4^k` and every `|z'_l| ≤ 4^{k+j-1}`: `G(z) ≤ (4⁶)^j G(z')`. -/
theorem harnack_of_regular_run {k j : ℕ} (hj : 1 ≤ j)
    (hreg : ∀ l, k ≤ l → l < k + j → AxisRegularScale4 l) (z z' : Site 4) (i : Fin 4)
    (hz : ((4 ^ k : ℕ) : ℤ) ≤ |z i|) (hz' : ∀ l, |z' l| ≤ ((4 ^ (k + j - 1) : ℕ) : ℤ)) :
    freePhysTwoPoint 4 (Ising.betaC 4) z ≤
      regRatio4 ^ j * freePhysTwoPoint 4 (Ising.betaC 4) z' := by
  have hβ := betaC_four_pos.le
  have hR : (0 : ℝ) ≤ regRatio4 := by norm_num [regRatio4]
  -- a_k ≤ (4⁶)^j a_{k+j}
  have hrun : ∀ m, m ≤ j → critAxis4 k ≤ regRatio4 ^ m * critAxis4 (k + m) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hreg' := hreg (k + m) (by omega) (by omega)
      calc critAxis4 k ≤ regRatio4 ^ m * critAxis4 (k + m) := ih (by omega)
        _ ≤ regRatio4 ^ m * (regRatio4 * critAxis4 (k + m + 1)) :=
            mul_le_mul_of_nonneg_left hreg' (pow_nonneg hR _)
        _ = regRatio4 ^ (m + 1) * critAxis4 (k + (m + 1)) := by ring_nf
  have h1 : freePhysTwoPoint 4 (Ising.betaC 4) z ≤ critAxis4 k :=
    freePhysTwoPoint_le_axis_of_coord hβ z i hz 0
  have h2 : critAxis4 (k + j) ≤ freePhysTwoPoint 4 (Ising.betaC 4) z' := by
    have := freePhysTwoPoint4_axis_four_le hβ z' hz'
    have he : 4 * 4 ^ (k + j - 1) = 4 ^ (k + j) := by
      rw [← pow_succ']; congr 1; omega
    simpa [critAxis4, he] using this
  exact h1.trans ((hrun j le_rfl).trans (mul_le_mul_of_nonneg_left h2 (pow_nonneg hR _)))

/-! ## C. The source buffer weight from a two-point Harnack bound

The re-rooted weight of `u` factors into four two-point current sums (switching lemma, #125's
`wInt_reRootedWeight_sumEvent`): `Z_u[1] = Z_{x₂u} Z_{x₁u} Z_{x₄u} Z_{x₃u}`, and each factor is
`Z_∅ ⟨σ_{xᵢ} σ_u⟩`. So the buffer share of #125's `InfVol4SourceBufferWeight` is a ratio of sums of
products of box two-point functions, with no current left in it. -/

section Factor

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

lemma wInt_singleW_one (β : ℝ) (J : Sym2 V → ℝ) (A : Finset V) :
    wInt (singleW G β J A) (fun _ => 1) = Sharpness.currentSum G β J A := by
  unfold wInt singleW Sharpness.currentSum
  exact tsum_congr fun m => by rw [mul_one]

lemma wInt_pairW_one {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    (A B : Finset V) :
    wInt (pairW G β J A B) (fun _ => 1) =
      Sharpness.currentSum G β J A * Sharpness.currentSum G β J B := by
  rw [pairW_eq_prodW, wInt_one_prodW (summable_singleW G β J A) (summable_singleW G β J B)
    (singleW_nonneg G hβ hJ A) (singleW_nonneg G hβ hJ B), wInt_singleW_one, wInt_singleW_one]

/-- **Factorization of the re-rooted weight.** `Z_u[1]` for sources `{x₁,x₂}, ∅, {x₃,x₄}, ∅`
rooted at `x₁, x₃` is `Z_{x₂u} Z_{x₁u} Z_{x₄u} Z_{x₃u}`. -/
theorem wInt_reRootedWeight_one_eq {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x₁ x₂ x₃ x₄ u : V) :
    wInt (reRootedWeight G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u) (fun _ => 1) =
      (Sharpness.currentSum G β J (pairSrc x₂ u) * Sharpness.currentSum G β J (pairSrc x₁ u)) *
        (Sharpness.currentSum G β J (pairSrc x₄ u) *
          Sharpness.currentSum G β J (pairSrc x₃ u)) := by
  classical
  have hZ := wInt_reRootedWeight_sumEvent G hβ hJ (pairSrc x₁ x₂) (pairSrc x₃ x₄) x₁ x₃ u
    fun _ => True
  simp only [ite_true] at hZ
  rw [pairSrc_symmDiff_pairSrc, pairSrc_symmDiff_pairSrc] at hZ
  rw [hZ, fourCurrentWeight_eq_prodW,
    wInt_one_prodW (summable_pairW G β J _ _) (summable_pairW G β J _ _)
      (pairW_nonneg G hβ hJ _ _) (pairW_nonneg G hβ hJ _ _),
    wInt_pairW_one G hβ hJ, wInt_pairW_one G hβ hJ]

/-- `Z_A = ⟨σ_A⟩ Z_∅`. -/
lemma currentSum_eq_expectationJ_mul (β : ℝ) (J : Sym2 V → ℝ) (A : Finset V) :
    Sharpness.currentSum G β J A =
      Sharpness.expectationJ G β J A * Sharpness.currentSum G β J ∅ := by
  rw [Sharpness.current_representation,
    div_mul_cancel₀ _ (acr_currentSum_empty_pos G β J).ne']

end Factor

/-! ### The abstract Harnack-ratio inequality -/

/-- **Buffer comparison on a finite set.** Let `g ≥ 0` (the two-point function from the source)
and `f ≥ 0` (the product of the far two-point functions). If `f` on the small ball `S` is at most
`H` times `f` anywhere on the big ball `S'` (Harnack), and `Σ_S g ≤ κ Σ_{S'} g` (susceptibility
ratio), then `Σ_S g f ≤ H κ Σ_V g f`. -/
theorem sum_mul_le_harnack {V : Type*} [Fintype V] (S S' : Finset V) (g f : V → ℝ)
    (hg : ∀ u, 0 ≤ g u) (hf : ∀ u, 0 ≤ f u) {H κ : ℝ} (hH : 0 ≤ H) (hκ : 0 ≤ κ)
    (hhar : ∀ u ∈ S, ∀ u' ∈ S', f u ≤ H * f u')
    (hchi : ∑ u ∈ S, g u ≤ κ * ∑ u ∈ S', g u) :
    ∑ u ∈ S, g u * f u ≤ H * κ * ∑ u, g u * f u := by
  have hS'0 : 0 ≤ ∑ u ∈ S', g u := Finset.sum_nonneg fun u _ => hg u
  have hgf : ∀ u, 0 ≤ g u * f u := fun u => mul_nonneg (hg u) (hf u)
  have hall : ∑ u ∈ S', g u * f u ≤ ∑ u, g u * f u :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ => hgf u
  rcases hS'0.eq_or_lt with h0 | hpos
  · -- `Σ_{S'} g = 0` forces `Σ_S g ≤ 0`, so `g = 0` on `S`.
    have hS0 : ∑ u ∈ S, g u ≤ 0 := by rw [← h0, mul_zero] at hchi; exact hchi
    have hgS : ∀ u ∈ S, g u = 0 := fun u hu =>
      le_antisymm ((Finset.single_le_sum (fun v _ => hg v) hu).trans hS0) (hg u)
    rw [Finset.sum_eq_zero fun u hu => by rw [hgS u hu, zero_mul]]
    exact mul_nonneg (mul_nonneg hH hκ) (Finset.sum_nonneg fun u _ => hgf u)
  · -- Main case: double sum.
    have hdouble : (∑ u ∈ S, g u * f u) * ∑ u' ∈ S', g u' ≤
        (H * ∑ u ∈ S, g u) * ∑ u' ∈ S', g u' * f u' := by
      rw [Finset.sum_mul_sum, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u' hu' => ?_
      have := hhar u hu u' hu'
      calc g u * f u * g u' ≤ g u * (H * f u') * g u' :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (hg u)) (hg u')
        _ = H * (g u * (g u' * f u')) := by ring
    have hκ0 := hκ
    have hstep : (H * ∑ u ∈ S, g u) * ∑ u' ∈ S', g u' * f u' ≤
        (H * (κ * ∑ u ∈ S', g u)) * ∑ u, g u * f u := by
      have hA : 0 ≤ ∑ u' ∈ S', g u' * f u' := Finset.sum_nonneg fun u _ => hgf u
      calc (H * ∑ u ∈ S, g u) * ∑ u' ∈ S', g u' * f u'
          ≤ (H * (κ * ∑ u ∈ S', g u)) * ∑ u' ∈ S', g u' * f u' :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hchi hH) hA
        _ ≤ (H * (κ * ∑ u ∈ S', g u)) * ∑ u, g u * f u :=
            mul_le_mul_of_nonneg_left hall (mul_nonneg hH (mul_nonneg hκ0 hS'0))
    have := hdouble.trans hstep
    have e : (H * (κ * ∑ u ∈ S', g u)) * ∑ u, g u * f u =
        (H * κ * ∑ u, g u * f u) * ∑ u ∈ S', g u := by ring
    rw [e] at this
    exact le_of_mul_le_mul_right this hpos

/-! ### The named two-point Prop and the discharge of `InfVol4SourceBufferWeight` -/

/-- The box two-point function `⟨σ_a σ_b⟩_{B_n, β_c(4)}`. -/
noncomputable abbrev ivCorr (n : ℕ) (a b : {v // v ∈ boxFinset 4 n}) : ℝ :=
  Sharpness.expectationJ (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
    (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (pairSrc a b)

/-- The sup-distance ball `{u : |u - a|_∞ < r}` of the box `B_n`. -/
noncomputable def ivBall (n : ℕ) (a : {v // v ∈ boxFinset 4 n}) (r : ℕ) :
    Finset {v // v ∈ boxFinset 4 n} :=
  Finset.univ.filter fun u => supDist u.1 a.1 < r

/-- The four sources as a vector. -/
def ivQuad {n : ℕ} (x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 n}) : Fin 4 → {v // v ∈ boxFinset 4 n} :=
  ![x₁, x₂, x₃, x₄]

/-- **Named Prop (P35-C11b): buffer Harnack + susceptibility ratio, box two-point form.**
Eventually in `R`, for every `L R`-separated quadruple in `B_{2R}`, eventually in `n`, for every
chosen block `j ∈ T R`, with `ρ = ρout R j` and a comparison radius `s R j`:

* **(Harnack)** for sources `a ≠ b`, every `u` with `|u - x_a|_∞ < ρ` and every `u'` with
  `|u' - x_a|_∞ < s`: `⟨σ_{x_b} σ_u⟩ ≤ H R ⟨σ_{x_b} σ_{u'}⟩`;
* **(susceptibility ratio)**
  `Σ_{|u - x_a| < ρ} ⟨σ_{x_a} σ_u⟩ ≤ κ R Σ_{|u - x_a| < s} ⟨σ_{x_a} σ_u⟩`.

Both are statements about the box two-point function alone. -/
def InfVol4BufferTwoPointHarnack (L : ℕ → ℕ) (T : ℕ → Finset ℕ) (ρout s : ℕ → ℕ → ℕ)
    (H κ : ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
    IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 →
    ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁.1 ∈ boxFinset 4 n) (h₂ : x₂.1 ∈ boxFinset 4 n)
      (h₃ : x₃.1 ∈ boxFinset 4 n) (h₄ : x₄.1 ∈ boxFinset 4 n), ∀ j ∈ T R,
      (∀ a b : Fin 4, a ≠ b →
        ∀ u ∈ ivBall n (ivQuad ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ a) (ρout R j),
        ∀ u' ∈ ivBall n (ivQuad ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ a) (s R j),
          ivCorr n (ivQuad ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ b) u ≤
            H R * ivCorr n (ivQuad ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ b) u') ∧
      (∀ a : Fin 4,
        ∑ u ∈ ivBall n (ivQuad ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ a) (ρout R j),
            ivCorr n (ivQuad ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ a) u ≤
          κ R * ∑ u ∈ ivBall n (ivQuad ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ a) (s R j),
            ivCorr n (ivQuad ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ a) u)

/-- `Z_u[1] = Z_∅⁴ · Π_i ⟨σ_{x_i} σ_u⟩` in the box. -/
theorem wInt_ivRW_one_eq_prod (n : ℕ) (X₁ X₂ X₃ X₄ u : {v // v ∈ boxFinset 4 n}) :
    wInt (ivRW n X₁ X₂ X₃ X₄ u) (fun _ => 1) =
      Sharpness.currentSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) ∅ ^ 4 *
        ∏ i : Fin 4, ivCorr n (ivQuad X₁ X₂ X₃ X₄ i) u := by
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  rw [wInt_reRootedWeight_one_eq G betaC_four_pos.le hJ X₁ X₂ X₃ X₄ u]
  simp only [currentSum_eq_expectationJ_mul G _ _ (pairSrc _ u), Fin.prod_univ_four, ivQuad,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, ivCorr]
  ring

lemma ivCorr_nonneg (n : ℕ) (a b : {v // v ∈ boxFinset 4 n}) : 0 ≤ ivCorr n a b :=
  acr_expectationJ_nonneg _ _ _ betaC_four_pos.le (unitEdgeCoupling_nonneg _) _

/-- **Discharge (P35-C11b, reduction):** the two-point buffer Harnack Prop gives #125's
`InfVol4SourceBufferWeight` with `η' = 4 H³ κ`. -/
theorem sourceBufferWeight_of_twoPointHarnack {L : ℕ → ℕ} {T : ℕ → Finset ℕ}
    {ρout s : ℕ → ℕ → ℕ} {H κ : ℕ → ℝ} (hH : ∀ R, 0 ≤ H R) (hκ : ∀ R, 0 ≤ κ R)
    (h : InfVol4BufferTwoPointHarnack L T ρout s H κ) :
    InfVol4SourceBufferWeight L T ρout fun R => 4 * H R ^ 3 * κ R := by
  classical
  filter_upwards [h] with R hR x₁ x₂ x₃ x₄ hsep
  filter_upwards [hR x₁ x₂ x₃ x₄ hsep] with n hn h₁ h₂ h₃ h₄ j hj
  obtain ⟨hhar, hchi⟩ := hn h₁ h₂ h₃ h₄ j hj
  set G := graphS 4 (boxFinset 4 n)
  set X₁ : {v // v ∈ boxFinset 4 n} := ⟨x₁.1, h₁⟩
  set X₂ : {v // v ∈ boxFinset 4 n} := ⟨x₂.1, h₂⟩
  set X₃ : {v // v ∈ boxFinset 4 n} := ⟨x₃.1, h₃⟩
  set X₄ : {v // v ∈ boxFinset 4 n} := ⟨x₄.1, h₄⟩
  set X := ivQuad X₁ X₂ X₃ X₄ with hX
  set ρ := ρout R j
  set Z0 := Sharpness.currentSum G (Ising.betaC 4) (unitEdgeCoupling G) ∅
  set P : {v // v ∈ boxFinset 4 n} → ℝ := fun u => ∏ i : Fin 4, ivCorr n (X i) u with hP
  have hP0 : ∀ u, 0 ≤ P u := fun u => Finset.prod_nonneg fun i _ => ivCorr_nonneg n _ _
  have hZ0 : 0 ≤ Z0 ^ 4 := by positivity
  have hZu : ∀ u, wInt (ivRW n X₁ X₂ X₃ X₄ u) (fun _ => 1) = Z0 ^ 4 * P u := fun u =>
    wInt_ivRW_one_eq_prod n X₁ X₂ X₃ X₄ u
  -- Step 1: the buffer indicator is at most the sum of the four ball indicators.
  have hstep1 : ∑ u : {v // v ∈ boxFinset 4 n},
      (if ρ ≤ supDist u.1 x₁.1 ∧ ρ ≤ supDist u.1 x₂.1 ∧ ρ ≤ supDist u.1 x₃.1 ∧
          ρ ≤ supDist u.1 x₄.1 then 0 else wInt (ivRW n X₁ X₂ X₃ X₄ u) (fun _ => 1)) ≤
      ∑ a : Fin 4, ∑ u ∈ ivBall n (X a) ρ, Z0 ^ 4 * P u := by
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun u => Finset.univ.filter fun a =>
      u ∈ ivBall n (X a) ρ) (by intro a u; simp)]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [hZu u]
    split_ifs with hfar
    · exact Finset.sum_nonneg fun _ _ => mul_nonneg hZ0 (hP0 u)
    · have hex : ∃ a : Fin 4, u ∈ ivBall n (X a) ρ := by
        by_contra hno
        push Not at hno
        apply hfar
        have hb : ∀ a : Fin 4, ρ ≤ supDist u.1 (X a).1 := fun a => by
          have := hno a
          simp only [ivBall, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this
          exact this
        exact ⟨hb 0, hb 1, hb 2, hb 3⟩
      obtain ⟨a, ha⟩ := hex
      exact Finset.single_le_sum (f := fun _ => Z0 ^ 4 * P u)
        (fun _ _ => mul_nonneg hZ0 (hP0 u)) (by simpa using ha)
  -- Step 2: each ball, by the Harnack-ratio inequality.
  have hstep2 : ∀ a : Fin 4, ∑ u ∈ ivBall n (X a) ρ, Z0 ^ 4 * P u ≤
      H R ^ 3 * κ R * ∑ u, Z0 ^ 4 * P u := by
    intro a
    have hsplit : ∀ u, P u = ivCorr n (X a) u * ∏ i ∈ Finset.univ.erase a, ivCorr n (X i) u :=
      fun u => (Finset.mul_prod_erase _ (fun i => ivCorr n (X i) u) (Finset.mem_univ a)).symm
    have hfar : ∀ u ∈ ivBall n (X a) ρ, ∀ u' ∈ ivBall n (X a) (s R j),
        ∏ i ∈ Finset.univ.erase a, ivCorr n (X i) u ≤
          H R ^ 3 * ∏ i ∈ Finset.univ.erase a, ivCorr n (X i) u' := by
      intro u hu u' hu'
      have hcard : (Finset.univ.erase a).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ a)]; simp
      calc ∏ i ∈ Finset.univ.erase a, ivCorr n (X i) u
          ≤ ∏ i ∈ Finset.univ.erase a, (H R * ivCorr n (X i) u') :=
            Finset.prod_le_prod₀ (fun i _ => ivCorr_nonneg n _ _) fun i hi =>
              hhar a i (Finset.ne_of_mem_erase hi).symm u hu u' hu'
        _ = H R ^ 3 * ∏ i ∈ Finset.univ.erase a, ivCorr n (X i) u' := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
    have key := sum_mul_le_harnack (ivBall n (X a) ρ) (ivBall n (X a) (s R j))
      (fun u => ivCorr n (X a) u) (fun u => ∏ i ∈ Finset.univ.erase a, ivCorr n (X i) u)
      (fun u => ivCorr_nonneg n _ _) (fun u => Finset.prod_nonneg fun i _ => ivCorr_nonneg n _ _)
      (pow_nonneg (hH R) 3) (hκ R) hfar (hchi a)
    simp_rw [← Finset.mul_sum, hsplit]
    calc Z0 ^ 4 * ∑ u ∈ ivBall n (X a) ρ, ivCorr n (X a) u *
          ∏ i ∈ Finset.univ.erase a, ivCorr n (X i) u
        ≤ Z0 ^ 4 * (H R ^ 3 * κ R * ∑ u, ivCorr n (X a) u *
          ∏ i ∈ Finset.univ.erase a, ivCorr n (X i) u) := mul_le_mul_of_nonneg_left key hZ0
      _ = H R ^ 3 * κ R * (Z0 ^ 4 * ∑ u, ivCorr n (X a) u *
          ∏ i ∈ Finset.univ.erase a, ivCorr n (X i) u) := by ring
  -- Step 3: `Σ_u Z_u[1] ≤ Z[#(C₁ ∩ C₂)]`.
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  have hstep3 : ∑ u, Z0 ^ 4 * P u ≤ ivCard n X₁ X₂ X₃ X₄ := by
    have := sum_wInt_reRootedWeight_le G betaC_four_pos.le hJ (pairSrc X₁ X₂) ∅ (pairSrc X₃ X₄) ∅
      X₁ X₃
    calc ∑ u, Z0 ^ 4 * P u = ∑ u, wInt (ivRW n X₁ X₂ X₃ X₄ u) (fun _ => 1) :=
          Finset.sum_congr rfl fun u _ => (hZu u).symm
      _ ≤ ivCard n X₁ X₂ X₃ X₄ := this
  calc _ ≤ ∑ a : Fin 4, ∑ u ∈ ivBall n (X a) ρ, Z0 ^ 4 * P u := hstep1
    _ ≤ ∑ _a : Fin 4, H R ^ 3 * κ R * ∑ u, Z0 ^ 4 * P u := Finset.sum_le_sum fun a _ => hstep2 a
    _ = 4 * H R ^ 3 * κ R * ∑ u, Z0 ^ 4 * P u := by simp; ring
    _ ≤ 4 * H R ^ 3 * κ R * ivCard n X₁ X₂ X₃ X₄ :=
        mul_le_mul_of_nonneg_left hstep3 (by have := hH R; have := hκ R; positivity)

end Triviality
end Ising
end StatMech
