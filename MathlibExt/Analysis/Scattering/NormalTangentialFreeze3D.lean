/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NegSobMultiplier3D
public import MathlibExt.Analysis.Scattering.NormalTangentialCoiso3D

/-!
# Freezing error for the tangential gauge column (nonlinear rigidity W6c-3a)

On one box the true equation for the tangential column `V = V̂_T` (one component; the tangential
frame components are treated one at a time) is the frozen one plus coefficient deviations, which
on the Fourier side are convolutions with transforms of box functions:
`(½ ξ_F + β) V + k_T ⋆ V + ½ k_x ⋆ (ξ_F V) = R`. Here `k_T` is the deviation of the order-zero
coefficient, `k_x` the deviation of the true `x̃²D_x̃` from the frozen `D₀`, and `R` collects the
right side (`−Û − ½V̂_N η − k_N ⋆ (η V̂_N)`). No box parametrix is used: in `H⁻¹`
(`conv_sobolev_le` at `s = −1`, constant `2`) both convolution terms are absorbed into the left
side once the coefficients are small in the Wiener-type norm `M(k) = ∫ |k| ⟨·⟩₁`.

## Main results

* `SmallCoeffs F kT kx` (**the named smallness condition**): `384 M(k_T)² ≤ F²` and
  `96 M(k_x)² ≤ 1`, i.e. `M(k_T) ≤ F/19.6` and `M(k_x) ≤ 0.102`. W6g′'s box choice must meet it;
  in scattering-box variables `M(k) = O(x_c + δ)` (REVIEW_W6C3_STATEMENT M1).
* `absorb_bound` (**W6c-3a**): `‖ξ_F V‖²₋₁ ≤ 96 ‖R‖²₋₁`, hence `F²‖V‖²₋₁ + ‖D₀V‖²₋₁ ≤ 96‖R‖²₋₁`,
  given the a priori finiteness `‖ξ_F V‖²₋₁ < ∞`.
* `conv_leibniz` (**Leibniz in `D₀`**, exported for W6f′/W6g′):
  `a(ν)(k ⋆ U)(ν) = (k ⋆ aU)(ν) + (ak ⋆ U)(ν)` with `a(ν) = 2πν₀`.
* `absorb_bound_D0`: the `D₀` level, `‖ξ_F D₀V‖²₋₁ ≤ 288 (‖D₀R‖²₋₁ + 192 (M(ak_T)² +
  M(ak_x)²/4) ‖R‖²₋₁)`, so `‖D₀²V‖²₋₁` is controlled too.
* `integrable_conv_ae`, `absorb_bound_D0'` (review S4): the Leibniz integrability hypotheses of
  `absorb_bound_D0` follow from `M(k) < ∞` and the a priori finiteness (Schur for `∫⁻ |k||U|`).
* `uTT_true_bound` (**W6c-3b**): one component of `u_TT = u^s + i sym(η ⊗ V_T) + k₁ ⋆ W₁ + k₂ ⋆ W₂`
  satisfies `‖u‖²₋₂ ≤ 4 (‖u^s‖²₋₂ + ∫⟨ζ⟩⁻²|V_T|² + 2M(k₁)²‖W₁‖²₋₁ + 2M(k₂)²‖W₂‖²₋₁)`;
  `uTT_true_bound_of_absorb` combines it with `absorb_bound`.
* Controls: `absorb_step_needs_finite`, `absorb_step_needs_small` (the absorption step, not the
  whole theorem: a convolution counterexample to dropping `SmallCoeffs` is not built here);
  `vT_fails_beta_half`, `symTT_needs_sqrt2` (W6c-1/W6c-2 hypotheses, review of #1761).

The true `x` enters only through `k_x` (RULING 33 Q2); here `x̃` is abstract and consumers use the
`g₁`-normal coordinate of `S_τ` (#1733, RULING 28). Not here: `𝓕(φu) = conv (𝓕φ) (𝓕u)` for
concrete `u`, the partition of unity, and whether `M(k)` is small (W6g′). No mathematical novelty
is claimed.

## References

* P. Stefanov, G. Uhlmann, A. Vasy, *Local and global boundary rigidity and the geodesic X-ray
  transform in the normal gauge*, Ann. of Math. 194 (2021), 1–95.
-/
@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.NormalTangentialFreeze3D

open Real MeasureTheory
open scoped ENNReal
open MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D (E3 V3 zetaSq)
open MathlibExt.Analysis.Scattering.NormalGaugeSpaces3D (xiSq symXiF norm_sq_symXiF sobWt)
open MathlibExt.Analysis.Scattering.NegSobMultiplier3D (conv aw conv_sobolev_le measurable_aw)
open MathlibExt.Analysis.Scattering.NormalTangentialCoiso3D (aSym norm_half_xi_add_ge
  measurable_aSym etaVec zetaSq_eq C2 norm_sq_C2)

/-! ## 1. Norms and the smallness condition -/

/-- `‖f‖²_s = ∫ ⟨ν⟩_F^{2s} |f|²` (lower integral, no integrability side conditions). -/
def nrm (F : ℝ) (s : ℤ) (f : E3 → ℂ) : ℝ≥0∞ := ∫⁻ ν, ENNReal.ofReal (sobWt F s ν) * ‖f ν‖ₑ ^ 2

/-- The Wiener-type coefficient norm `M(k) = ∫ |k| ⟨·⟩₁` (`conv_sobolev_le`'s weight, `s = −1`). -/
def cM (k : E3 → ℂ) : ℝ≥0∞ := ∫⁻ z, ‖k z‖ₑ * aw (-1) z

/-- `(ξ_F V)(ν) = (2πν₀ + iF) V(ν)`. -/
def xiV (F : ℝ) (V : E3 → ℂ) (ν : E3) : ℂ := symXiF F ν * V ν

/-- `(D₀ V)(ν) = 2πν₀ V(ν)`. -/
def dV (V : E3 → ℂ) (ν : E3) : ℂ := (aSym ν : ℂ) * V ν

/-- **The named smallness condition** (RULING 33): `384 M(k_T)² ≤ F²` and `96 M(k_x)² ≤ 1`. -/
def SmallCoeffs (F : ℝ) (kT kx : E3 → ℂ) : Prop :=
  384 * cM kT ^ 2 ≤ ENNReal.ofReal (F ^ 2) ∧ 96 * cM kx ^ 2 ≤ 1

lemma conv_nrm_le {F : ℝ} (hF : 1 ≤ F) {k U : E3 → ℂ} (hk : Measurable k) (hU : Measurable U) :
    nrm F (-1) (conv k U) ≤ 2 * cM k ^ 2 * nrm F (-1) U := by
  have := conv_sobolev_le hF (-1) hk hU
  simpa [nrm, cM] using this

lemma measurable_symXiF (F : ℝ) : Measurable (symXiF F) := by
  unfold symXiF; fun_prop

lemma measurable_xiV (F : ℝ) {V : E3 → ℂ} (hV : Measurable V) : Measurable (xiV F V) :=
  (measurable_symXiF F).mul hV

lemma measurable_dV {V : E3 → ℂ} (hV : Measurable V) : Measurable (dV V) :=
  (Complex.measurable_ofReal.comp measurable_aSym).mul hV

lemma measurable_conv {k U : E3 → ℂ} (hk : Measurable k) (hU : Measurable U) :
    Measurable (conv k U) := by
  have hf : StronglyMeasurable (Function.uncurry fun (ν z : E3) => k z * U (ν - z)) :=
    ((hk.comp measurable_snd).mul (hU.comp (measurable_fst.sub measurable_snd))).stronglyMeasurable
  exact hf.integral_prod_right'.measurable

/-! ## 2. Pointwise inequalities -/

lemma enorm_sq_eq (x : ℂ) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-- `|ξ_F v|² ≤ 48 (|r|² + |a|² + |b|²/4)` when `(½ξ_F + β) v = r − a − ½ b`. -/
lemma pt_core {F : ℝ} (hF : 0 ≤ F) {β : ℂ} (hβ : ‖β‖ ≤ F / 4) {ν : E3} {v r a b : ℂ}
    (h : ((1 / 2 : ℂ) * symXiF F ν + β) * v = r - a - (1 / 2 : ℂ) * b) :
    ‖symXiF F ν * v‖ₑ ^ 2 ≤ 48 * (‖r‖ₑ ^ 2 + ‖a‖ₑ ^ 2 + ‖b‖ₑ ^ 2 / 4) := by
  have h1 : ‖symXiF F ν‖ / 4 * ‖v‖ ≤ ‖r‖ + ‖a‖ + ‖b‖ / 2 := by
    calc ‖symXiF F ν‖ / 4 * ‖v‖ ≤ ‖((1 / 2 : ℂ) * symXiF F ν + β) * v‖ := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (norm_half_xi_add_ge hF hβ ν) (norm_nonneg _)
      _ = ‖r - a - (1 / 2 : ℂ) * b‖ := by rw [h]
      _ ≤ ‖r‖ + ‖a‖ + ‖(1 / 2 : ℂ) * b‖ := by
          refine (norm_sub_le _ _).trans ?_
          gcongr; exact norm_sub_le _ _
      _ = ‖r‖ + ‖a‖ + ‖b‖ / 2 := by rw [norm_mul]; norm_num; ring
  have h2 : ‖symXiF F ν * v‖ ^ 2 ≤ 48 * (‖r‖ ^ 2 + ‖a‖ ^ 2 + ‖b‖ ^ 2 / 4) := by
    rw [norm_mul]
    have hx := norm_nonneg (symXiF F ν); have hv := norm_nonneg v
    have hr := norm_nonneg r; have ha := norm_nonneg a; have hb := norm_nonneg b
    have h3 : ‖symXiF F ν‖ * ‖v‖ ≤ 4 * (‖r‖ + ‖a‖ + ‖b‖ / 2) := by linarith
    have h4 : (‖symXiF F ν‖ * ‖v‖) ^ 2 ≤ (4 * (‖r‖ + ‖a‖ + ‖b‖ / 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h3 2
    nlinarith [sq_nonneg (‖r‖ - ‖a‖), sq_nonneg (‖r‖ - ‖b‖ / 2), sq_nonneg (‖a‖ - ‖b‖ / 2)]
  rw [enorm_sq_eq, enorm_sq_eq, enorm_sq_eq, enorm_sq_eq]
  calc ENNReal.ofReal (‖symXiF F ν * v‖ ^ 2)
      ≤ ENNReal.ofReal (48 * (‖r‖ ^ 2 + ‖a‖ ^ 2 + ‖b‖ ^ 2 / 4)) := ENNReal.ofReal_le_ofReal h2
    _ = _ := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num

/-- `|ξ_F|² ≥ F²` in `ℝ≥0∞` form: `F² |V|² ≤ |ξ_F V|²`. -/
lemma pt_F_le (F : ℝ) (ν : E3) (v : ℂ) :
    ENNReal.ofReal (F ^ 2) * ‖v‖ₑ ^ 2 ≤ ‖symXiF F ν * v‖ₑ ^ 2 := by
  rw [enorm_sq_eq, enorm_sq_eq, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [norm_mul, mul_pow, norm_sq_symXiF, xiSq]
  have := sq_nonneg (2 * π * ν 0); have := sq_nonneg ‖v‖; nlinarith

/-! ## 3. Absorption (W6c-3a) -/

lemma nrm_F_le (F : ℝ) (V : E3 → ℂ) :
    ENNReal.ofReal (F ^ 2) * nrm F (-1) V ≤ nrm F (-1) (xiV F V) := by
  unfold nrm
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ν => ?_
  calc ENNReal.ofReal (F ^ 2) * (ENNReal.ofReal (sobWt F (-1) ν) * ‖V ν‖ₑ ^ 2)
      = ENNReal.ofReal (sobWt F (-1) ν) * (ENNReal.ofReal (F ^ 2) * ‖V ν‖ₑ ^ 2) := by ring
    _ ≤ _ := by gcongr; exact pt_F_le F ν (V ν)

/-- `A ≤ c + A/2`, `A ≠ ∞` gives `A ≤ 2c`. -/
lemma le_two_mul_of_le_add_half {A c : ℝ≥0∞} (hA : A ≠ ∞) (h : A ≤ c + A / 2) : A ≤ 2 * c := by
  have hA2 : A / 2 ≠ ∞ := ENNReal.div_ne_top hA (by norm_num)
  have e : A = A / 2 + A / 2 := (ENNReal.add_halves A).symm
  have h' : A / 2 + A / 2 ≤ c + A / 2 := by rw [← e]; exact h
  have h'' : A / 2 ≤ c := (ENNReal.add_le_add_iff_right hA2).1 h'
  calc A = 2 * (A / 2) := by rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
    _ ≤ 2 * c := by gcongr

/-- **W6c-3a (absorption).** For `1 ≤ F`, `‖β‖ ≤ F/4`, measurable `k_T`, `k_x`, `V`, `R`, the
true box equation `(½ξ_F + β) V = R − k_T ⋆ V − ½ k_x ⋆ (ξ_F V)` a.e., the named smallness
condition and the a priori finiteness `‖ξ_F V‖²₋₁ < ∞`: `‖ξ_F V‖²₋₁ ≤ 96 ‖R‖²₋₁`. -/
theorem absorb_bound {F : ℝ} (hF : 1 ≤ F) {β : ℂ} (hβ : ‖β‖ ≤ F / 4) {kT kx V R : E3 → ℂ}
    (hkT : Measurable kT) (hkx : Measurable kx) (hV : Measurable V) (hR : Measurable R)
    (hS : SmallCoeffs F kT kx) (hfin : nrm F (-1) (xiV F V) ≠ ∞)
    (heq : ∀ᵐ ν, ((1 / 2 : ℂ) * symXiF F ν + β) * V ν =
      R ν - conv kT V ν - (1 / 2 : ℂ) * conv kx (xiV F V) ν) :
    nrm F (-1) (xiV F V) ≤ 96 * nrm F (-1) R := by
  set W : E3 → ℝ≥0∞ := fun ν => ENNReal.ofReal (sobWt F (-1) ν)
  set A := nrm F (-1) (xiV F V)
  have hF0 : 0 ≤ F := by linarith
  have hW : Measurable W := ENNReal.measurable_ofReal.comp
    (NegSobMultiplier3D.measurable_sobWt F (-1))
  have hc1 : Measurable (conv kT V) := measurable_conv hkT hV
  have hc2 : Measurable (conv kx (xiV F V)) := measurable_conv hkx (measurable_xiV F hV)
  -- integrate the pointwise bound
  have hpt : ∀ᵐ ν, W ν * ‖xiV F V ν‖ₑ ^ 2 ≤ 48 * (W ν * ‖R ν‖ₑ ^ 2 +
      W ν * ‖conv kT V ν‖ₑ ^ 2 + W ν * ‖conv kx (xiV F V) ν‖ₑ ^ 2 / 4) := heq.mono fun ν h => by
    have := pt_core hF0 hβ h
    calc W ν * ‖xiV F V ν‖ₑ ^ 2 ≤ W ν * (48 * (‖R ν‖ₑ ^ 2 + ‖conv kT V ν‖ₑ ^ 2 +
          ‖conv kx (xiV F V) ν‖ₑ ^ 2 / 4)) := by gcongr; exact this
      _ = _ := by simp only [div_eq_mul_inv]; ring
  have hsplit : ∫⁻ ν, 48 * (W ν * ‖R ν‖ₑ ^ 2 + W ν * ‖conv kT V ν‖ₑ ^ 2 +
      W ν * ‖conv kx (xiV F V) ν‖ₑ ^ 2 / 4) =
      48 * (nrm F (-1) R + nrm F (-1) (conv kT V) + nrm F (-1) (conv kx (xiV F V)) / 4) := by
    have m1 : Measurable fun ν => W ν * ‖R ν‖ₑ ^ 2 := hW.mul (hR.eNorm.pow_const 2)
    have m2 : Measurable fun ν => W ν * ‖conv kT V ν‖ₑ ^ 2 := hW.mul (hc1.eNorm.pow_const 2)
    rw [lintegral_const_mul' _ _ (by norm_num)]
    congr 1
    simp only [div_eq_mul_inv]
    rw [lintegral_add_left (f := fun ν => W ν * ‖R ν‖ₑ ^ 2 + W ν * ‖conv kT V ν‖ₑ ^ 2)
      (m1.add m2), lintegral_add_left m1, lintegral_mul_const' _ _ (by norm_num)]
    rfl
  have hA : A ≤ 48 * (nrm F (-1) R + nrm F (-1) (conv kT V) +
      nrm F (-1) (conv kx (xiV F V)) / 4) := (lintegral_mono_ae hpt).trans_eq hsplit
  -- the two convolution terms
  have h1 : 48 * nrm F (-1) (conv kT V) ≤ A / 4 := by
    have hc := conv_nrm_le hF hkT hV
    have hB := nrm_F_le F V
    calc 48 * nrm F (-1) (conv kT V) ≤ 48 * (2 * cM kT ^ 2 * nrm F (-1) V) := by gcongr
      _ = (384 * cM kT ^ 2) * nrm F (-1) V / 4 := by
          rw [ENNReal.eq_div_iff (by norm_num) (by norm_num)]; ring
      _ ≤ ENNReal.ofReal (F ^ 2) * nrm F (-1) V / 4 := by gcongr; exact hS.1
      _ ≤ A / 4 := by gcongr
  have h2 : 48 * (nrm F (-1) (conv kx (xiV F V)) / 4) ≤ A / 4 := by
    have hc := conv_nrm_le hF hkx (measurable_xiV F hV)
    calc 48 * (nrm F (-1) (conv kx (xiV F V)) / 4)
        ≤ 48 * (2 * cM kx ^ 2 * A / 4) := by gcongr
      _ = (96 * cM kx ^ 2) * A / 4 := by simp only [div_eq_mul_inv]; ring
      _ ≤ 1 * A / 4 := by gcongr; exact hS.2
      _ = A / 4 := by rw [one_mul]
  have hA' : A ≤ 48 * nrm F (-1) R + A / 2 := by
    calc A ≤ 48 * nrm F (-1) R + 48 * nrm F (-1) (conv kT V) +
          48 * (nrm F (-1) (conv kx (xiV F V)) / 4) := by
          refine hA.trans (le_of_eq ?_); ring
      _ ≤ 48 * nrm F (-1) R + A / 4 + A / 4 := by gcongr
      _ = 48 * nrm F (-1) R + A / 2 := by
          rw [add_assoc, ENNReal.div_add_div_same, ← two_mul,
            show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
            ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]
  calc A ≤ 2 * (48 * nrm F (-1) R) := le_two_mul_of_le_add_half hfin hA'
    _ = 96 * nrm F (-1) R := by rw [← mul_assoc]; norm_num

/-- The `‖ξ_F V‖²₋₁` norm splits as `F²‖V‖²₋₁ + ‖D₀V‖²₋₁`. -/
lemma nrm_xiV_eq (F : ℝ) (V : E3 → ℂ) (hV : Measurable V) :
    nrm F (-1) (xiV F V) = ENNReal.ofReal (F ^ 2) * nrm F (-1) V + nrm F (-1) (dV V) := by
  set W : E3 → ℝ≥0∞ := fun ν => ENNReal.ofReal (sobWt F (-1) ν)
  have hW : Measurable W := ENNReal.measurable_ofReal.comp
    (NegSobMultiplier3D.measurable_sobWt F (-1))
  have hpt : ∀ ν, W ν * ‖xiV F V ν‖ₑ ^ 2 =
      ENNReal.ofReal (F ^ 2) * (W ν * ‖V ν‖ₑ ^ 2) + W ν * ‖dV V ν‖ₑ ^ 2 := fun ν => by
    have hw : 0 ≤ sobWt F (-1) ν := by
      unfold sobWt; exact zpow_nonneg (by unfold zetaSq; positivity) _
    simp only [W, xiV, dV]
    rw [enorm_sq_eq, enorm_sq_eq, enorm_sq_eq, norm_mul, norm_mul, mul_pow, mul_pow,
      norm_sq_symXiF, xiSq, Complex.norm_real, Real.norm_eq_abs, sq_abs, aSym,
      ← ENNReal.ofReal_mul hw, ← ENNReal.ofReal_mul hw, ← ENNReal.ofReal_mul hw,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  unfold nrm
  have hm : Measurable fun ν => ENNReal.ofReal (F ^ 2) * (W ν * ‖V ν‖ₑ ^ 2) :=
    (hW.mul (hV.eNorm.pow_const 2)).const_mul _
  rw [lintegral_congr hpt, lintegral_add_left hm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- **W6c-3a, stated in the plan's form**: `F²‖V‖²₋₁ + ‖D₀V‖²₋₁ ≤ 96 ‖R‖²₋₁`. -/
theorem absorb_bound' {F : ℝ} (hF : 1 ≤ F) {β : ℂ} (hβ : ‖β‖ ≤ F / 4) {kT kx V R : E3 → ℂ}
    (hkT : Measurable kT) (hkx : Measurable kx) (hV : Measurable V) (hR : Measurable R)
    (hS : SmallCoeffs F kT kx) (hfin : nrm F (-1) (xiV F V) ≠ ∞)
    (heq : ∀ᵐ ν, ((1 / 2 : ℂ) * symXiF F ν + β) * V ν =
      R ν - conv kT V ν - (1 / 2 : ℂ) * conv kx (xiV F V) ν) :
    ENNReal.ofReal (F ^ 2) * nrm F (-1) V + nrm F (-1) (dV V) ≤ 96 * nrm F (-1) R := by
  rw [← nrm_xiV_eq F V hV]; exact absorb_bound hF hβ hkT hkx hV hR hS hfin heq

/-! ## 4. Leibniz in `D₀` and the `D₀` level -/

/-- **Leibniz in `D₀`** (Fourier side): `a(ν) (k ⋆ U)(ν) = (k ⋆ aU)(ν) + (ak ⋆ U)(ν)`,
`a(ν) = 2πν₀`, i.e. `[D₀, φ·] = (∂₀φ)·` after `𝓕`. Exported for W6f′ and W6g′. -/
theorem conv_leibniz {k U : E3 → ℂ} {ν : E3} (h1 : Integrable fun z => k z * dV U (ν - z))
    (h2 : Integrable fun z => dV k z * U (ν - z)) :
    (aSym ν : ℂ) * conv k U ν = conv k (dV U) ν + conv (dV k) U ν := by
  unfold conv
  rw [← integral_add h1 h2, ← integral_const_mul]
  congr 1; ext z
  simp only [dV, aSym, PiLp.sub_apply]
  push_cast; ring

lemma xiV_dV (F : ℝ) (V : E3 → ℂ) : xiV F (dV V) = dV (xiV F V) := by
  funext ν; simp only [xiV, dV]; ring

/-- `|r − a − ½b|² ≤ 3(|r|² + |a|² + |b|²/4)`. -/
lemma enorm_sub_sub_half_sq (r a b : ℂ) :
    ‖r - a - (1 / 2 : ℂ) * b‖ₑ ^ 2 ≤ 3 * (‖r‖ₑ ^ 2 + ‖a‖ₑ ^ 2 + ‖b‖ₑ ^ 2 / 4) := by
  have h1 : ‖r - a - (1 / 2 : ℂ) * b‖ ≤ ‖r‖ + ‖a‖ + ‖b‖ / 2 := by
    calc ‖r - a - (1 / 2 : ℂ) * b‖ ≤ ‖r‖ + ‖a‖ + ‖(1 / 2 : ℂ) * b‖ := by
          refine (norm_sub_le _ _).trans ?_
          gcongr; exact norm_sub_le _ _
      _ = ‖r‖ + ‖a‖ + ‖b‖ / 2 := by rw [norm_mul]; norm_num; ring
  have h2 : ‖r - a - (1 / 2 : ℂ) * b‖ ^ 2 ≤ 3 * (‖r‖ ^ 2 + ‖a‖ ^ 2 + ‖b‖ ^ 2 / 4) := by
    have hr := norm_nonneg r; have ha := norm_nonneg a; have hb := norm_nonneg b
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖r‖ - ‖a‖), sq_nonneg (‖r‖ - ‖b‖ / 2), sq_nonneg (‖a‖ - ‖b‖ / 2)]
  rw [enorm_sq_eq, enorm_sq_eq, enorm_sq_eq, enorm_sq_eq]
  calc ENNReal.ofReal (‖r - a - (1 / 2 : ℂ) * b‖ ^ 2)
      ≤ ENNReal.ofReal (3 * (‖r‖ ^ 2 + ‖a‖ ^ 2 + ‖b‖ ^ 2 / 4)) := ENNReal.ofReal_le_ofReal h2
    _ = _ := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num

lemma nrm_sub3_le (F : ℝ) {r a b : E3 → ℂ} (hr : Measurable r) (ha : Measurable a) :
    nrm F (-1) (fun ν => r ν - a ν - (1 / 2 : ℂ) * b ν) ≤
      3 * (nrm F (-1) r + nrm F (-1) a + nrm F (-1) b / 4) := by
  set W : E3 → ℝ≥0∞ := fun ν => ENNReal.ofReal (sobWt F (-1) ν)
  have hW : Measurable W := ENNReal.measurable_ofReal.comp
    (NegSobMultiplier3D.measurable_sobWt F (-1))
  have m1 : Measurable fun ν => W ν * ‖r ν‖ₑ ^ 2 := hW.mul (hr.eNorm.pow_const 2)
  have m2 : Measurable fun ν => W ν * ‖a ν‖ₑ ^ 2 := hW.mul (ha.eNorm.pow_const 2)
  unfold nrm
  calc ∫⁻ ν, W ν * ‖r ν - a ν - (1 / 2 : ℂ) * b ν‖ₑ ^ 2
      ≤ ∫⁻ ν, 3 * (W ν * ‖r ν‖ₑ ^ 2 + W ν * ‖a ν‖ₑ ^ 2 + W ν * ‖b ν‖ₑ ^ 2 * 4⁻¹) := by
        refine lintegral_mono fun ν => ?_
        calc W ν * ‖r ν - a ν - (1 / 2 : ℂ) * b ν‖ₑ ^ 2
            ≤ W ν * (3 * (‖r ν‖ₑ ^ 2 + ‖a ν‖ₑ ^ 2 + ‖b ν‖ₑ ^ 2 / 4)) := by
              gcongr; exact enorm_sub_sub_half_sq _ _ _
          _ = _ := by simp only [div_eq_mul_inv]; ring
    _ = _ := by
        rw [lintegral_const_mul' _ _ (by norm_num)]
        congr 1
        rw [lintegral_add_left (f := fun ν => W ν * ‖r ν‖ₑ ^ 2 + W ν * ‖a ν‖ₑ ^ 2) (m1.add m2),
          lintegral_add_left m1, lintegral_mul_const' _ _ (by norm_num), div_eq_mul_inv]

/-- **W6c-3a, `D₀` level.** Same hypotheses as `absorb_bound`, plus the a priori finiteness of
`‖ξ_F D₀V‖²₋₁`, measurability of `D₀R`, and a.e. integrability of the four Leibniz integrands.
Then `‖ξ_F D₀V‖²₋₁ ≤ 288 (‖D₀R‖²₋₁ + (192 M(ak_T)² + 48 M(ak_x)²) ‖R‖²₋₁)`, which bounds
`F²‖D₀V‖²₋₁ + ‖D₀²V‖²₋₁`. -/
theorem absorb_bound_D0 {F : ℝ} (hF : 1 ≤ F) {β : ℂ} (hβ : ‖β‖ ≤ F / 4) {kT kx V R : E3 → ℂ}
    (hkT : Measurable kT) (hkx : Measurable kx) (hV : Measurable V) (hR : Measurable R)
    (hS : SmallCoeffs F kT kx) (hfin : nrm F (-1) (xiV F V) ≠ ∞)
    (hfin1 : nrm F (-1) (xiV F (dV V)) ≠ ∞)
    (hI : ∀ᵐ ν, (Integrable fun z => kT z * dV V (ν - z)) ∧
      (Integrable fun z => dV kT z * V (ν - z)) ∧
      (Integrable fun z => kx z * dV (xiV F V) (ν - z)) ∧
      (Integrable fun z => dV kx z * xiV F V (ν - z)))
    (heq : ∀ᵐ ν, ((1 / 2 : ℂ) * symXiF F ν + β) * V ν =
      R ν - conv kT V ν - (1 / 2 : ℂ) * conv kx (xiV F V) ν) :
    nrm F (-1) (xiV F (dV V)) ≤
      288 * (nrm F (-1) (dV R) + (192 * cM (dV kT) ^ 2 + 48 * cM (dV kx) ^ 2) * nrm F (-1) R) := by
  have hdV := measurable_dV hV
  have hxV := measurable_xiV F hV
  set R' : E3 → ℂ := fun ν =>
    dV R ν - conv (dV kT) V ν - (1 / 2 : ℂ) * conv (dV kx) (xiV F V) ν
  have hc1 : Measurable (conv (dV kT) V) := measurable_conv (measurable_dV hkT) hV
  have hR' : Measurable R' :=
    ((measurable_dV hR).sub hc1).sub
      (measurable_const.mul (measurable_conv (measurable_dV hkx) hxV))
  -- the equation for `D₀V`
  have heq' : ∀ᵐ ν, ((1 / 2 : ℂ) * symXiF F ν + β) * dV V ν =
      R' ν - conv kT (dV V) ν - (1 / 2 : ℂ) * conv kx (xiV F (dV V)) ν := by
    filter_upwards [heq, hI] with ν h ⟨i1, i2, i3, i4⟩
    have l1 := conv_leibniz i1 i2
    have l2 := conv_leibniz i3 i4
    rw [xiV_dV]
    calc ((1 / 2 : ℂ) * symXiF F ν + β) * dV V ν
        = (aSym ν : ℂ) * (((1 / 2 : ℂ) * symXiF F ν + β) * V ν) := by simp only [dV]; ring
      _ = (aSym ν : ℂ) * R ν - (aSym ν : ℂ) * conv kT V ν -
            (1 / 2 : ℂ) * ((aSym ν : ℂ) * conv kx (xiV F V) ν) := by rw [h]; ring
      _ = _ := by rw [l1, l2]; simp only [R', dV]; ring
  have h1 := absorb_bound hF hβ hkT hkx hdV hR' hS hfin1 heq'
  -- bound `R'` by the first level
  have hA := absorb_bound hF hβ hkT hkx hV hR hS hfin heq
  have hVle : nrm F (-1) V ≤ nrm F (-1) (xiV F V) := by
    have h := nrm_F_le F V
    have h1F : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (F ^ 2) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
    calc nrm F (-1) V = 1 * nrm F (-1) V := (one_mul _).symm
      _ ≤ ENNReal.ofReal (F ^ 2) * nrm F (-1) V := by gcongr
      _ ≤ _ := h
  have hc1n : nrm F (-1) (conv (dV kT) V) ≤ 2 * cM (dV kT) ^ 2 * (96 * nrm F (-1) R) :=
    (conv_nrm_le hF (measurable_dV hkT) hV).trans (by gcongr; exact hVle.trans hA)
  have hc2n : nrm F (-1) (conv (dV kx) (xiV F V)) ≤ 2 * cM (dV kx) ^ 2 * (96 * nrm F (-1) R) :=
    (conv_nrm_le hF (measurable_dV hkx) hxV).trans (by gcongr)
  have hR'n := nrm_sub3_le F (b := conv (dV kx) (xiV F V)) (measurable_dV hR) hc1
  calc nrm F (-1) (xiV F (dV V)) ≤ 96 * nrm F (-1) R' := h1
    _ ≤ 96 * (3 * (nrm F (-1) (dV R) + 2 * cM (dV kT) ^ 2 * (96 * nrm F (-1) R) +
          2 * cM (dV kx) ^ 2 * (96 * nrm F (-1) R) / 4)) := by
        gcongr; exact hR'n.trans (by gcongr)
    _ = _ := by
        have e : 2 * cM (dV kx) ^ 2 * (96 * nrm F (-1) R) / 4 =
            48 * cM (dV kx) ^ 2 * nrm F (-1) R := by
          rw [eq_comm, ENNReal.eq_div_iff (by norm_num) (by norm_num)]; ring
        rw [e]; ring

/-! ## 4b. The Leibniz integrability hypotheses are automatic (review S4) -/

/-- `conv_sobolev_le` with the absolute convolution `∫⁻ |k(z)| |U(ν − z)|` (lower integral) on the
left; the same Schur proof. -/
lemma absconv_sobolev_le {F : ℝ} (hF : 1 ≤ F) {k U : E3 → ℂ} (hk : Measurable k)
    (hU : Measurable U) :
    ∫⁻ ν, ENNReal.ofReal (sobWt F (-1) ν) * (∫⁻ z, ‖k z‖ₑ * ‖U (ν - z)‖ₑ) ^ 2 ≤
      2 * cM k ^ 2 * nrm F (-1) U := by
  set s : ℤ := -1
  set W : E3 → ℝ≥0∞ := fun ν => ENNReal.ofReal (sobWt F s ν)
  set M := ∫⁻ z, ‖k z‖ₑ * aw s z
  have hW : Measurable W := ENNReal.measurable_ofReal.comp
    (NegSobMultiplier3D.measurable_sobWt F s)
  have hke : Measurable fun z => ‖k z‖ₑ := hk.eNorm
  have hUe : Measurable fun z => ‖U z‖ₑ := hU.eNorm
  have hP : ∀ ν z, W ν ≤ 2 ^ s.natAbs * (aw s z * aw s z) * W (ν - z) := fun ν z => by
    simp only [W, NegSobMultiplier3D.aw_sq]
    have := FrozenHodgeGrad3D.zetaSq_pos one_pos z
    have h2 : (2 : ℝ≥0∞) ^ s.natAbs = ENNReal.ofReal ((2 : ℝ) ^ s.natAbs) := by
      rw [ENNReal.ofReal_pow (by norm_num)]; simp
    rw [h2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (NegSobMultiplier3D.peetre_zpow hF s ν z)
  have hpt : ∀ ν, W ν * (∫⁻ z, ‖k z‖ₑ * ‖U (ν - z)‖ₑ) ^ 2 ≤
      2 ^ s.natAbs * M * ∫⁻ z, ‖k z‖ₑ * aw s z * (W (ν - z) * ‖U (ν - z)‖ₑ ^ 2) := fun ν => by
    have hUs : Measurable fun z => ‖U (ν - z)‖ₑ := hUe.comp (measurable_const.sub measurable_id)
    have h2 := NegSobMultiplier3D.lintegral_mul_sq_le hke hUs (measurable_aw s)
      (NegSobMultiplier3D.aw_ne_zero s) (NegSobMultiplier3D.aw_ne_top s)
    calc W ν * (∫⁻ z, ‖k z‖ₑ * ‖U (ν - z)‖ₑ) ^ 2
        ≤ W ν * (M * ∫⁻ z, ‖k z‖ₑ * (aw s z)⁻¹ * ‖U (ν - z)‖ₑ ^ 2) := by gcongr
      _ = M * ∫⁻ z, W ν * (‖k z‖ₑ * (aw s z)⁻¹ * ‖U (ν - z)‖ₑ ^ 2) := by
          rw [lintegral_const_mul' (W ν) _ ENNReal.ofReal_ne_top]; ring
      _ ≤ M * ∫⁻ z, 2 ^ s.natAbs * (‖k z‖ₑ * aw s z * (W (ν - z) * ‖U (ν - z)‖ₑ ^ 2)) := by
          refine mul_le_mul_right (lintegral_mono fun z => ?_) M
          have hinv : (aw s z * aw s z) * (aw s z)⁻¹ = aw s z := by
            rw [mul_assoc, ENNReal.mul_inv_cancel (NegSobMultiplier3D.aw_ne_zero s z)
              (NegSobMultiplier3D.aw_ne_top s z), mul_one]
          calc W ν * (‖k z‖ₑ * (aw s z)⁻¹ * ‖U (ν - z)‖ₑ ^ 2)
              ≤ 2 ^ s.natAbs * (aw s z * aw s z) * W (ν - z) *
                  (‖k z‖ₑ * (aw s z)⁻¹ * ‖U (ν - z)‖ₑ ^ 2) := by gcongr; exact hP ν z
            _ = 2 ^ s.natAbs * (‖k z‖ₑ * ((aw s z * aw s z) * (aw s z)⁻¹) *
                  (W (ν - z) * ‖U (ν - z)‖ₑ ^ 2)) := by ring
            _ = _ := by rw [hinv]
      _ = 2 ^ s.natAbs * M * ∫⁻ z, ‖k z‖ₑ * aw s z * (W (ν - z) * ‖U (ν - z)‖ₑ ^ 2) := by
          rw [lintegral_const_mul' _ _ (by simp)]; ring
  have hmeas : Measurable (Function.uncurry fun ν z =>
      ‖k z‖ₑ * aw s z * (W (ν - z) * ‖U (ν - z)‖ₑ ^ 2)) := by
    have hs : Measurable fun p : E3 × E3 => p.1 - p.2 := measurable_fst.sub measurable_snd
    exact ((hke.comp measurable_snd).mul ((measurable_aw s).comp measurable_snd)).mul
      ((hW.comp hs).mul ((hUe.comp hs).pow_const 2))
  calc ∫⁻ ν, W ν * (∫⁻ z, ‖k z‖ₑ * ‖U (ν - z)‖ₑ) ^ 2
      ≤ ∫⁻ ν, 2 ^ s.natAbs * M *
          ∫⁻ z, ‖k z‖ₑ * aw s z * (W (ν - z) * ‖U (ν - z)‖ₑ ^ 2) := lintegral_mono hpt
    _ = 2 ^ s.natAbs * M *
          ∫⁻ z, ∫⁻ ν, ‖k z‖ₑ * aw s z * (W (ν - z) * ‖U (ν - z)‖ₑ ^ 2) := by
        rw [lintegral_const_mul (2 ^ s.natAbs * M)
          (f := fun ν => ∫⁻ z, ‖k z‖ₑ * aw s z * (W (ν - z) * ‖U (ν - z)‖ₑ ^ 2))
          (by exact hmeas.lintegral_prod_right'), lintegral_lintegral_swap hmeas.aemeasurable]
    _ = 2 ^ s.natAbs * M * ∫⁻ z, ‖k z‖ₑ * aw s z * ∫⁻ ν, W ν * ‖U ν‖ₑ ^ 2 := by
        congr 1; refine lintegral_congr fun z => ?_
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top eNorm_ne_top
          (NegSobMultiplier3D.aw_ne_top s z)),
          lintegral_sub_right_eq_self (fun ν => W ν * ‖U ν‖ₑ ^ 2) z]
    _ = 2 * cM k ^ 2 * nrm F (-1) U := by
        rw [lintegral_mul_const (f := fun z => ‖k z‖ₑ * aw s z) _ (hke.mul (measurable_aw s))]
        simp only [s, cM, nrm, W, M]; norm_num; ring

/-- **Review S4.** If `M(k) < ∞` and `‖U‖²₋₁ < ∞` (`1 ≤ F`), then `z ↦ k(z) U(ν − z)` is
integrable for a.e. `ν`. -/
theorem integrable_conv_ae {F : ℝ} (hF : 1 ≤ F) {k U : E3 → ℂ} (hk : Measurable k)
    (hU : Measurable U) (hM : cM k ≠ ∞) (hN : nrm F (-1) U ≠ ∞) :
    ∀ᵐ ν, Integrable fun z => k z * U (ν - z) := by
  have hF0 : 0 < F := by linarith
  set G : E3 → ℝ≥0∞ := fun ν => ∫⁻ z, ‖k z‖ₑ * ‖U (ν - z)‖ₑ
  have hmeas : Measurable (Function.uncurry fun ν z => ‖k z‖ₑ * ‖U (ν - z)‖ₑ) :=
    (hk.eNorm.comp measurable_snd).mul (hU.eNorm.comp (measurable_fst.sub measurable_snd))
  have hG : Measurable G := hmeas.lintegral_prod_right'
  have hW : Measurable fun ν => ENNReal.ofReal (sobWt F (-1) ν) := ENNReal.measurable_ofReal.comp
    (NegSobMultiplier3D.measurable_sobWt F (-1))
  have hfin : ∫⁻ ν, ENNReal.ofReal (sobWt F (-1) ν) * G ν ^ 2 ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num)
      (ENNReal.pow_ne_top hM)) hN) (absconv_sobolev_le hF hk hU)
  have hae := ae_lt_top (hW.mul (hG.pow_const 2)) hfin
  filter_upwards [hae] with ν hν
  simp only [Pi.mul_apply] at hν
  have hw : ENNReal.ofReal (sobWt F (-1) ν) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact NormalGaugeSpaces3D.sobWt_pos hF0 _ ν
  have hG2 : G ν ^ 2 ≠ ∞ := by
    intro h; rw [h, ENNReal.mul_top hw] at hν; exact lt_irrefl _ hν
  have hGν : G ν ≠ ∞ := fun h => hG2 (by rw [h]; simp)
  refine ⟨(hk.mul (hU.comp (measurable_const.sub measurable_id))).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  simp_rw [eNorm_mul]
  exact lt_top_iff_ne_top.2 hGν

/-- **W6c-3a, `D₀` level, without `hI`**: the four Leibniz integrability hypotheses follow from
`M(k_T), M(k_x), M(ak_T), M(ak_x) < ∞` and the two a priori finiteness hypotheses. -/
theorem absorb_bound_D0' {F : ℝ} (hF : 1 ≤ F) {β : ℂ} (hβ : ‖β‖ ≤ F / 4) {kT kx V R : E3 → ℂ}
    (hkT : Measurable kT) (hkx : Measurable kx) (hV : Measurable V) (hR : Measurable R)
    (hS : SmallCoeffs F kT kx) (hfin : nrm F (-1) (xiV F V) ≠ ∞)
    (hfin1 : nrm F (-1) (xiV F (dV V)) ≠ ∞)
    (hMT : cM kT ≠ ∞) (hMx : cM kx ≠ ∞) (hMT1 : cM (dV kT) ≠ ∞) (hMx1 : cM (dV kx) ≠ ∞)
    (heq : ∀ᵐ ν, ((1 / 2 : ℂ) * symXiF F ν + β) * V ν =
      R ν - conv kT V ν - (1 / 2 : ℂ) * conv kx (xiV F V) ν) :
    nrm F (-1) (xiV F (dV V)) ≤
      288 * (nrm F (-1) (dV R) + (192 * cM (dV kT) ^ 2 + 48 * cM (dV kx) ^ 2) * nrm F (-1) R) := by
  have hxV := measurable_xiV F hV
  have hdV := measurable_dV hV
  have hsplit := nrm_xiV_eq F V hV
  have hnV : nrm F (-1) V ≠ ∞ := by
    have h1 : nrm F (-1) V ≤ nrm F (-1) (xiV F V) := by
      have h := nrm_F_le F V
      have h1F : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (F ^ 2) := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by nlinarith)
      calc nrm F (-1) V = 1 * nrm F (-1) V := (one_mul _).symm
        _ ≤ ENNReal.ofReal (F ^ 2) * nrm F (-1) V := by gcongr
        _ ≤ _ := h
    exact ne_top_of_le_ne_top hfin h1
  have hndV : nrm F (-1) (dV V) ≠ ∞ := by
    refine ne_top_of_le_ne_top hfin ?_
    rw [hsplit]; exact le_add_self
  have hndxV : nrm F (-1) (dV (xiV F V)) ≠ ∞ := by rw [← xiV_dV]; exact hfin1
  have i1 := integrable_conv_ae hF hkT hdV hMT hndV
  have i2 := integrable_conv_ae hF (measurable_dV hkT) hV hMT1 hnV
  have i3 := integrable_conv_ae hF hkx (measurable_dV hxV) hMx hndxV
  have i4 := integrable_conv_ae hF (measurable_dV hkx) hxV hMx1 hfin
  exact absorb_bound_D0 hF hβ hkT hkx hV hR hS hfin hfin1
    (by filter_upwards [i1, i2, i3, i4] with ν a b c d using ⟨a, b, c, d⟩) heq

/-! ## 5. Controls on the absorption step -/

/-- The absorption step needs the a priori finiteness: `A = ∞`, `c = 1` satisfies
`A ≤ c + A/2` but not `A ≤ 2c`. -/
theorem absorb_step_needs_finite :
    ¬ ∀ A c : ℝ≥0∞, A ≤ c + A / 2 → A ≤ 2 * c := by
  intro h
  have := h ∞ 1 (by rw [ENNReal.top_div_of_ne_top (by norm_num)]; simp)
  simp at this

/-- The absorption step needs the factor `< 1` in front of `A`: with factor `1`, `A = c = 1`. -/
theorem absorb_step_needs_small :
    ¬ ∀ A c : ℝ≥0∞, A ≠ ∞ → A ≤ c + A → A ≤ 2 * c := by
  intro h
  have := h 1 0 (by simp) (by simp)
  simp at this

/-! ## 6. The coisotropic bound with true coefficients (W6c-3b) -/

lemma sobWt_two_le {F : ℝ} (hF : 1 ≤ F) (ν : E3) : sobWt F (-2) ν ≤ sobWt F (-1) ν := by
  have h1 : 1 ≤ zetaSq F ν := le_trans (by nlinarith) (FrozenHodgeGrad3D.sq_le_zetaSq F ν)
  exact zpow_le_zpow_right₀ h1 (by norm_num)

lemma sobWt_two_eta_le {F : ℝ} (hF : 0 < F) (ν : E3) :
    sobWt F (-2) ν * ‖etaVec ν‖ ^ 2 ≤ sobWt F (-1) ν := by
  have hz := FrozenHodgeGrad3D.zetaSq_pos hF ν
  have he : ‖etaVec ν‖ ^ 2 ≤ zetaSq F ν := by
    rw [zetaSq_eq]; have := NormalGaugeSpaces3D.xiSq_nonneg F ν; linarith
  have e2 : sobWt F (-2) ν = (zetaSq F ν ^ 2)⁻¹ := by
    rw [sobWt, zpow_neg]; norm_cast
  have e1 : sobWt F (-1) ν = (zetaSq F ν)⁻¹ := by rw [sobWt, zpow_neg_one]
  rw [e2, e1]
  calc (zetaSq F ν ^ 2)⁻¹ * ‖etaVec ν‖ ^ 2 ≤ (zetaSq F ν ^ 2)⁻¹ * zetaSq F ν := by gcongr
    _ = (zetaSq F ν)⁻¹ := by field_simp

lemma pt_four (a b c d : ℂ) (p : ℝ) (hb : ‖b‖ ≤ p) :
    ‖a + b + c + d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + p ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have h : ‖a + b + c + d‖ ≤ ‖a‖ + p + ‖c‖ + ‖d‖ := by
    have := norm_add_le (a + b + c) d; have := norm_add_le (a + b) c
    have := norm_add_le a b; linarith
  have ha := norm_nonneg a; have hc := norm_nonneg c; have hd := norm_nonneg d
  have hp : 0 ≤ p := (norm_nonneg b).trans hb
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖a‖ - p), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖a‖ - ‖d‖),
    sq_nonneg (p - ‖c‖), sq_nonneg (p - ‖d‖), sq_nonneg (‖c‖ - ‖d‖)]

/-- **W6c-3b** (`eq:u-coiso-0` with true coefficients, one component of `u_TT`). If
`u = u^s + P + k₁ ⋆ W₁ + k₂ ⋆ W₂` a.e., where `|P| ≤ |η| q` is the symmetric product
`i sym(η ⊗ V_T)` (`q = |V_T|`) and the convolutions are the frozen-coefficient deviations
(`κ`, `κ′` terms, now `y`- and `x`-dependent), then for `1 ≤ F`
`‖u‖²₋₂ ≤ 4 (‖u^s‖²₋₂ + ∫ ⟨ζ⟩⁻² q² + 2M(k₁)²‖W₁‖²₋₁ + 2M(k₂)²‖W₂‖²₋₁)`. -/
theorem uTT_true_bound {F : ℝ} (hF : 1 ≤ F) {u us P k1 k2 W1 W2 : E3 → ℂ} {q : E3 → ℝ}
    (hus : Measurable us) (hk1 : Measurable k1) (hk2 : Measurable k2) (hW1 : Measurable W1)
    (hW2 : Measurable W2) (hq : Measurable q)
    (hP : ∀ᵐ ν, ‖P ν‖ ≤ ‖etaVec ν‖ * q ν)
    (hu : ∀ᵐ ν, u ν = us ν + P ν + conv k1 W1 ν + conv k2 W2 ν) :
    nrm F (-2) u ≤ 4 * (nrm F (-2) us + (∫⁻ ν, ENNReal.ofReal (sobWt F (-1) ν * q ν ^ 2)) +
      2 * cM k1 ^ 2 * nrm F (-1) W1 + 2 * cM k2 ^ 2 * nrm F (-1) W2) := by
  have hF0 : 0 < F := by linarith
  set W2' : E3 → ℝ≥0∞ := fun ν => ENNReal.ofReal (sobWt F (-2) ν)
  set W1' : E3 → ℝ≥0∞ := fun ν => ENNReal.ofReal (sobWt F (-1) ν)
  have mW2 : Measurable W2' := ENNReal.measurable_ofReal.comp
    (NegSobMultiplier3D.measurable_sobWt F (-2))
  have mW1 : Measurable W1' := ENNReal.measurable_ofReal.comp
    (NegSobMultiplier3D.measurable_sobWt F (-1))
  have hc1 := measurable_conv hk1 hW1
  have hc2 := measurable_conv hk2 hW2
  have hw2 : ∀ ν, 0 ≤ sobWt F (-2) ν := fun ν => (NormalGaugeSpaces3D.sobWt_pos hF0 _ ν).le
  have hw1 : ∀ ν, 0 ≤ sobWt F (-1) ν := fun ν => (NormalGaugeSpaces3D.sobWt_pos hF0 _ ν).le
  have hpt : ∀ᵐ ν, W2' ν * ‖u ν‖ₑ ^ 2 ≤ 4 * (W2' ν * ‖us ν‖ₑ ^ 2 +
      ENNReal.ofReal (sobWt F (-1) ν * q ν ^ 2) + W1' ν * ‖conv k1 W1 ν‖ₑ ^ 2 +
      W1' ν * ‖conv k2 W2 ν‖ₑ ^ 2) := by
    filter_upwards [hP, hu] with ν hPν huν
    have h4 := pt_four (us ν) (P ν) (conv k1 W1 ν) (conv k2 W2 ν) _ hPν
    rw [← huν] at h4
    have hp0 : 0 ≤ ‖etaVec ν‖ * q ν := (norm_nonneg _).trans hPν
    have hreal : sobWt F (-2) ν * ‖u ν‖ ^ 2 ≤ 4 * (sobWt F (-2) ν * ‖us ν‖ ^ 2 +
        sobWt F (-1) ν * q ν ^ 2 + sobWt F (-1) ν * ‖conv k1 W1 ν‖ ^ 2 +
        sobWt F (-1) ν * ‖conv k2 W2 ν‖ ^ 2) := by
      have e1 := sobWt_two_eta_le hF0 ν
      have e2 := sobWt_two_le hF ν
      have a1 : sobWt F (-2) ν * (‖etaVec ν‖ * q ν) ^ 2 ≤ sobWt F (-1) ν * q ν ^ 2 := by
        rw [mul_pow, ← mul_assoc]; exact mul_le_mul_of_nonneg_right e1 (sq_nonneg _)
      have a2 : sobWt F (-2) ν * ‖conv k1 W1 ν‖ ^ 2 ≤ sobWt F (-1) ν * ‖conv k1 W1 ν‖ ^ 2 :=
        mul_le_mul_of_nonneg_right e2 (sq_nonneg _)
      have a3 : sobWt F (-2) ν * ‖conv k2 W2 ν‖ ^ 2 ≤ sobWt F (-1) ν * ‖conv k2 W2 ν‖ ^ 2 :=
        mul_le_mul_of_nonneg_right e2 (sq_nonneg _)
      have := mul_le_mul_of_nonneg_left h4 (hw2 ν)
      nlinarith
    have n1 := mul_nonneg (hw2 ν) (sq_nonneg ‖us ν‖)
    have n2 := mul_nonneg (hw1 ν) (sq_nonneg (q ν))
    have n3 := mul_nonneg (hw1 ν) (sq_nonneg ‖conv k1 W1 ν‖)
    have n4 := mul_nonneg (hw1 ν) (sq_nonneg ‖conv k2 W2 ν‖)
    simp only [W2', W1']
    rw [enorm_sq_eq, enorm_sq_eq, enorm_sq_eq, enorm_sq_eq, ← ENNReal.ofReal_mul (hw2 ν),
      ← ENNReal.ofReal_mul (hw2 ν), ← ENNReal.ofReal_mul (hw1 ν), ← ENNReal.ofReal_mul (hw1 ν),
      ← ENNReal.ofReal_add n1 n2, ← ENNReal.ofReal_add (add_nonneg n1 n2) n3,
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg n1 n2) n3) n4,
      ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal hreal
  have m1 : Measurable fun ν => W2' ν * ‖us ν‖ₑ ^ 2 := mW2.mul (hus.eNorm.pow_const 2)
  have m2 : Measurable fun ν => ENNReal.ofReal (sobWt F (-1) ν * q ν ^ 2) :=
    ENNReal.measurable_ofReal.comp ((NegSobMultiplier3D.measurable_sobWt F (-1)).mul
      (hq.pow_const 2))
  have m3 : Measurable fun ν => W1' ν * ‖conv k1 W1 ν‖ₑ ^ 2 := mW1.mul (hc1.eNorm.pow_const 2)
  calc nrm F (-2) u ≤ ∫⁻ ν, 4 * (W2' ν * ‖us ν‖ₑ ^ 2 +
        ENNReal.ofReal (sobWt F (-1) ν * q ν ^ 2) + W1' ν * ‖conv k1 W1 ν‖ₑ ^ 2 +
        W1' ν * ‖conv k2 W2 ν‖ₑ ^ 2) := lintegral_mono_ae hpt
    _ = 4 * (nrm F (-2) us + (∫⁻ ν, ENNReal.ofReal (sobWt F (-1) ν * q ν ^ 2)) +
          nrm F (-1) (conv k1 W1) + nrm F (-1) (conv k2 W2)) := by
        rw [lintegral_const_mul' _ _ (by norm_num)]
        congr 1
        rw [lintegral_add_left (f := fun ν => W2' ν * ‖us ν‖ₑ ^ 2 +
            ENNReal.ofReal (sobWt F (-1) ν * q ν ^ 2) + W1' ν * ‖conv k1 W1 ν‖ₑ ^ 2)
            ((m1.add m2).add m3),
          lintegral_add_left (f := fun ν => W2' ν * ‖us ν‖ₑ ^ 2 +
            ENNReal.ofReal (sobWt F (-1) ν * q ν ^ 2)) (m1.add m2),
          lintegral_add_left m1]
        rfl
    _ ≤ _ := by
        gcongr
        · exact conv_nrm_le hF hk1 hW1
        · exact conv_nrm_le hF hk2 hW2

/-- **W6c-3a + 3b combined** (scalar column `V`, `q = |V|`, `W₁ = V`): the true-coefficient
coisotropic bound in terms of the absorbed right side,
`‖u‖²₋₂ ≤ 4 (‖u^s‖²₋₂ + 96 (1 + 2M(k₁)²) ‖R‖²₋₁ + 2M(k₂)² ‖W₂‖²₋₁)`. -/
theorem uTT_true_bound_of_absorb {F : ℝ} (hF : 1 ≤ F) {β : ℂ} (hβ : ‖β‖ ≤ F / 4)
    {kT kx V R u us P k1 k2 W2 : E3 → ℂ}
    (hkT : Measurable kT) (hkx : Measurable kx) (hV : Measurable V) (hR : Measurable R)
    (hS : SmallCoeffs F kT kx) (hfin : nrm F (-1) (xiV F V) ≠ ∞)
    (heq : ∀ᵐ ν, ((1 / 2 : ℂ) * symXiF F ν + β) * V ν =
      R ν - conv kT V ν - (1 / 2 : ℂ) * conv kx (xiV F V) ν)
    (hus : Measurable us) (hk1 : Measurable k1) (hk2 : Measurable k2) (hW2 : Measurable W2)
    (hP : ∀ᵐ ν, ‖P ν‖ ≤ ‖etaVec ν‖ * ‖V ν‖)
    (hu : ∀ᵐ ν, u ν = us ν + P ν + conv k1 V ν + conv k2 W2 ν) :
    nrm F (-2) u ≤ 4 * (nrm F (-2) us + 96 * (1 + 2 * cM k1 ^ 2) * nrm F (-1) R +
      2 * cM k2 ^ 2 * nrm F (-1) W2) := by
  have h := uTT_true_bound hF hus hk1 hk2 hV hW2 hV.norm hP hu
  have hA := absorb_bound hF hβ hkT hkx hV hR hS hfin heq
  have hVle : nrm F (-1) V ≤ 96 * nrm F (-1) R := by
    have hB := nrm_F_le F V
    have h1F : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (F ^ 2) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by nlinarith)
    calc nrm F (-1) V = 1 * nrm F (-1) V := (one_mul _).symm
      _ ≤ ENNReal.ofReal (F ^ 2) * nrm F (-1) V := by gcongr
      _ ≤ _ := hB.trans hA
  have hq : ∫⁻ ν, ENNReal.ofReal (sobWt F (-1) ν * ‖V ν‖ ^ 2) = nrm F (-1) V := by
    unfold nrm
    refine lintegral_congr fun ν => ?_
    have hw : 0 ≤ sobWt F (-1) ν := (NormalGaugeSpaces3D.sobWt_pos (by linarith) _ ν).le
    rw [enorm_sq_eq, ENNReal.ofReal_mul hw]
  rw [hq] at h
  have hb : nrm F (-1) V + 2 * cM k1 ^ 2 * nrm F (-1) V ≤
      96 * (1 + 2 * cM k1 ^ 2) * nrm F (-1) R := by
    calc nrm F (-1) V + 2 * cM k1 ^ 2 * nrm F (-1) V = (1 + 2 * cM k1 ^ 2) * nrm F (-1) V := by
          ring
      _ ≤ (1 + 2 * cM k1 ^ 2) * (96 * nrm F (-1) R) := by gcongr
      _ = _ := by ring
  calc nrm F (-2) u ≤ _ := h
    _ = 4 * (nrm F (-2) us + (nrm F (-1) V + 2 * cM k1 ^ 2 * nrm F (-1) V) +
          2 * cM k2 ^ 2 * nrm F (-1) W2) := by ring
    _ ≤ _ := by gcongr

/-! ## 7. Two more controls for W6c-1/W6c-2 (review of #1761) -/

/-- **Control "`‖β‖ ≤ F/2`".** W6c-1's pointwise bound fails if `β` may reach `F/2`: at `F = 1`,
`ν = 0`, `β = −i/2` the symbol `½ξ_F + β` vanishes, so `Û = 0`, `V̂_N = 0` allow `V̂_T = e₀`. -/
theorem vT_fails_beta_half : ¬ ∃ C : ℝ, ∀ (ν : E3) (U VT : C2) (VN : ℂ),
    ((1 / 2 : ℂ) * symXiF 1 ν + (-(1 / 2 : ℂ) * Complex.I)) • VT =
      -U - ((1 / 2 : ℂ) * VN) • etaVec ν →
    xiSq 1 ν * ‖VT‖ ^ 2 ≤ C * (‖U‖ ^ 2 + ‖VN‖ ^ 2) := by
  rintro ⟨C, hC⟩
  have h0 : (1 / 2 : ℂ) * symXiF 1 0 + (-(1 / 2 : ℂ) * Complex.I) = 0 := by
    simp [symXiF]
  have h := hC 0 0 (!₂[1, 0]) 0 (by rw [h0]; simp)
  have hv : ‖(!₂[1, 0] : C2)‖ ^ 2 = 1 := by rw [norm_sq_C2]; simp
  rw [hv] at h
  simp [xiSq] at h
  linarith

/-- `sym(η ⊗ v)` without the `√2` on the off-diagonal slot (the planted defect). -/
def symTTnoSqrt (η v : C2) : V3 := !₂[η 0 * v 0, η 0 * v 1 + η 1 * v 0, η 1 * v 1]

/-- **Control "no `√2`".** Without the `√2` the bound `‖sym(η ⊗ v)‖ ≤ ‖η‖‖v‖` (used by W6c-2)
fails: `η = v = (1, 1)` gives `6 > 4` for the squares. -/
theorem symTT_needs_sqrt2 : ¬ ∀ η v : C2, ‖symTTnoSqrt η v‖ ≤ ‖η‖ * ‖v‖ := by
  intro h
  have hη : ‖(!₂[1, 1] : C2)‖ ^ 2 = 2 := by rw [norm_sq_C2]; simp; norm_num
  have hw : ‖symTTnoSqrt !₂[1, 1] !₂[1, 1]‖ ^ 2 = 6 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [symTTnoSqrt, Fin.sum_univ_three]
    norm_num
  have h1 := h !₂[1, 1] !₂[1, 1]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [hw, mul_pow, hη] at h2
  norm_num at h2

end MathlibExt.Analysis.Scattering.NormalTangentialFreeze3D
