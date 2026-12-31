/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NormalTangentialFreeze3D

/-!
# The tangential gauge column with a matrix frozen coefficient (W6c-3a, join J-β)

`NormalTangentialFreeze3D.absorb_bound` treats one tangential component at a time, with a scalar
frozen coefficient `β`. In the normal gauge the order-zero coefficient of the gauge transport
system is `Γs^k_{0j} = 𝒮_{jk} + ½ x δ_{jk}` (`NormalGaugeIdentities3D.mF`), and the shape-operator
matrix `𝒮` couples the two tangential components whenever the levels of `x̃` are not umbilic.
Here the frozen coefficient is a linear map `β : ℂ² → ℂ²` with operator norm `‖β‖ ≤ F/4`, acting
on the pair `(V₁, V₂)`:
`(½ ξ_F) V_j + (β V)_j + k_T ⋆ V_j + ½ k_x ⋆ (ξ_F V_j) = R_j`, `j = 1, 2`.
The proof is `absorb_bound`'s: `|(½ ξ_F) v + β v| ≥ (|ξ_F|/2 - ‖β‖)|v| ≥ |ξ_F| |v| / 4` for
`v ∈ ℂ²`, since `|ξ_F| ≥ F`.

## Main results

* `pt_core_pair`: the pointwise bound `|ξ_F|² |v|² ≤ 48 (|r|² + |a|² + |b|²/4)` in `ℂ²`.
* `absorb_bound_pair`: `‖ξ_F V₁‖²₋₁ + ‖ξ_F V₂‖²₋₁ ≤ 96 (‖R₁‖²₋₁ + ‖R₂‖²₋₁)` under the same
  `SmallCoeffs` as the scalar case (no new smallness: the coupling sits in `β`, not in `R`).
* `absorb_bound_of_pair`: the scalar `absorb_bound` is the case `β = b • id`, `V₂ = R₂ = 0`.

Scope: the deviations `k_T`, `k_x` are scalar kernels acting componentwise, as in
`absorb_bound`. A *varying* off-diagonal part of the coefficient would need a matrix `k_T`
(not covered here). No mathematical novelty is claimed.
-/
@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.NormalTangentialFreezePair3D

open Real MeasureTheory
open scoped ENNReal
open MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D (E3)
open MathlibExt.Analysis.Scattering.NormalGaugeSpaces3D (xiSq symXiF norm_sq_symXiF sobWt)
open MathlibExt.Analysis.Scattering.NegSobMultiplier3D (conv)
open MathlibExt.Analysis.Scattering.NormalTangentialCoiso3D (C2 norm_sq_C2)
open MathlibExt.Analysis.Scattering.NormalTangentialFreeze3D

lemma norm_symXiF_ge {F : ℝ} (hF : 0 ≤ F) (ν : E3) : F ≤ ‖symXiF F ν‖ := by
  have h := norm_sq_symXiF F ν
  have : F ^ 2 ≤ ‖symXiF F ν‖ ^ 2 := by rw [h, xiSq]; nlinarith [sq_nonneg (2 * π * ν 0)]
  exact (pow_le_pow_iff_left₀ hF (norm_nonneg _) two_ne_zero).1 this

/-- **The matrix symbol step.** For `‖β‖ ≤ F/4`, `|ξ_F| |v| / 4 ≤ |(½ ξ_F) v + β v|`. -/
lemma norm_half_xi_add_ge_pair {F : ℝ} (hF : 0 ≤ F) {β : C2 →L[ℂ] C2} (hβ : ‖β‖ ≤ F / 4)
    (ν : E3) (v : C2) :
    ‖symXiF F ν‖ / 4 * ‖v‖ ≤ ‖((1 / 2 : ℂ) * symXiF F ν) • v + β v‖ := by
  have hxi := norm_symXiF_ge hF ν
  have h1 : ‖((1 / 2 : ℂ) * symXiF F ν) • v‖ = ‖symXiF F ν‖ / 2 * ‖v‖ := by
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [norm_smul, norm_mul, this]; ring
  have h2 : ‖β v‖ ≤ ‖symXiF F ν‖ / 4 * ‖v‖ :=
    (β.le_opNorm v).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v))
  have h3 := norm_sub_le (((1 / 2 : ℂ) * symXiF F ν) • v + β v) (β v)
  rw [add_sub_cancel_right, h1] at h3
  linarith

/-- `|ξ_F|² |v|² ≤ 48 (|r|² + |a|² + |b|²/4)` when `(½ ξ_F) v + β v = r − a − ½ b` in `ℂ²`. -/
lemma pt_core_pair {F : ℝ} (hF : 0 ≤ F) {β : C2 →L[ℂ] C2} (hβ : ‖β‖ ≤ F / 4) {ν : E3}
    {v r a b : C2} (h : ((1 / 2 : ℂ) * symXiF F ν) • v + β v = r - a - (1 / 2 : ℂ) • b) :
    ‖symXiF F ν‖ ^ 2 * ‖v‖ ^ 2 ≤ 48 * (‖r‖ ^ 2 + ‖a‖ ^ 2 + ‖b‖ ^ 2 / 4) := by
  have h1 : ‖symXiF F ν‖ / 4 * ‖v‖ ≤ ‖r‖ + ‖a‖ + ‖b‖ / 2 := by
    calc ‖symXiF F ν‖ / 4 * ‖v‖ ≤ ‖((1 / 2 : ℂ) * symXiF F ν) • v + β v‖ :=
          norm_half_xi_add_ge_pair hF hβ ν v
      _ = ‖r - a - (1 / 2 : ℂ) • b‖ := by rw [h]
      _ ≤ ‖r‖ + ‖a‖ + ‖(1 / 2 : ℂ) • b‖ := by
          refine (norm_sub_le _ _).trans ?_
          gcongr; exact norm_sub_le _ _
      _ = ‖r‖ + ‖a‖ + ‖b‖ / 2 := by rw [norm_smul]; norm_num; ring
  have hx := norm_nonneg (symXiF F ν); have hv := norm_nonneg v
  have hr := norm_nonneg r; have ha := norm_nonneg a; have hb := norm_nonneg b
  have h3 : ‖symXiF F ν‖ * ‖v‖ ≤ 4 * (‖r‖ + ‖a‖ + ‖b‖ / 2) := by linarith
  have h4 : (‖symXiF F ν‖ * ‖v‖) ^ 2 ≤ (4 * (‖r‖ + ‖a‖ + ‖b‖ / 2)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h3 2
  nlinarith [sq_nonneg (‖r‖ - ‖a‖), sq_nonneg (‖r‖ - ‖b‖ / 2), sq_nonneg (‖a‖ - ‖b‖ / 2)]

/-- The pair `(V₁ ν, V₂ ν)` as a vector of `ℂ²`. -/
def vec (V : Fin 2 → E3 → ℂ) (ν : E3) : C2 := WithLp.toLp 2 fun j => V j ν

lemma enorm_sq_sum (w : C2) : ∑ j, ‖w j‖ₑ ^ 2 = ENNReal.ofReal (‖w‖ ^ 2) := by
  rw [norm_sq_C2, Fin.sum_univ_two, enorm_sq_eq, enorm_sq_eq,
    ENNReal.ofReal_add (by positivity) (by positivity)]

/-- `pt_core_pair` in `ℝ≥0∞`, summed over the two components. -/
lemma pt_core_pair_enorm {F : ℝ} (hF : 0 ≤ F) {β : C2 →L[ℂ] C2} (hβ : ‖β‖ ≤ F / 4) {ν : E3}
    {v r a b : C2} (h : ((1 / 2 : ℂ) * symXiF F ν) • v + β v = r - a - (1 / 2 : ℂ) • b) :
    ∑ j, ‖symXiF F ν * v j‖ₑ ^ 2 ≤
      48 * (∑ j, ‖r j‖ₑ ^ 2 + ∑ j, ‖a j‖ₑ ^ 2 + (∑ j, ‖b j‖ₑ ^ 2) / 4) := by
  have hxi : ∑ j, ‖symXiF F ν * v j‖ₑ ^ 2 = ENNReal.ofReal (‖symXiF F ν‖ ^ 2 * ‖v‖ ^ 2) := by
    simp only [eNorm_mul, mul_pow, ← Finset.mul_sum]
    rw [enorm_sq_sum, enorm_sq_eq, ← ENNReal.ofReal_mul (by positivity)]
  rw [hxi, enorm_sq_sum, enorm_sq_sum, enorm_sq_sum]
  calc ENNReal.ofReal (‖symXiF F ν‖ ^ 2 * ‖v‖ ^ 2)
      ≤ ENNReal.ofReal (48 * (‖r‖ ^ 2 + ‖a‖ ^ 2 + ‖b‖ ^ 2 / 4)) :=
        ENNReal.ofReal_le_ofReal (pt_core_pair hF hβ h)
    _ = _ := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num

/-- **W6c-3a with a matrix frozen coefficient (J-β).** For `1 ≤ F`, `β : ℂ² → ℂ²` with
`‖β‖ ≤ F/4`, measurable `k_T`, `k_x`, `V_j`, `R_j`, the coupled box equations
`(½ξ_F) V_j + (β V)_j = R_j − k_T ⋆ V_j − ½ k_x ⋆ (ξ_F V_j)` a.e. (`j = 1, 2`), the named smallness
condition and the a priori finiteness: `Σ_j ‖ξ_F V_j‖²₋₁ ≤ 96 Σ_j ‖R_j‖²₋₁`. -/
theorem absorb_bound_pair {F : ℝ} (hF : 1 ≤ F) {β : C2 →L[ℂ] C2} (hβ : ‖β‖ ≤ F / 4)
    {kT kx : E3 → ℂ} {V R : Fin 2 → E3 → ℂ} (hkT : Measurable kT) (hkx : Measurable kx)
    (hV : ∀ j, Measurable (V j)) (hR : ∀ j, Measurable (R j)) (hS : SmallCoeffs F kT kx)
    (hfin : ∀ j, nrm F (-1) (xiV F (V j)) ≠ ∞)
    (heq : ∀ᵐ ν, ∀ j, ((1 / 2 : ℂ) * symXiF F ν) * V j ν + β (vec V ν) j =
      R j ν - conv kT (V j) ν - (1 / 2 : ℂ) * conv kx (xiV F (V j)) ν) :
    ∑ j, nrm F (-1) (xiV F (V j)) ≤ 96 * ∑ j, nrm F (-1) (R j) := by
  set W : E3 → ℝ≥0∞ := fun ν => ENNReal.ofReal (sobWt F (-1) ν)
  set A := ∑ j, nrm F (-1) (xiV F (V j))
  have hF0 : 0 ≤ F := by linarith
  have hW : Measurable W := ENNReal.measurable_ofReal.comp
    (NegSobMultiplier3D.measurable_sobWt F (-1))
  have hc1 : ∀ j, Measurable (conv kT (V j)) := fun j => measurable_conv hkT (hV j)
  have hc2 : ∀ j, Measurable (conv kx (xiV F (V j))) := fun j =>
    measurable_conv hkx (measurable_xiV F (hV j))
  -- the pointwise bound, from the vector equation
  have hpt : ∀ᵐ ν, ∑ j, W ν * ‖xiV F (V j) ν‖ₑ ^ 2 ≤ 48 * (∑ j, W ν * ‖R j ν‖ₑ ^ 2 +
      ∑ j, W ν * ‖conv kT (V j) ν‖ₑ ^ 2 +
        (∑ j, W ν * ‖conv kx (xiV F (V j)) ν‖ₑ ^ 2) / 4) := heq.mono fun ν h => by
    have hv : ((1 / 2 : ℂ) * symXiF F ν) • vec V ν + β (vec V ν) =
        vec R ν - vec (fun j => conv kT (V j)) ν -
          (1 / 2 : ℂ) • vec (fun j => conv kx (xiV F (V j))) ν := by
      ext j; simp only [vec, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      exact h j
    have := pt_core_pair_enorm hF0 hβ hv
    simp only [vec] at this
    simp only [← Finset.mul_sum, xiV]
    calc W ν * ∑ j, ‖symXiF F ν * V j ν‖ₑ ^ 2 ≤ W ν * (48 * (∑ j, ‖R j ν‖ₑ ^ 2 +
          ∑ j, ‖conv kT (V j) ν‖ₑ ^ 2 + (∑ j, ‖conv kx (xiV F (V j)) ν‖ₑ ^ 2) / 4)) := by
          gcongr
      _ = _ := by simp only [div_eq_mul_inv]; ring
  have mR : ∀ j, Measurable fun ν => W ν * ‖R j ν‖ₑ ^ 2 := fun j =>
    hW.mul ((hR j).eNorm.pow_const 2)
  have mT : ∀ j, Measurable fun ν => W ν * ‖conv kT (V j) ν‖ₑ ^ 2 := fun j =>
    hW.mul ((hc1 j).eNorm.pow_const 2)
  have mX : ∀ j, Measurable fun ν => W ν * ‖conv kx (xiV F (V j)) ν‖ₑ ^ 2 := fun j =>
    hW.mul ((hc2 j).eNorm.pow_const 2)
  have hsplit : ∫⁻ ν, 48 * (∑ j, W ν * ‖R j ν‖ₑ ^ 2 + ∑ j, W ν * ‖conv kT (V j) ν‖ₑ ^ 2 +
      (∑ j, W ν * ‖conv kx (xiV F (V j)) ν‖ₑ ^ 2) / 4) =
      48 * (∑ j, nrm F (-1) (R j) + ∑ j, nrm F (-1) (conv kT (V j)) +
        (∑ j, nrm F (-1) (conv kx (xiV F (V j)))) / 4) := by
    rw [lintegral_const_mul' _ _ (by norm_num)]
    congr 1
    simp only [div_eq_mul_inv]
    rw [lintegral_add_left (f := fun ν => (∑ j, W ν * ‖R j ν‖ₑ ^ 2) +
        ∑ j, W ν * ‖conv kT (V j) ν‖ₑ ^ 2)
        ((Finset.measurable_sum _ fun j _ => mR j).add (Finset.measurable_sum _ fun j _ => mT j)),
      lintegral_add_left (Finset.measurable_sum _ fun j _ => mR j),
      lintegral_mul_const' _ _ (by norm_num),
      lintegral_finsetSum (f := fun j ν => W ν * ‖R j ν‖ₑ ^ 2) _ fun j _ => mR j,
      lintegral_finsetSum (f := fun j ν => W ν * ‖conv kT (V j) ν‖ₑ ^ 2) _ fun j _ => mT j,
      lintegral_finsetSum (f := fun j ν => W ν * ‖conv kx (xiV F (V j)) ν‖ₑ ^ 2) _
        fun j _ => mX j]
    rfl
  have hA : A ≤ 48 * (∑ j, nrm F (-1) (R j) + ∑ j, nrm F (-1) (conv kT (V j)) +
      (∑ j, nrm F (-1) (conv kx (xiV F (V j)))) / 4) := by
    have hlhs : A = ∫⁻ ν, ∑ j, W ν * ‖xiV F (V j) ν‖ₑ ^ 2 := by
      rw [lintegral_finsetSum (f := fun j ν => W ν * ‖xiV F (V j) ν‖ₑ ^ 2) _ fun j _ => hW.mul
        ((measurable_xiV F (hV j)).eNorm.pow_const 2)]
      rfl
    rw [hlhs]; exact (lintegral_mono_ae hpt).trans_eq hsplit
  -- the two convolution terms
  have hB : ENNReal.ofReal (F ^ 2) * ∑ j, nrm F (-1) (V j) ≤ A := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => nrm_F_le F (V j)
  have h1 : 48 * ∑ j, nrm F (-1) (conv kT (V j)) ≤ A / 4 := by
    calc 48 * ∑ j, nrm F (-1) (conv kT (V j))
        ≤ 48 * ∑ j, 2 * cM kT ^ 2 * nrm F (-1) (V j) := by
          gcongr with j; exact conv_nrm_le hF hkT (hV j)
      _ = (384 * cM kT ^ 2) * (∑ j, nrm F (-1) (V j)) / 4 := by
          rw [← Finset.mul_sum, ENNReal.eq_div_iff (by norm_num) (by norm_num)]; ring
      _ ≤ ENNReal.ofReal (F ^ 2) * (∑ j, nrm F (-1) (V j)) / 4 := by gcongr; exact hS.1
      _ ≤ A / 4 := by gcongr
  have h2 : 48 * ((∑ j, nrm F (-1) (conv kx (xiV F (V j)))) / 4) ≤ A / 4 := by
    calc 48 * ((∑ j, nrm F (-1) (conv kx (xiV F (V j)))) / 4)
        ≤ 48 * ((∑ j, 2 * cM kx ^ 2 * nrm F (-1) (xiV F (V j))) / 4) := by
          gcongr with j; exact conv_nrm_le hF hkx (measurable_xiV F (hV j))
      _ = (96 * cM kx ^ 2) * A / 4 := by
          rw [← Finset.mul_sum]; simp only [div_eq_mul_inv]; ring
      _ ≤ 1 * A / 4 := by gcongr; exact hS.2
      _ = A / 4 := by rw [one_mul]
  have hA' : A ≤ 48 * ∑ j, nrm F (-1) (R j) + A / 2 := by
    calc A ≤ 48 * ∑ j, nrm F (-1) (R j) + 48 * ∑ j, nrm F (-1) (conv kT (V j)) +
          48 * ((∑ j, nrm F (-1) (conv kx (xiV F (V j)))) / 4) := by
          refine hA.trans (le_of_eq ?_); ring
      _ ≤ 48 * ∑ j, nrm F (-1) (R j) + A / 4 + A / 4 := by gcongr
      _ = 48 * ∑ j, nrm F (-1) (R j) + A / 2 := by
          rw [add_assoc, ENNReal.div_add_div_same, ← two_mul,
            show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
            ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]
  have hAfin : A ≠ ∞ := by
    simp only [A]; exact (ENNReal.sum_ne_top).2 fun j _ => hfin j
  calc A ≤ 2 * (48 * ∑ j, nrm F (-1) (R j)) := le_two_mul_of_le_add_half hAfin hA'
    _ = 96 * ∑ j, nrm F (-1) (R j) := by rw [← mul_assoc]; norm_num

/-- **The scalar case as a corollary.** `absorb_bound` (one component, scalar `β`) follows from
`absorb_bound_pair` with `β = b • id`, `V₂ = R₂ = 0`. -/
theorem absorb_bound_of_pair {F : ℝ} (hF : 1 ≤ F) {b : ℂ} (hb : ‖b‖ ≤ F / 4)
    {kT kx V R : E3 → ℂ} (hkT : Measurable kT) (hkx : Measurable kx) (hV : Measurable V)
    (hR : Measurable R) (hS : SmallCoeffs F kT kx) (hfin : nrm F (-1) (xiV F V) ≠ ∞)
    (heq : ∀ᵐ ν, ((1 / 2 : ℂ) * symXiF F ν + b) * V ν =
      R ν - conv kT V ν - (1 / 2 : ℂ) * conv kx (xiV F V) ν) :
    nrm F (-1) (xiV F V) ≤ 96 * nrm F (-1) R := by
  have hβ : ‖b • ContinuousLinearMap.id ℂ C2‖ ≤ F / 4 :=
    ContinuousLinearMap.opNorm_le_bound _ (by linarith [norm_nonneg b]) fun v => by
      rw [smul_apply, ContinuousLinearMap.id_apply, norm_smul]
      exact mul_le_mul_of_nonneg_right hb (norm_nonneg v)
  have hconv0 : ∀ k : E3 → ℂ, conv k (fun _ => 0) = fun _ => 0 := fun k => by
    funext ν; simp [conv]
  have hxi0 : xiV F (fun _ => (0 : ℂ)) = fun _ => 0 := by funext ν; simp [xiV]
  have hnrm0 : nrm F (-1) (fun _ => (0 : ℂ)) = 0 := by simp [nrm]
  have := absorb_bound_pair hF hβ (V := ![V, fun _ => 0]) (R := ![R, fun _ => 0]) hkT hkx
    (fun j => by fin_cases j <;> simp [hV, measurable_const])
    (fun j => by fin_cases j <;> simp [hR, measurable_const]) hS
    (fun j => by fin_cases j <;> simp [hfin, hxi0, hnrm0])
    (heq.mono fun ν h j => by
      fin_cases j
      · simp [vec]; linear_combination h
      · simp [vec, hconv0, hxi0])
  simpa [Fin.sum_univ_two, hxi0, hnrm0] using this

end MathlibExt.Analysis.Scattering.NormalTangentialFreezePair3D
