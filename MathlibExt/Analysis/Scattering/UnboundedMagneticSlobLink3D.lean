/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticPhaseSup3D

/-!
# MS3 bounds in terms of MS0's `slobNorm` (MS3c-4)

The slice bound (MS3b) and the phase sup bound (MS3c-1) were stated with the generic pair
`∫⁻ ‖f‖ₑ³` and `slobD σ f`. Here both are restated with the frozen MS0 norm
`slobNorm σ f = ‖f‖_{L³} + (slobD σ f)^{1/3}`:

* `slobD_le_slobNorm`, `lintegral_rpow_le_slobNorm`: each piece is `≤ slobNorm σ f ^ 3`;
* `lintegral_plane_le_slobNorm`: `∫ |f(x - P w)|³ dw ≤ C · slobNorm σ f ^ 3`, `σ > 1/3`;
* `enorm_cauchy_plane_le_slobNorm`: `‖∫ w⁻¹ g(x - P w)‖ₑ ≤ C · slobNorm σ g`, `σ > 1/3`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

open MeasureTheory Set Metric
open scoped ENNReal
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D

theorem slobNorm_eq (σ : ℝ) (f : R3 → ℂ) :
    slobNorm σ f = eLpNorm f 3 volume + slobD σ f ^ (1 / 3 : ℝ) := rfl

theorem slobD_le_slobNorm (σ : ℝ) (f : R3 → ℂ) : slobD σ f ≤ slobNorm σ f ^ (3 : ℝ) := by
  calc slobD σ f = (slobD σ f ^ (1 / 3 : ℝ)) ^ (3 : ℝ) := by
        rw [← ENNReal.rpow_mul]; norm_num
    _ ≤ _ := ENNReal.rpow_le_rpow (by rw [slobNorm_eq]; exact le_add_self) (by norm_num)

theorem lintegral_rpow_le_slobNorm (σ : ℝ) {f : R3 → ℂ} (hf : AEStronglyMeasurable f volume) :
    ∫⁻ a, ‖f a‖ₑ ^ (3 : ℝ) ≤ slobNorm σ f ^ (3 : ℝ) := by
  have h : eLpNorm f 3 volume = (∫⁻ a, ‖f a‖ₑ ^ (3 : ℝ)) ^ (1 / (3 : ℝ)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf]; norm_num
  calc ∫⁻ a, ‖f a‖ₑ ^ (3 : ℝ) = ((∫⁻ a, ‖f a‖ₑ ^ (3 : ℝ)) ^ (1 / (3 : ℝ))) ^ (3 : ℝ) := by
        rw [← ENNReal.rpow_mul]; norm_num
    _ ≤ _ := ENNReal.rpow_le_rpow (by rw [slobNorm_eq, ← h]; exact le_self_add) (by norm_num)

theorem add_le_two_slobNorm (σ : ℝ) {f : R3 → ℂ} (hf : AEStronglyMeasurable f volume) :
    (∫⁻ a, ‖f a‖ₑ ^ (3 : ℝ)) + slobD σ f ≤ 2 * slobNorm σ f ^ (3 : ℝ) := by
  rw [two_mul]; exact add_le_add (lintegral_rpow_le_slobNorm σ hf) (slobD_le_slobNorm σ f)

/-- **Slice bound with MS0's norm.** -/
theorem lintegral_plane_le_slobNorm {σ : ℝ} (hσ : 1 / 3 < σ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : R3 → ℂ, Continuous f → ∀ (P : ℂ →ₗᵢ[ℝ] R3) (x : R3),
      ∫⁻ w : ℂ, ‖f (x - P w)‖ₑ ^ (3 : ℝ) ≤ C * slobNorm σ f ^ (3 : ℝ) := by
  obtain ⟨C, hC, hb⟩ := lintegral_plane_rpow_three_le hσ
  refine ⟨C * 2, ENNReal.mul_ne_top hC (by norm_num), fun f hf P x => ?_⟩
  refine (hb f hf P x).trans ?_
  rw [mul_assoc]
  exact mul_le_mul' le_rfl (add_le_two_slobNorm σ hf.aestronglyMeasurable)

/-- **Phase sup bound with MS0's norm** (Lemma U1(ii) core). -/
theorem enorm_cauchy_plane_le_slobNorm {σ : ℝ} (hσ : 1 / 3 < σ) (ρ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : R3 → ℂ, Continuous g → (∀ z, ρ < ‖z‖ → g z = 0) →
      ∀ (P : ℂ →ₗᵢ[ℝ] R3) (x : R3),
        ‖∫ w : ℂ, w⁻¹ * g (x - P w)‖ₑ ≤ C * slobNorm σ g := by
  obtain ⟨C, hC, hb⟩ := enorm_cauchy_plane_le hσ ρ
  refine ⟨C * 2 ^ (1 / (3 : ℝ)), ENNReal.mul_ne_top hC
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by norm_num)), fun g hg hgρ P x => ?_⟩
  refine (hb g hg hgρ P x).trans ?_
  rw [mul_assoc]
  refine mul_le_mul' le_rfl ?_
  calc ((∫⁻ a, ‖g a‖ₑ ^ (3 : ℝ)) + slobD σ g) ^ (1 / (3 : ℝ))
      ≤ (2 * slobNorm σ g ^ (3 : ℝ)) ^ (1 / (3 : ℝ)) :=
        ENNReal.rpow_le_rpow (add_le_two_slobNorm σ hg.aestronglyMeasurable) (by norm_num)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]; norm_num

end MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
