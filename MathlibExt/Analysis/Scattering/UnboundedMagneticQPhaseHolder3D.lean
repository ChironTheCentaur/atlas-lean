/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticQPlane3D

/-!
# Unbounded magnetic stability, q step Q3b (Hölder half): the pairing against a modulated wave

PAPER_STEP Step 6: when the amplitude product is `e·w` (`e = e^{−2πi⟨x,k⟩}`, `w = χ(e^{−iΦ} − 1)`
for the phase term, or any other modulation), with `∂ⱼ(f₁f₂) = e (∂ⱼw − 2πi kⱼ w)`, the `q` pairing
on `B` obeys the `L³ × L^{3/2}` Hölder bound

`|∫_B qPart| ≤ ‖g₀‖₃ ‖w‖_{3/2} + ∑ⱼ ‖gⱼ‖₃ (‖∂ⱼw‖_{3/2} + 2π|kⱼ| ‖w‖_{3/2})` (norms on `B`)

(`enorm_integral_qPart_le`), i.e. `≤ C M (1 + |k|) ‖w‖_{W^{1,3/2}(B)}` on the class. The bound of
`‖w‖_{W^{1,3/2}}` by `‖Φ‖_{W^{1,3/2}}` and its frame average are the other half of Q3b.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseHolder3D

open MeasureTheory Metric
open scoped ENNReal
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQIdentity3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticThmAWiring3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPlane3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

instance holder_three_threeHalves : ENNReal.HolderTriple 3 (3 / 2) 1 := by
  refine ⟨?_⟩
  rw [ENNReal.inv_div (Or.inl (by simp)) (Or.inl (by simp)), inv_one, div_eq_mul_inv]
  calc (3 : ℝ≥0∞)⁻¹ + 2 * 3⁻¹ = (1 + 2) * 3⁻¹ := by ring
    _ = 3 * 3⁻¹ := by norm_num
    _ = 1 := ENNReal.mul_inv_cancel (by simp) (by simp)

/-- Hölder `L³ × L^{3/2} → L¹`. -/
theorem lintegral_enorm_mul_le {μ : Measure R3} {f g : R3 → ℂ} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) :
    ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ ≤ eLpNorm f 3 μ * eLpNorm g (3 / 2) μ := by
  calc ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ = eLpNorm (f • g) 1 μ := by
        rw [eLpNorm_one_eq_lintegral_eNorm (hf.smul hg)]
        refine lintegral_congr fun x => ?_
        change _ = ‖f x * g x‖ₑ
        rw [eNorm_mul]
    _ ≤ _ := eLpNorm_smul_le_mul_eLpNorm hf hg

theorem norm_two_pi_I_mul (a : ℝ) :
    ‖2 * (Real.pi : ℂ) * Complex.I * (a : ℂ)‖ = 2 * Real.pi * ‖a‖ := by
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat, mul_one]

/-- The pointwise bound behind Q3b. -/
theorem norm_qPart_le (P₁ P₂ : MagPot) (k : R3) {f₁ f₂ : R3 → ℂ} {Df₁ Df₂ : Fin 3 → R3 → ℂ}
    {w : R3 → ℂ} {Dw : Fin 3 → R3 → ℂ} (hf : ∀ x, f₁ x * f₂ x = planeW k x * w x)
    (hD : ∀ j x, Df₁ j x * f₂ x + f₁ x * Df₂ j x =
      planeW k x * (Dw j x - 2 * (Real.pi : ℂ) * Complex.I * (k j : ℂ) * w x)) (x : R3) :
    ‖qPart P₁ P₂ f₁ Df₁ f₂ Df₂ x‖ ≤ ‖g0Diff P₁ P₂ x‖ * ‖w x‖ +
      ∑ j, (‖gDiff P₁ P₂ j x‖ * ‖Dw j x‖ + 2 * Real.pi * ‖k j‖ * (‖gDiff P₁ P₂ j x‖ * ‖w x‖)) := by
  simp only [qPart, hf, hD]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ => ?_)))
  · rw [norm_mul, norm_mul, norm_planeW, one_mul]; rfl
  · rw [norm_mul, norm_mul, norm_planeW, one_mul]
    calc ‖P₁.g j x - P₂.g j x‖ * ‖Dw j x - 2 * (Real.pi : ℂ) * Complex.I * (k j : ℂ) * w x‖
        ≤ ‖gDiff P₁ P₂ j x‖ * (‖Dw j x‖ + 2 * Real.pi * ‖k j‖ * ‖w x‖) := by
          refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans_eq ?_) (norm_nonneg _)
          rw [norm_mul, norm_two_pi_I_mul]
      _ = _ := by ring

/-- **Q3b, Hölder half**:
`|∫_B qPart| ≤ ‖g₀‖₃‖w‖_{3/2} + ∑ⱼ ‖gⱼ‖₃(‖∂ⱼw‖_{3/2} + 2π|kⱼ|‖w‖_{3/2})`. -/
theorem enorm_integral_qPart_le (P₁ P₂ : MagPot) (k : R3) {f₁ f₂ : R3 → ℂ}
    {Df₁ Df₂ : Fin 3 → R3 → ℂ} {w : R3 → ℂ} {Dw : Fin 3 → R3 → ℂ}
    (hf : ∀ x, f₁ x * f₂ x = planeW k x * w x)
    (hD : ∀ j x, Df₁ j x * f₂ x + f₁ x * Df₂ j x =
      planeW k x * (Dw j x - 2 * (Real.pi : ℂ) * Complex.I * (k j : ℂ) * w x))
    (hg0 : AEStronglyMeasurable (g0Diff P₁ P₂) μB)
    (hg : ∀ j, AEStronglyMeasurable (gDiff P₁ P₂ j) μB) (hw : AEStronglyMeasurable w μB)
    (hDw : ∀ j, AEStronglyMeasurable (Dw j) μB) :
    ‖∫ x, qPart P₁ P₂ f₁ Df₁ f₂ Df₂ x ∂μB‖ₑ ≤
      eLpNorm (g0Diff P₁ P₂) 3 μB * eLpNorm w (3 / 2) μB +
        ∑ j, (eLpNorm (gDiff P₁ P₂ j) 3 μB * eLpNorm (Dw j) (3 / 2) μB +
          ENNReal.ofReal (2 * Real.pi * ‖k j‖) *
            (eLpNorm (gDiff P₁ P₂ j) 3 μB * eLpNorm w (3 / 2) μB)) := by
  have hpt : ∀ x, ‖qPart P₁ P₂ f₁ Df₁ f₂ Df₂ x‖ₑ ≤ ‖g0Diff P₁ P₂ x‖ₑ * ‖w x‖ₑ +
      ∑ j, (‖gDiff P₁ P₂ j x‖ₑ * ‖Dw j x‖ₑ +
        ENNReal.ofReal (2 * Real.pi * ‖k j‖) * (‖gDiff P₁ P₂ j x‖ₑ * ‖w x‖ₑ)) := fun x => by
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal (norm_qPart_le P₁ P₂ k hf hD x)).trans_eq ?_
    rw [ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun _ _ => by positivity),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ENNReal.ofReal_mul (norm_nonneg _),
      ofReal_norm, ofReal_norm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (norm_nonneg _),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (norm_nonneg _)]
    simp only [ofReal_norm]
  have hm : ∀ {f g : R3 → ℂ}, AEStronglyMeasurable f μB → AEStronglyMeasurable g μB →
      AEMeasurable (fun x => ‖f x‖ₑ * ‖g x‖ₑ) μB := fun hf hg =>
    hf.eNorm.mul hg.eNorm
  calc ‖∫ x, qPart P₁ P₂ f₁ Df₁ f₂ Df₂ x ∂μB‖ₑ ≤ ∫⁻ x, ‖qPart P₁ P₂ f₁ Df₁ f₂ Df₂ x‖ₑ ∂μB :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ x, (‖g0Diff P₁ P₂ x‖ₑ * ‖w x‖ₑ +
          ∑ j, (‖gDiff P₁ P₂ j x‖ₑ * ‖Dw j x‖ₑ +
            ENNReal.ofReal (2 * Real.pi * ‖k j‖) * (‖gDiff P₁ P₂ j x‖ₑ * ‖w x‖ₑ))) ∂μB :=
        lintegral_mono hpt
    _ = (∫⁻ x, ‖g0Diff P₁ P₂ x‖ₑ * ‖w x‖ₑ ∂μB) +
          ∑ j, ((∫⁻ x, ‖gDiff P₁ P₂ j x‖ₑ * ‖Dw j x‖ₑ ∂μB) +
            ENNReal.ofReal (2 * Real.pi * ‖k j‖) * ∫⁻ x, ‖gDiff P₁ P₂ j x‖ₑ * ‖w x‖ₑ ∂μB) := by
        rw [lintegral_add_left' (hm hg0 hw), lintegral_finsetSum' (f := fun j x =>
          ‖gDiff P₁ P₂ j x‖ₑ * ‖Dw j x‖ₑ +
            ENNReal.ofReal (2 * Real.pi * ‖k j‖) * (‖gDiff P₁ P₂ j x‖ₑ * ‖w x‖ₑ)) _ fun j _ =>
          (hm (hg j) (hDw j)).add ((hm (hg j) hw).const_mul _)]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [lintegral_add_left' (hm (hg j) (hDw j)), lintegral_const_mul'' _ (hm (hg j) hw)]
    _ ≤ _ := by
        gcongr with j
        · exact lintegral_enorm_mul_le hg0 hw
        · exact lintegral_enorm_mul_le (hg j) (hDw j)
        · exact lintegral_enorm_mul_le (hg j) hw

end MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseHolder3D
