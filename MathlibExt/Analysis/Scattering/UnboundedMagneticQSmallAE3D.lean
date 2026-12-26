/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticQSmallStep3D

/-!
# Unbounded magnetic stability, Q6c without measurability of the A-differences

The class gives `Aⱼ` only as integrable (`MagIntCoeff`), not measurable. Every quantity in
`habStepZeroSmall_small` is unchanged when `Hⱼ = A₁ⱼ − A₂ⱼ` is replaced by a measurable function
a.e. equal to it: the pairings (`integral_congr_ae`), `slobD` (`slobD_congr_ae`) and `𝓕 H`
(`Real.fourier_congr_ae`). So `habStepZeroSmall_small_ae` drops the measurability hypothesis.
-/

@[expose] public noncomputable section

open MeasureTheory Set FourierTransform Real
open scoped ENNReal SchwartzMap ComplexConjugate LineDeriv

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticQSmallAE3D

open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOEquation3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroPieces3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQSmall3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQSmallStep3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D

theorem slobD_congr_ae (s : ℝ) {f g : R3 → ℂ} (h : f =ᵐ[volume] g) : slobD s f = slobD s g := by
  unfold slobD
  refine lintegral_congr_ae ?_
  filter_upwards [h] with x hx
  refine lintegral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hx, hy]

theorem lowC_congr_ae (N : ℝ) {f g : R3 → ℂ} (h : f =ᵐ[volume] g) : lowC N f = lowC N g := by
  unfold lowC
  simp_rw [Real.fourier_congr_ae h]

/-- **Q6c, a.e. form**: `habStepZeroSmall_small` with no measurability hypothesis on
`Hⱼ = A₁ⱼ − A₂ⱼ` (integrable by `MagIntCoeff`). -/
theorem habStepZeroSmall_small_ae {a s s₂ : ℝ} (ha14 : 1 / 4 < a) (ha3 : a < 1 / 3)
    (h1 : 1 - 2 * a < s) (h2 : 1 / 3 < s) (hss : s ≤ s₂) (hs₂ : s₂ ≤ 1) :
    ∃ C : Fin 3 → ℝ≥0∞, (∀ j, C j ≠ ⊤) ∧ ∀ {P₁ P₂ : MagPot}, MagIntCoeff P₁ → MagIntCoeff P₂ →
      (∀ j, slobD s₂ (aDiff P₁ P₂ j) ≠ ⊤) →
      ∀ {τ : ℝ}, 8 ≤ τ → ∀ (F : HabFrame) {N : ℝ}, 1 ≤ N → ∀ (CQ : ℝ≥0∞),
      (∀ u v : 𝓢(R3, ℂ),
        ‖u2Pair (stepZeroD0 P₁ P₂) (fun j x => P₁.g j x - P₂.g j x) u v‖ₑ ≤
          CQ * (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ))) →
      HabStepZeroSmall τ F P₁ P₂
        ((2 * ∑ j, (C j * ENNReal.ofReal (N ^ (-(s₂ - s))) *
            slobD s₂ (aDiff P₁ P₂ j) ^ (1 / 3 : ℝ) + lowC N (aDiff P₁ P₂ j)) + CQ) ^ 2) := by
  have he : ∀ j : Fin 3, ‖unitE j‖ ≤ 1 := fun j => by simp [unitE]
  choose C hC hU using fun j : Fin 3 => habA_pair_small ha14 ha3 h1 h2 hss hs₂ (he j)
  refine ⟨C, hC, ?_⟩
  intro P₁ P₂ hP₁ hP₂ hD τ hτ F N hN CQ hQ
  refine habStepZeroSmall_of_U1_U2 hP₁ hP₂ _ CQ (fun G _ j u w => ?_) hQ
  have hi : Integrable (aDiff P₁ P₂ j) := (hP₁.A j).sub (hP₂.A j)
  set H' := hi.1.mk (aDiff P₁ P₂ j)
  have hae : aDiff P₁ P₂ j =ᵐ[volume] H' := hi.1.ae_eq_mk
  have hH' : Integrable H' := hi.congr hae
  have hm : Measurable H' := hi.1.stronglyMeasurable_mk.measurable
  have hD' : slobD s₂ H' ≠ ⊤ := by rw [← slobD_congr_ae s₂ hae]; exact hD j
  have hint : ∫ x, ((P₁.A j x : ℂ) - P₂.A j x) * (∂_{unitE j} u) x * conj (w x) =
      ∫ x, H' x * (∂_{unitE j} u) x * conj (w x) := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [← hx]; rfl
  rw [hint, slobD_congr_ae s₂ hae, lowC_congr_ae N hae]
  exact hU j hτ G hN hH' hm hD' u w

end MathlibExt.Analysis.Scattering.UnboundedMagneticQSmallAE3D
