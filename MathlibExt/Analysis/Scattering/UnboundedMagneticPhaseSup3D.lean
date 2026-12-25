/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticSliceSobolev3D

/-!
# Phase sup bound by the `W^{σ,3}` norm, uniform in the frame (MS3c-1)

Lemma U1(ii) core (Theorem A, `A` real): combining MS3a (`enorm_integral_inv_mul_le`, planar
Cauchy transform ≤ `L³` slice norm) with MS3b (`lintegral_plane_rpow_three_le`, slice `L³` ≤
`W^{σ,3}` for `σ > 1/3`): for continuous `g` vanishing off a ball,

  `‖∫ w, w⁻¹ g(x - P w)‖ₑ ≤ C (‖g‖₃³ + [g]³_{σ,3})^{1/3}`

uniformly in the plane `P` and the point `x`. Also: the `L³` norm and the Slobodeckij double
integral are invariant under every linear isometry of `ℝ³` (rotation invariance of `W^{σ,3}`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

open MeasureTheory Set Metric
open scoped ENNReal

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- **MS3c-1: uniform phase sup bound.** -/
theorem enorm_cauchy_plane_le {σ : ℝ} (hσ : 1 / 3 < σ) (ρ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : 𝔼 → ℂ, Continuous g → (∀ z, ρ < ‖z‖ → g z = 0) →
      ∀ (P : ℂ →ₗᵢ[ℝ] 𝔼) (x : 𝔼),
        ‖∫ w : ℂ, w⁻¹ * g (x - P w)‖ₑ ≤
          C * ((∫⁻ a, ‖g a‖ₑ ^ (3 : ℝ)) + slobD σ g) ^ (1 / (3 : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := lintegral_plane_rpow_three_le hσ
  refine ⟨phaseL3Const ρ * C ^ (1 / (3 : ℝ)), ENNReal.mul_ne_top (phaseL3Const_ne_top ρ)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC), fun g hg hgρ P x => ?_⟩
  refine (enorm_integral_inv_mul_le P hg.measurable hgρ x).trans ?_
  rw [mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hb g hg P x) (by norm_num))

/-- `L³` is invariant under linear isometries of `ℝ³`. -/
theorem lintegral_rpow_comp_isometry (U : 𝔼 ≃ₗᵢ[ℝ] 𝔼) (f : 𝔼 → ℂ) :
    ∫⁻ a, ‖f (U a)‖ₑ ^ (3 : ℝ) = ∫⁻ a, ‖f a‖ₑ ^ (3 : ℝ) :=
  U.measurePreserving.lintegral_comp_emb U.toMeasurableEquiv.measurableEmbedding
    (fun b => ‖f b‖ₑ ^ (3 : ℝ))

/-- The Slobodeckij double integral is invariant under linear isometries of `ℝ³`. -/
theorem slobD_comp_isometry (σ : ℝ) (U : 𝔼 ≃ₗᵢ[ℝ] 𝔼) (f : 𝔼 → ℂ) :
    slobD σ (fun a => f (U a)) = slobD σ f := by
  have hU := U.measurePreserving
  have hE := U.toMeasurableEquiv.measurableEmbedding
  unfold slobD
  have inner : ∀ a : 𝔼, ∫⁻ b, ‖f (U a) - f (U b)‖ₑ ^ (3 : ℝ) / ‖a - b‖ₑ ^ (3 + 3 * σ) =
      ∫⁻ b, ‖f (U a) - f b‖ₑ ^ (3 : ℝ) / ‖U a - b‖ₑ ^ (3 + 3 * σ) := by
    intro a
    have e : ∀ b, ‖a - b‖ₑ = ‖U a - U b‖ₑ := fun b => by
      rw [← map_sub, LinearIsometryEquiv.enorm_map]
    simp_rw [e]
    exact hU.lintegral_comp_emb hE
      (fun b' => ‖f (U a) - f b'‖ₑ ^ (3 : ℝ) / ‖U a - b'‖ₑ ^ (3 + 3 * σ))
  simp_rw [inner]
  exact hU.lintegral_comp_emb hE
    (fun a' => ∫⁻ b, ‖f a' - f b‖ₑ ^ (3 : ℝ) / ‖a' - b‖ₑ ^ (3 + 3 * σ))

end MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
