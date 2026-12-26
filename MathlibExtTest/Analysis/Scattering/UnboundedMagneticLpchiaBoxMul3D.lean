/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaBoxMul3D

open MeasureTheory
open scoped ENNReal FourierTransform
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanMixedNorm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D

/-! Statement freeze for rung A2-3d-3a (box sums of a product, Lemma lpchia). -/

example (i : ℕ) : boxScale i = (2 : ℝ) ^ i / (2 * Real.pi) := rfl

example (F : HabFrame) (V : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hV0 : V (ev 0) = F.e1) (hV1 : V (ev 1) = F.e2) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {k1 k2 : ℝ → ℂ} (hk1 : Integrable k1) (hk2 : Integrable k2) (hk1m : Measurable k1)
    (hk2m : Measurable k2) (hk1b : ∀ t : ℝ, |t| ≤ 1 → 1 ≤ ‖𝓕 k1 t‖)
    (hk2b : ∀ t : ℝ, |t| ≤ 1 → 1 ≤ ‖𝓕 k2 t‖)
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {H : EuclideanSpace ℝ (Fin 3) → ℂ} {A : EuclideanSpace ℝ (Fin 3) → E₁}
    {G : EuclideanSpace ℝ (Fin 3) → E₂}
    (hHAG : ∀ x, ‖H x‖ₑ ≤ ‖A x‖ₑ * ‖G x‖ₑ) (hH : Integrable H) (hHm : Measurable H)
    (hA : Measurable fun x => ‖A x‖ₑ) (hG : Measurable fun x => ‖G x‖ₑ) :
    ∑' q : ℕ × ℕ, ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ * ∫⁻ ξ in boxSet F q, ‖𝓕 H ξ‖ₑ ^ 2 ≤
      ((1 - ENNReal.ofReal ((2 : ℝ) ^ (-σ)))⁻¹) ^ 2 *
        (boxConst (1 - σ / 2)⁻¹ (σ / 2)⁻¹ k1 k2 * mixLinf 2 (A ∘ V) *
          mixLpq 2 (2 / (1 - σ)) (G ∘ V)) ^ 2 :=
  boxSum_le F V hV0 hV1 hσ0 hσ1 hk1 hk2 hk1m hk2m hk1b hk2b hHAG hH hHm hA hG
