/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticGaugeSlob3D

open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D MeasureTheory Real
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open scoped ENNReal SchwartzMap FourierTransform LineDeriv ContDiff

/-! Statement freeze for MS8a-G3a (`W^{σ,3}` bounds for `ψ_S`, uniform in the scales). -/

example (l : Fin 3) : ∫ z, lpEll l z = 0 := integral_lpEll l

example {g : R3 → ℂ} (hg : ContDiff ℝ 1 g) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    slobD σ g ≤ ((∫⁻ a, ‖fderiv ℝ g a‖ₑ ^ (3 : ℝ)) + 8 * ∫⁻ a, ‖g a‖ₑ ^ (3 : ℝ)) * rzI σ :=
  slobD_le_of_contDiff hg hσ0 hσ1

example {g : Fin 3 → R3 → ℂ} (hg : ∀ l, Measurable (g l)) (σ : ℝ) :
    slobNorm σ (fun a => ∑ l, g l a) ≤ (1 + 9 ^ (1 / 3 : ℝ)) * ∑ l, slobNorm σ (g l) :=
  slobNorm_sum3_le hg σ

example {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (R : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (S : Finset ℤ) (H : Fin 3 → R3 → ℂ), (∀ l, Integrable (H l)) →
      (∀ l, Measurable (H l)) → (∀ l x, R < ‖x‖ → H l x = 0) →
        ∀ j, slobNorm σ (pd j (habPsiC S H)) ≤ C * ∑ l, slobNorm σ (H l) :=
  exists_slobNorm_pd_habPsiC_le hσ0 hσ1 R

example {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (R : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (S : Finset ℤ) (H : Fin 3 → R3 → ℂ), (∀ l, Integrable (H l)) →
      (∀ l, Measurable (H l)) → (∀ l x, R < ‖x‖ → H l x = 0) →
        slobNorm σ (habPsiC S H) ≤ C * ∑ l, slobNorm σ (H l) :=
  exists_slobNorm_habPsiC_le hσ0 hσ1 R
