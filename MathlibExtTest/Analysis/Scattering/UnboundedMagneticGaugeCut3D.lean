/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticGaugeCut3D

open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D MeasureTheory Real
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open scoped ENNReal SchwartzMap FourierTransform LineDeriv ContDiff

/-! Statement freeze for MS8a-G3b (the cut-off gauge `ψ = χ̃ ψ_S`). -/

example : habChi = ⟨3 / 5, 4 / 5, by norm_num, by norm_num⟩ := rfl

example (x : R3) : habChiC x = ((habChi x : ℝ) : ℂ) := rfl

example (S : Finset ℤ) (H : Fin 3 → R3 → ℂ) (x : R3) :
    habPsi S H x = habChiC x * habPsiC S H x := rfl

example (S : Finset ℤ) {H : Fin 3 → R3 → ℂ} (hH : ∀ l, Integrable (H l)) :
    ContDiff ℝ ∞ (habPsi S H) := contDiff_habPsi S hH

example (S : Finset ℤ) (H : Fin 3 → R3 → ℂ) {x : R3} (hx : 4 / 5 ≤ ‖x‖) :
    habPsi S H x = 0 := habPsi_eq_zero S H hx

example {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (R : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (S : Finset ℤ) (H : Fin 3 → R3 → ℂ), (∀ l, Integrable (H l)) →
      (∀ l, Measurable (H l)) → (∀ l x, R < ‖x‖ → H l x = 0) →
        ∀ j, slobNorm σ (pd j (habPsi S H)) ≤ C * ∑ l, slobNorm σ (H l) :=
  exists_slobNorm_pd_habPsi_le hσ0 hσ1 R

example :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (S : Finset ℤ) (H : Fin 3 → R3 → ℂ), (∀ l, Integrable (H l)) →
      (∀ l, Measurable (H l)) → (∀ l x, 1 / 2 < ‖x‖ → H l x = 0) →
        ∫⁻ x, ∑ j, ‖H j x - pd j (habPsi S H) x‖ₑ ^ 2 ≤
          C * ∫⁻ x, ∑ j, ‖habGsub S H j x‖ₑ ^ 2 :=
  exists_lintegral_sub_pd_habPsi_le
