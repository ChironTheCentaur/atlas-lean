/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticSliceL2_3D

open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D MeasureTheory
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open scoped ENNReal

/-! Statement freeze for MS3d-P4 (`L^∞L²_{Ue}` slices). -/

example {σ : ℝ} (hσ : 1 / 3 < σ) (ρ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : R3 → ℂ, Continuous f → (∀ z, ρ < ‖z‖ → f z = 0) →
      ∀ (P : ℂ →ₗᵢ[ℝ] R3) (x : R3),
        (∫⁻ w : ℂ, ‖f (x - P w)‖ₑ ^ (2 : ℝ)) ^ (3 : ℝ) ≤ C * Qf σ f ^ (2 : ℝ) :=
  lintegral_plane_sq_rpow_le hσ ρ

example {σ : ℝ} (hσ : 1 / 3 < σ) (ρ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : R3 → ℂ, Continuous f → (∀ z, ρ < ‖z‖ → f z = 0) →
      ∀ (P : ℂ →ₗᵢ[ℝ] R3) (x : R3),
        (∫⁻ w : ℂ, ‖f (x - P w)‖ₑ ^ (2 : ℝ)) ^ (3 : ℝ) ≤ C * slobNorm σ f ^ (6 : ℝ) :=
  lintegral_plane_sq_rpow_le_slobNorm hσ ρ

example {σ : ℝ} (hσ : 1 / 3 < σ) (ρ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ A : R3 → ℂ, Integrable A → Measurable A → MemLp A 3 volume →
      (∀ z, ρ < ‖z‖ → A z = 0) → ∀ P : ℂ →ₗᵢ[ℝ] R3, ∀ᵐ x : R3,
        (∫⁻ w : ℂ, ‖A (x - P w)‖ₑ ^ (2 : ℝ)) ^ (3 : ℝ) ≤ C * Qf σ A ^ (2 : ℝ) :=
  ae_lintegral_plane_sq_rpow_le hσ ρ
