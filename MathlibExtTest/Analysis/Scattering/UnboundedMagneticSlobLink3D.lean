/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticSlobLink3D

open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D MeasureTheory
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open scoped ENNReal

/-! Statement freeze for MS3c-4 (bounds in MS0's `slobNorm`). -/

example (σ : ℝ) (f : R3 → ℂ) :
    slobNorm σ f = eLpNorm f 3 volume +
      (∫⁻ a, ∫⁻ b, ‖f a - f b‖ₑ ^ (3 : ℝ) / ‖a - b‖ₑ ^ (3 + 3 * σ)) ^ (1 / 3 : ℝ) := rfl

example (σ : ℝ) (f : R3 → ℂ) : slobD σ f ≤ slobNorm σ f ^ (3 : ℝ) := slobD_le_slobNorm σ f

example (σ : ℝ) {f : R3 → ℂ} (hf : AEStronglyMeasurable f volume) :
    ∫⁻ a, ‖f a‖ₑ ^ (3 : ℝ) ≤ slobNorm σ f ^ (3 : ℝ) := lintegral_rpow_le_slobNorm σ hf

example {σ : ℝ} (hσ : 1 / 3 < σ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : R3 → ℂ, Continuous f → ∀ (P : ℂ →ₗᵢ[ℝ] R3) (x : R3),
      ∫⁻ w : ℂ, ‖f (x - P w)‖ₑ ^ (3 : ℝ) ≤ C * slobNorm σ f ^ (3 : ℝ) :=
  lintegral_plane_le_slobNorm hσ

example {σ : ℝ} (hσ : 1 / 3 < σ) (ρ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : R3 → ℂ, Continuous g → (∀ z, ρ < ‖z‖ → g z = 0) →
      ∀ (P : ℂ →ₗᵢ[ℝ] R3) (x : R3),
        ‖∫ w : ℂ, w⁻¹ * g (x - P w)‖ₑ ≤ C * slobNorm σ g :=
  enorm_cauchy_plane_le_slobNorm hσ ρ
