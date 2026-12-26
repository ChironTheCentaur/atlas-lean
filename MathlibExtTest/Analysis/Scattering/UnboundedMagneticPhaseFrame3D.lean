/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticPhaseFrame3D

open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D MeasureTheory
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open scoped ENNReal SchwartzMap

/-! Statement freeze for MS3d-P1/P2 (frames, phase sup, Haberman phase). -/

example (U : R3 ≃ₗᵢ[ℝ] R3) : frameZ U = fun j =>
    (⟨U (EuclideanSpace.single 0 1) j, U (EuclideanSpace.single 1 1) j⟩ : ℂ) := rfl

example (U : R3 ≃ₗᵢ[ℝ] R3) : IsUnitCR (frameZ U) := isUnitCR_frameZ U

example (κ : 𝓢(R3, ℂ)) (χ : R3 → ℂ) (N : ℝ) (U : R3 ≃ₗᵢ[ℝ] R3) (A : Fin 3 → R3 → ℂ) :
    habPhase κ χ N U A =
      cauchyPhase (frameZ U) (fun x => χ x * ∑ j, frameZ U j * convK (dil N κ) (A j) x) := rfl

example {σ : ℝ} (hσ : 1 / 3 < σ) (ρ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ ζ0 : Fin 3 → ℂ, IsUnitCR ζ0 → ∀ g : R3 → ℂ, Continuous g →
      (∀ z, ρ < ‖z‖ → g z = 0) → ∀ x : R3, ‖cauchyPhase ζ0 g x‖ₑ ≤ C * slobNorm σ g :=
  enorm_cauchyPhase_le_slobNorm hσ ρ

example (κ : 𝓢(R3, ℂ)) {χ : R3 → ℂ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχc : HasCompactSupport χ) {N : ℝ} (hN : 0 < N) (U : R3 ≃ₗᵢ[ℝ] R3)
    {A : Fin 3 → R3 → ℂ} (hA : ∀ j, Integrable (A j)) (x : R3) :
    ∑ j, frameZ U j * pd j (habPhase κ χ N U A) x = habSrc κ χ N U A x :=
  dbar_habPhase κ hχ hχc hN U hA x

example (κ : 𝓢(R3, ℂ)) {χ : R3 → ℂ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχc : HasCompactSupport χ) {N : ℝ} (hN : 0 < N) (U : R3 ≃ₗᵢ[ℝ] R3)
    {A : Fin 3 → R3 → ℂ} (hA : ∀ j, Integrable (A j)) :
    ContDiff ℝ (⊤ : ℕ∞) (habPhase κ χ N U A) :=
  contDiff_habPhase κ hχ hχc hN U hA
