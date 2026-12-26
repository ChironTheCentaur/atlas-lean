/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticPhaseDeriv3D

open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D MeasureTheory
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open scoped ENNReal SchwartzMap

/-! Statement freeze for MS3d-P3 (Bernstein bounds for the Haberman phase). -/

example (σ : ℝ) (g : R3 → ℂ) : Qf σ g = (∫⁻ a, ‖g a‖ₑ ^ (3 : ℝ)) + slobD σ g := rfl

example (A : Fin 3 → R3 → ℂ) : AdmA A ↔ (∀ j, Integrable (A j)) ∧ ∀ j, Measurable (A j) :=
  Iff.rfl

example (κ : 𝓢(R3, ℂ)) {χ : R3 → ℂ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) {ρ : ℝ}
    (hχs : tsupport χ ⊆ Metric.closedBall 0 ρ) {σ : ℝ} (hσ : 1 / 3 < σ) (hσ1 : σ < 1)
    (i k : Fin 3) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ N : ℝ, 1 ≤ N → ∀ U A, AdmA A → ∀ x : R3,
      ‖habPhase κ χ N U A x‖ₑ ≤ C * (∑ j, Qf σ (A j)) ^ (1 / (3 : ℝ)) ∧
      ‖(N : ℂ)⁻¹ * pd i (habPhase κ χ N U A) x‖ₑ ≤ C * (∑ j, Qf σ (A j)) ^ (1 / (3 : ℝ)) ∧
      ‖(N : ℂ)⁻¹ * (N : ℂ)⁻¹ * pd k (pd i (habPhase κ χ N U A)) x‖ₑ ≤
        C * (∑ j, Qf σ (A j)) ^ (1 / (3 : ℝ)) :=
  habPhase_bernstein κ hχ hχs hσ hσ1 i k
