/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBilin3D

open MeasureTheory
open scoped SchwartzMap
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBilin3D

/-! Statement freeze, non-vacuity and axiom audit for MS6c-2a step 1. -/

/-- The named input is the Step 0 integrand on Schwartz pairs, `X^{1/2}` at `F` and `F.neg`. -/
example (τ : ℝ) (F : HabFrame) (P₁ P₂ : MagPot) (ε : ENNReal) :
    HabStepZeroSmall τ F P₁ P₂ ε ↔ ∀ u v : 𝓢(R3, ℂ),
      ‖∫ x, stepZeroIntegrand P₁ P₂ u (sGrad u) v (sGrad v) x‖ₑ ^ 2 ≤
        ε * habX τ F (1 / 2) u * habX τ F.neg (1 / 2) v := Iff.rfl

/-- Non-vacuity: equal potentials satisfy the named bound with `ε = 0`. -/
example (τ : ℝ) (F : HabFrame) (P : MagPot) : HabStepZeroSmall τ F P P 0 := by
  intro u v
  simp [stepZeroIntegrand]

example {P₁ P₂ : MagPot} (hP₁ : MagIntCoeff P₁) (hP₂ : MagIntCoeff P₂) {R : ℝ}
    (hA₁ : ∀ j, ∀ x, R < ‖x‖ → P₁.A j x = 0) (hg0₁ : ∀ x, R < ‖x‖ → P₁.g0 x = 0)
    (hg₁ : ∀ j, ∀ x, R < ‖x‖ → P₁.g j x = 0)
    (hA₂ : ∀ j, ∀ x, R < ‖x‖ → P₂.A j x = 0) (hg0₂ : ∀ x, R < ‖x‖ → P₂.g0 x = 0)
    (hg₂ : ∀ j, ∀ x, R < ‖x‖ → P₂.g j x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (ε : ℝ), 0 ≤ ε →
      HabStepZeroSmall τ F P₁ P₂ (ENNReal.ofReal (ε ^ 2)) →
      ∃ B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ, ‖B‖ ≤ C * ε ∧
        ∀ u v, B (habEmbedDot τ F u) (habEmbedDot τ F.neg v) =
          ∫ x, stepZeroIntegrand P₁ P₂ u (sGrad u) v (sGrad v) x :=
  exists_stepZeroBilin_dot hP₁ hP₂ hA₁ hg0₁ hg₁ hA₂ hg0₂ hg₂

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBilin3D.exists_stepZeroBilin_dot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_stepZeroBilin_dot
