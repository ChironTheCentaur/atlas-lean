/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticA3Close3D

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

local notation "R3" => EuclideanSpace ℝ (Fin 3)

open MeasureTheory Metric Set
open scoped ENNReal FourierTransform SchwartzMap
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticThmAWiring3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticC4Bridge3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCurlSmallLe3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA3Close3D

/-! Statement freeze and axiom audit for UnboundedMagneticA3Close3D. -/

/-- `habThmAInputs_of_halves`, as stated. -/
example
    {θ : 𝓢(R3, ℂ)} {Rθ : ℝ} (hθ : ∀ x ∈ ball (0 : R3) 2, θ x = 1)
    (hθs : ∀ x, Rθ < ‖x‖ → θ x = 0)
    {ψ : R3 → ℂ} (hψ1 : ∀ x : R3, ‖x‖ ≤ 1 / 2 → ψ x = 1)
    (hψ0 : ∀ x : R3, 1 < ‖x‖ → ψ x = 0) (hψb : ∀ x, ‖ψ x‖ ≤ 1)
    (AR : ℝ → ℝ → ℝ → ℝ → Prop)
    (hq : ∀ s : ℝ, 1 / 3 < s → s < 1 → QHalf θ ψ AR s)
    (hA2 : ∀ s : ℝ, 1 / 3 < s → s < 1 → ∃ εA : ℝ, 0 < εA ∧ ∀ t M : ℝ, 0 < t → t < 1 →
      HabA2RateIn s t εA M θ ψ ∧ AR s t εA M) :
    HabThmAInputs := by
  apply habThmAInputs_of_halves <;> assumption

/-- `unboundedMagStabThmA_of_halves`, as stated. -/
example
    {θ : 𝓢(R3, ℂ)} {Rθ : ℝ} (hθ : ∀ x ∈ ball (0 : R3) 2, θ x = 1)
    (hθs : ∀ x, Rθ < ‖x‖ → θ x = 0)
    {ψ : R3 → ℂ} (hψ1 : ∀ x : R3, ‖x‖ ≤ 1 / 2 → ψ x = 1)
    (hψ0 : ∀ x : R3, 1 < ‖x‖ → ψ x = 0) (hψb : ∀ x, ‖ψ x‖ ≤ 1)
    (AR : ℝ → ℝ → ℝ → ℝ → Prop)
    (hq : ∀ s : ℝ, 1 / 3 < s → s < 1 → QHalf θ ψ AR s)
    (hA2 : ∀ s : ℝ, 1 / 3 < s → s < 1 → ∃ εA : ℝ, 0 < εA ∧ ∀ t M : ℝ, 0 < t → t < 1 →
      HabA2RateIn s t εA M θ ψ ∧ AR s t εA M) :
    UnboundedMagStabThmA := by
  apply unboundedMagStabThmA_of_halves <;> assumption

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA3Close3D.habThmAInputs_of_halves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habThmAInputs_of_halves

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA3Close3D.unboundedMagStabThmA_of_halves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unboundedMagStabThmA_of_halves


/-! The q-half shape, frozen against statement (1) of ms9/r6b/A3_CLOSE_STATEMENT.lean. -/
example (θ : 𝓢(R3, ℂ)) (ψ : R3 → ℂ) (AR : ℝ → ℝ → ℝ → ℝ → Prop) (s : ℝ) :
    QHalf θ ψ AR s = ∀ εA : ℝ, 0 < εA → (∀ t M : ℝ, 0 < t → t < 1 → HabA2RateIn s t εA M θ ψ) →
    (∀ t M : ℝ, 0 < t → t < 1 → AR s t εA M) →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ t M : ℝ, 0 < t → t < 1 → 0 ≤ M → ∀ κ : ℝ, 0 < κ →
      ∃ γ₂ bq c s₂ C3 Bq T₀ : ℝ, 0 < γ₂ ∧ γ₂ ≤ 1 ∧ 0 < bq ∧ 3 * bq < c ∧ 0 < s₂ ∧
        0 ≤ C3 ∧ 0 ≤ Bq ∧ 1 ≤ T₀ ∧
        ∀ P₁ P₂ : MagPot, HabMagClass ε₀ s t M P₁ → HabMagClass ε₀ s t M P₂ →
        ∀ δ : ℝ, 0 < δ → δ ≤ Real.exp (-(T₀ / κ)) → MagDataErrLe P₁ P₂ δ →
          QPairInput bq c s₂ C3 Bq P₁ P₂ ((κ * Real.log (1 / δ)) ^ γ₂) := rfl
