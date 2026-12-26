/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticA24RateIn3D

set_option autoImplicit false
set_option linter.unusedVariables false

open MeasureTheory Metric Set
open scoped ENNReal ComplexConjugate SchwartzMap
open MathlibExt.Analysis.Scattering
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticClassR3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticC4Bridge3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPairRate3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA24RateIn3D
local notation "E3" => EuclideanSpace ℝ (Fin 3)

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! Test twin of `UnboundedMagneticA24RateIn3D`: the statements, re-applied, and their axioms. -/

example {R R' ε₀ s t M : ℝ} (h : R ≤ R') {P : MagPot}
    (hP : HabMagClassR R ε₀ s t M P) : HabMagClassR R' ε₀ s t M P :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24RateIn3D.habMagClassR_mono h hP

example {P : MagPot} (h : RepFacts P) : RepFactsR (4 / 5) P :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24RateIn3D.repFactsR_of_repFacts h

example {s t ε₀ M : ℝ} {θ : 𝓢(E3, ℂ)} {ψ : E3 → ℂ}
    (h : HabA2RateInR (4 / 5) s t ε₀ M θ ψ) : HabA2RateIn s t ε₀ M θ ψ :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24RateIn3D.habA2RateIn_of_R h

example (θ : 𝓢(E3, ℂ))
    {χ ψ ψ' : 𝓢(E3, ℂ)} (hχc : HasCompactSupport (χ : E3 → ℂ))
    (hχ1 : ∀ x ∈ closedBall (0 : E3) 2, χ x = 1) {Rχ : ℝ}
    (hχs : tsupport (χ : E3 → ℂ) ⊆ closedBall 0 Rχ) {Rθ : ℝ} (hθ0 : ∀ x : E3, Rθ ≤ ‖x‖ → θ x = 0)
    (hχθ : ∀ x ∈ ball (0 : E3) Rθ, χ x = 1)
    (hψc : HasCompactSupport (ψ : E3 → ℂ)) (hψr : ∀ x, conj (ψ x) = ψ x) (hψ1 : ∀ x, ‖ψ x‖ ≤ 1)
    (hψs : tsupport (ψ : E3 → ℂ) ⊆ closedBall 0 1) (hψ0 : ∀ x : E3, 9 / 10 ≤ ‖x‖ → ψ x = 0)
    (hψ'c : HasCompactSupport (ψ' : E3 → ℂ)) (hψ'1 : ∀ x ∈ ball (0 : E3) (9 / 10), ψ' x = 1)
    (hψ's : tsupport (ψ' : E3 → ℂ) ⊆ closedBall 0 1)
    (hHQ : ∀ s ε₀ : ℝ, 1 / 3 < s → s < 1 → 0 ≤ ε₀ →
      UnboundedMagneticA24Export3D.HQStmtR s ε₀ θ ψ) :
    ∀ s : ℝ, 1 / 3 < s → s < 1 → ∃ εA : ℝ, 0 < εA ∧ ∀ t M : ℝ, 0 < t → t < 1 →
      HabA2RateIn s t εA M θ ψ ∧ HabA2RateInR (4 / 5) s t εA M θ ψ :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24RateIn3D.habA2Exports_of_HQ θ hχc hχ1 hχs hθ0 hχθ hψc hψr hψ1 hψs hψ0 hψ'c hψ'1 hψ's hHQ

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24RateIn3D.habMagClassR_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24RateIn3D.habMagClassR_mono

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24RateIn3D.repFactsR_of_repFacts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24RateIn3D.repFactsR_of_repFacts

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24RateIn3D.habA2RateIn_of_R' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24RateIn3D.habA2RateIn_of_R

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24RateIn3D.habA2Exports_of_HQ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24RateIn3D.habA2Exports_of_HQ
