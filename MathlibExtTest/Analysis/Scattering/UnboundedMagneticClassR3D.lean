/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticClassR3D

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

local notation "R3" => EuclideanSpace ℝ (Fin 3)

open MeasureTheory Metric
open scoped ENNReal
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticClassR3D

/-! Statement freeze and axiom audit for UnboundedMagneticClassR3D. -/

/-- `HabMagClassR`, frozen definition. -/
example (R ε₀ s t M : ℝ) (P : MagPot) : HabMagClassR R ε₀ s t M P ↔ ((∀ j, MemLp (P.A j) 3 volume) ∧
  (∀ j, ∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) R → P.A j x = 0) ∧
  ∑ j, slobNorm s (fun x => (P.A j x : ℂ)) ≤ ENNReal.ofReal ε₀ ∧
  MemLp P.g0 3 volume ∧ (∀ j, MemLp (P.g j) 3 volume) ∧
  (∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) (3 / 4) → P.g0 x = 0) ∧
  (∀ j, ∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) (3 / 4) → P.g j x = 0) ∧
  slobNorm t P.g0 + ∑ j, slobNorm t (P.g j) ≤ ENNReal.ofReal M ∧
  (∀ φ, IsTest φ → Disjoint (tsupport φ) (closedBall (0 : R3) R) → qDist P φ = 0) ∧
  ∀ u Gu, IsH10B u Gu → IsMagSolB P u Gu → u =ᵐ[volume] 0) :=
  Iff.rfl

/-- `habMagClassR_half`, as stated. -/
example (ε₀ s t M : ℝ) (P : MagPot) :
    HabMagClassR (1 / 2) ε₀ s t M P ↔ HabMagClass ε₀ s t M P := by
  apply habMagClassR_half <;> assumption

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticClassR3D.habMagClassR_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habMagClassR_half

