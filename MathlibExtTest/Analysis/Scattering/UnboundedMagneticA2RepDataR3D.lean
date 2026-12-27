/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticA2RepDataR3D

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

local notation "R3" => EuclideanSpace ℝ (Fin 3)

open MeasureTheory Filter Metric LineDeriv
open scoped SchwartzMap ENNReal ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroPieces3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2Newton3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2Rep3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2StepZero3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1BlockRep3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2RepData3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2RepR3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2RepDataR3D

/-! Statement freeze and axiom audit for UnboundedMagneticA2RepDataR3D. -/

/-- `stepZeroRep_a2R`, as stated. -/
example {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) {r t : ℝ} (hr : 3 / 2 < r) (hr3 : r < 3) (ht : 0 < t)
    (htr : t < 2 - 3 / r) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {P₁ P₂ : MagPot}, Measurable (a2Sq P₁ P₂) →
      MemLp (a2Sq P₁ P₂) (ENNReal.ofReal r) volume →
      (∀ x, x ∉ closedBall (0 : R3) R → a2Sq P₁ P₂ x = 0) →
      Integrable (a2Sq P₁ P₂) → Integrable (fun x => P₁.g0 x - P₂.g0 x) →
      (∀ j, Integrable (fun x => P₁.g j x - P₂.g j x)) →
      Measurable (fun x => P₁.g0 x - P₂.g0 x) →
      (∀ j, Measurable (fun x => P₁.g j x - P₂.g j x)) →
      StepZeroRep P₁ P₂ (repD0R hR0 hR1 P₁ P₂) (repDR hR0 hR1 P₁ P₂) ∧
      slobNorm t (repD0R hR0 hR1 P₁ P₂) ≤ C * eLpNorm (a2Sq P₁ P₂) (ENNReal.ofReal r) volume +
        slobNorm t (fun x => P₁.g0 x - P₂.g0 x) ∧
      ∀ j, slobNorm t (repDR hR0 hR1 P₁ P₂ j) ≤ slobNorm t (fun x => P₁.g j x - P₂.g j x) +
        C * eLpNorm (a2Sq P₁ P₂) (ENNReal.ofReal r) volume := by
  apply stepZeroRep_a2R <;> assumption

/-- `a2Sq_farR`, as stated. -/
example {R : ℝ} {P₁ P₂ : MagPot} (h₁ : ∀ j x, R < ‖x‖ → P₁.A j x = 0)
    (h₂ : ∀ j x, R < ‖x‖ → P₂.A j x = 0) :
    ∀ x, x ∉ closedBall (0 : R3) R → a2Sq P₁ P₂ x = 0 := by
  apply a2Sq_farR <;> assumption

/-- `measurable_a2RepD0R`, as stated. -/
example {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) {f : R3 → ℂ} (hf : Measurable f) : Measurable (a2RepD0R hR0 hR1 f) := by
  apply measurable_a2RepD0R <;> assumption

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA2RepDataR3D.stepZeroRep_a2R' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stepZeroRep_a2R

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA2RepDataR3D.a2Sq_farR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms a2Sq_farR

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA2RepDataR3D.measurable_a2RepD0R' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_a2RepD0R

