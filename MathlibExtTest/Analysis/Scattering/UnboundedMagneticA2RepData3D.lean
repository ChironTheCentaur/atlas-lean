/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticA2RepData3D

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

/-! Statement freeze and axiom audit for UnboundedMagneticA2RepData3D. -/

/-- `stepZeroRep_a2`, as stated. -/
example {r t : ℝ} (hr : 3 / 2 < r) (hr3 : r < 3) (ht : 0 < t)
    (htr : t < 2 - 3 / r) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {P₁ P₂ : MagPot}, Measurable (a2Sq P₁ P₂) →
      MemLp (a2Sq P₁ P₂) (ENNReal.ofReal r) volume →
      (∀ x, x ∉ closedBall (0 : R3) (1 / 2) → a2Sq P₁ P₂ x = 0) →
      Integrable (a2Sq P₁ P₂) → Integrable (fun x => P₁.g0 x - P₂.g0 x) →
      (∀ j, Integrable (fun x => P₁.g j x - P₂.g j x)) →
      Measurable (fun x => P₁.g0 x - P₂.g0 x) →
      (∀ j, Measurable (fun x => P₁.g j x - P₂.g j x)) →
      StepZeroRep P₁ P₂ (repD0 P₁ P₂) (repD P₁ P₂) ∧
      slobNorm t (repD0 P₁ P₂) ≤ C * eLpNorm (a2Sq P₁ P₂) (ENNReal.ofReal r) volume +
        slobNorm t (fun x => P₁.g0 x - P₂.g0 x) ∧
      ∀ j, slobNorm t (repD P₁ P₂ j) ≤ slobNorm t (fun x => P₁.g j x - P₂.g j x) +
        C * eLpNorm (a2Sq P₁ P₂) (ENNReal.ofReal r) volume := by
  apply stepZeroRep_a2 <;> assumption

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA2RepData3D.stepZeroRep_a2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stepZeroRep_a2

