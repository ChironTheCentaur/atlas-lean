/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticExampleErr3D

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

local notation "R3" => EuclideanSpace ℝ (Fin 3)

open MeasureTheory Metric Filter Topology Set
open scoped ENNReal NNReal ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticH10Space3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExampleLM3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExampleErr3D

/-! Statement freeze and axiom audit for UnboundedMagneticExampleErr3D. -/

/-- `magDataErrLe_zero_of_small`, as stated. -/
example {P : MagPot} {a KP δ : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hP : IsSmallPot a P) (hKP : 0 ≤ KP)
    (hPo : ∀ U : hSpace, ∫ x, ‖wOf U x‖ ^ 2 ≤ KP * ∑ j, ∫ x, ‖GOf U j x‖ ^ 2)
    (hsmall : a * (1 + 7 * KP) ≤ 1 / 4) (hδ : a * errK KP ≤ δ) :
    MagDataErrLe magPotZero P δ := by
  apply magDataErrLe_zero_of_small (a := a) (KP := KP) <;> assumption

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticExampleErr3D.magDataErrLe_zero_of_small' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms magDataErrLe_zero_of_small

