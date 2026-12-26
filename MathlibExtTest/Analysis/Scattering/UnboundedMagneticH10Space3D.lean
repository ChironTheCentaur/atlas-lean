/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticH10Space3D

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

local notation "R3" => EuclideanSpace ℝ (Fin 3)

open MeasureTheory Metric Filter Topology
open scoped ENNReal NNReal ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothTests3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticH10Sobolev3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticH10Space3D

/-! Statement freeze and axiom audit for UnboundedMagneticH10Space3D. -/

/-- `exists_hSpace_of_isH10B`, as stated. -/
example {w : E3 → ℂ} {G : Fin 3 → E3 → ℂ} (h : IsH10B w G) :
    ∃ U : hSpace, (fun x => cptL 0 ((U : VS) x)) =ᵐ[volume] w ∧
      ∀ j, (fun x => cptL j.succ ((U : VS) x)) =ᵐ[volume] G j := by
  apply exists_hSpace_of_isH10B <;> assumption

/-- `isH10B_of_mem`, as stated. -/
example (U : hSpace) : IsH10B (wOf U) (GOf U) := by
  apply isH10B_of_mem <;> assumption

/-- `norm_sq_eq_sum`, as stated. -/
example (U : hSpace) :
    ‖U‖ ^ 2 = (∫ x, ‖wOf U x‖ ^ 2) + ∑ j, ∫ x, ‖GOf U j x‖ ^ 2 := by
  apply norm_sq_eq_sum <;> assumption

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticH10Space3D.exists_hSpace_of_isH10B' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_hSpace_of_isH10B

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticH10Space3D.isH10B_of_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isH10B_of_mem

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticH10Space3D.norm_sq_eq_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sq_eq_sum

