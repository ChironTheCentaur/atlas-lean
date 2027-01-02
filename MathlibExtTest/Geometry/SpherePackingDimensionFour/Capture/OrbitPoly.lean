/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.OrbitPoly

@[expose] public section

/-!
# Tests for `Capture.OrbitPoly`

Axiom audit of `MathlibExt.Geometry.SpherePackingDimensionFour.Capture.OrbitPoly`: each proved
declaration uses only `propext`, `Classical.choice` and `Quot.sound`. Then a toy routing: the
swap with one sign change on two coordinates sends the monomial `y₀² y₁` to `y₁² y₀` (the two
signs cancel), and the routing condition is decided (and fails for a wrong representative).
-/

/--
info:
'D4Packing.Capture.OrbitSum.evalM_nil'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.OrbitSum.evalM_nil

/--
info:
'D4Packing.Capture.OrbitSum.evalM_cons'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.OrbitSum.evalM_cons

/--
info:
'D4Packing.Capture.OrbitSum.evalM_append'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.OrbitSum.evalM_append

/--
info:
'D4Packing.Capture.OrbitSum.evalM_perm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.OrbitSum.evalM_perm

/--
info:
'D4Packing.Capture.OrbitSum.SPerm.evalM_act'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.OrbitSum.SPerm.evalM_act

/--
info:
'D4Packing.Capture.OrbitSum.SPerm.evalM_route'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.OrbitSum.SPerm.evalM_route

/--
info:
'D4Packing.Capture.Files.ri_cT'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.ri_cT

/--
info:
'D4Packing.Capture.Files.ri_cN'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.ri_cN

/--
info:
'D4Packing.Capture.Files.ci_cN'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.ci_cN

/--
info:
'D4Packing.Capture.Files.ci_cT_ne'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.ci_cT_ne

/--
info:
'D4Packing.Capture.Files.oF_orth'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.oF_orth

/--
info:
'D4Packing.Capture.Files.n_eq_Yq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.n_eq_Yq

/--
info:
'D4Packing.Capture.Files.tau_eq_Yq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.tau_eq_Yq

/--
info:
'D4Packing.Capture.Files.ri_cI'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.ri_cI

/--
info:
'D4Packing.Capture.Files.ci_cI'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.ci_cI

/--
info:
'D4Packing.Capture.Files.Yq_cI'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.Yq_cI

/--
info:
'D4Packing.Capture.Files.wI_complete'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.wI_complete

/--
info:
'D4Packing.Capture.Files.inner_WE_WE'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.inner_WE_WE

/--
info:
'D4Packing.Capture.Files.completeWE'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.completeWE

/--
info:
'D4Packing.Capture.Files.eB_eq_WE'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.eB_eq_WE

/--
info:
'D4Packing.Capture.Files.inner_expand'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.inner_expand

/--
info:
'D4Packing.Capture.Files.U_add_eB'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.U_add_eB

/--
info:
'D4Packing.Capture.Files.capB_eq_Yq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.capB_eq_Yq

/--
info:
'D4Packing.Capture.Files.norm_sq_eB_Yq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.norm_sq_eB_Yq

/--
info:
'D4Packing.Capture.Files.MB_eq_Yq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.MB_eq_Yq

/--
info:
'D4Packing.Capture.Files.tB_eq_Yq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.tB_eq_Yq

/--
info:
'D4Packing.Capture.Files.onV_iff_Yq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.onV_iff_Yq

/--
info:
'D4Packing.Capture.Files.inner_eB_Om'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.inner_eB_Om

/--
info:
'D4Packing.Capture.Files.statB_iff_Yq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.statB_iff_Yq

namespace MathlibExtTest.Geometry.SpherePackingDimensionFour.Capture.OrbitPoly

open D4Packing.Capture.OrbitSum

/-- The swap of two coordinates, negating the new first one. -/
def swapNeg : SPerm 2 := ⟨![1, 0], ![true, false]⟩

example : ((([0, 0, 1] : List (Fin 2)).map swapNeg.p)).Perm [0, 1, 1] := by decide

example : ¬ ((([0, 0, 1] : List (Fin 2)).map swapNeg.p)).Perm [0, 0, 1] := by decide

example (y : Fin 2 → ℝ) :
    evalM [0, 0, 1] (swapNeg.act y) = swapNeg.signM [0, 0, 1] * evalM [0, 1, 1] y :=
  SPerm.evalM_route swapNeg _ _ (by decide) y

example : swapNeg.signM [0, 0, 1] = 1 := by norm_num [SPerm.signM, swapNeg]

end MathlibExtTest.Geometry.SpherePackingDimensionFour.Capture.OrbitPoly
