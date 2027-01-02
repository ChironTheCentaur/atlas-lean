/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.OrbitCheckY

@[expose] public section

/-!
# Tests for `Capture.OrbitCheckY`

Axiom audit of `MathlibExt.Geometry.SpherePackingDimensionFour.Capture.OrbitCheckY`: each proved
declaration uses only `propext`, `Classical.choice` and `Quot.sound`.
-/

/--
info:
'D4Packing.Capture.Files.evalRho'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.evalRho

/--
info:
'D4Packing.Capture.Files.sq_le_sumSq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.sq_le_sumSq

/--
info:
'D4Packing.Capture.Files.abs_le_sqrt_sumSq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.abs_le_sqrt_sumSq

/--
info:
'D4Packing.Capture.Files.abs_evalM_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.abs_evalM_le

/--
info:
'D4Packing.Capture.Files.pow_le_one_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.pow_le_one_add

/--
info:
'D4Packing.Capture.Files.abs_evalM_le_poly'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.abs_evalM_le_poly

/--
info:
'D4Packing.Capture.Files.l1_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.l1_nonneg

/--
info:
'D4Packing.Capture.Files.abs_evalRho_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.abs_evalRho_le

/--
info:
'D4Packing.Capture.Files.cI_eq_finProd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.cI_eq_finProd

/--
info:
'D4Packing.Capture.Files.sumSq_Yq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.sumSq_Yq

/--
info:
'D4Packing.Capture.Files.sumSq_famW'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.sumSq_famW

/--
info:
'D4Packing.Capture.Files.checkB_of_orbitY'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.checkB_of_orbitY

/--
info:
'D4Packing.Capture.Files.capB_orbitY_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.capB_orbitY_sound

/--
info:
'D4Packing.Capture.Files.prop_capture_of_orbitY'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.prop_capture_of_orbitY
