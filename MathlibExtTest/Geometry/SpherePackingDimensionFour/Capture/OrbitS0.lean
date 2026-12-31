/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.OrbitS0

@[expose] public section

/-!
# Tests for `Capture.OrbitS0`

Axiom audit of `MathlibExt.Geometry.SpherePackingDimensionFour.Capture.OrbitS0`: each proved
declaration uses only (a subset of) `propext`, `Classical.choice` and `Quot.sound`.
-/

/--
info:
'D4Packing.Capture.Files.reyn_route'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.reyn_route

/--
info:
'D4Packing.Capture.Files.sq_eq_C4'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.sq_eq_C4

/--
info:
'D4Packing.Capture.Files.coefF_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.coefF_eq

/--
info:
'D4Packing.Capture.Files.sum_C4_eq_list'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.sum_C4_eq_list

/--
info:
'D4Packing.Capture.Files.lane_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.lane_eq

/--
info:
'D4Packing.Capture.Files.gok_spec'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.gok_spec

/--
info:
'D4Packing.Capture.Files.minK_spec'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.minK_spec

/--
info:
'D4Packing.Capture.Files.routeK_spec'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.routeK_spec

/--
info:
'D4Packing.Capture.Files.entOK_spec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.entOK_spec

/--
info:
'D4Packing.Capture.Files.reyn_sqS'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.reyn_sqS

/--
info:
'D4Packing.Capture.Files.pieceOK_append'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.pieceOK_append

/--
info:
'D4Packing.Capture.Files.gokZ_append'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.gokZ_append

/--
info:
'D4Packing.Capture.Files.leavesK_spec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.leavesK_spec

/--
info:
'D4Packing.Capture.Files.reyn_sqS_of'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.reyn_sqS_of
