/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Voronoi.Inner

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Voronoi.Inner`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Voronoi.peel'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.peel

/--
info:
'D4Packing.Voronoi.mem_of_convex_step'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.mem_of_convex_step

/--
info:
'D4Packing.Voronoi.sq_norm_step_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.sq_norm_step_le

/--
info:
'D4Packing.Voronoi.flag_peel'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.flag_peel

/--
info:
'D4Packing.Voronoi.qI_mem_cell'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.qI_mem_cell

/--
info:
'D4Packing.Voronoi.sI_le_two'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.sI_le_two

/--
info:
'D4Packing.Voronoi.sI_lt_two'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.sI_lt_two

/--
info:
'D4Packing.Voronoi.sq_qI_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.sq_qI_sub

/--
info:
'D4Packing.Voronoi.walk_cell'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.walk_cell

/--
info:
'D4Packing.Voronoi.walk_le2'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.walk_le2

/--
info:
'D4Packing.Voronoi.walk_apex'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.walk_apex

/--
info:
'D4Packing.Voronoi.cert_of_inner'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.cert_of_inner
