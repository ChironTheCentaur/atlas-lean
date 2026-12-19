/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Voronoi.SumLocal

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Voronoi.SumLocal`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Voronoi.two_sqrt_two_lt_four'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.two_sqrt_two_lt_four

/--
info:
'D4Packing.Voronoi.dist_lt_two_sqrt_two'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.dist_lt_two_sqrt_two

/--
info:
'D4Packing.Voronoi.ord_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.ord_mem

/--
info:
'D4Packing.Voronoi.finite_Ord'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.finite_Ord

/--
info:
'D4Packing.Voronoi.ord_lt_five'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.ord_lt_five

/--
info:
'D4Packing.Voronoi.finite_OrdAll'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.finite_OrdAll

/--
info:
'D4Packing.Voronoi.sI_one_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.sI_one_eq

/--
info:
'D4Packing.Voronoi.two_sqrt_sI_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.two_sqrt_sI_one

/--
info:
'D4Packing.Voronoi.sI_one_pos'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.sI_one_pos

/--
info:
'D4Packing.Voronoi.k_ge_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.k_ge_one

/--
info:
'D4Packing.Voronoi.piece_formulas'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.piece_formulas

/--
info:
'D4Packing.Voronoi.volume_Zcell_ge'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.volume_Zcell_ge

/--
info:
'D4Packing.Voronoi.wcount_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.wcount_eq

/--
info:
'D4Packing.Voronoi.flag_identity'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.flag_identity

/--
info:
'D4Packing.Voronoi.local_ineq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.local_ineq
