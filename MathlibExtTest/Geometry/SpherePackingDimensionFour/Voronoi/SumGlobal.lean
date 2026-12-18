/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Voronoi.SumGlobal

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Voronoi.SumGlobal`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Voronoi.ordP_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.ordP_mem

/--
info:
'D4Packing.Voronoi.finite_OrdP'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.finite_OrdP

/--
info:
'D4Packing.Voronoi.heq_ord'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.heq_ord

/--
info:
'D4Packing.Voronoi.ordPMap_bijective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.ordPMap_bijective

/--
info:
'D4Packing.Voronoi.isEmpty_Ord'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.isEmpty_Ord

/--
info:
'D4Packing.Voronoi.sum_P_tsum_OrdAll'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.sum_P_tsum_OrdAll

/--
info:
'D4Packing.Voronoi.mem_iff_add_lattice'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.mem_iff_add_lattice

/--
info:
'D4Packing.Voronoi.sum_comp_perm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.sum_comp_perm

/--
info:
'D4Packing.Voronoi.tsum_OrdP_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.tsum_OrdP_nonneg

/--
info:
'D4Packing.Voronoi.summation'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.summation

/--
info:
'D4Packing.Voronoi.summation_stated'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.summation_stated
