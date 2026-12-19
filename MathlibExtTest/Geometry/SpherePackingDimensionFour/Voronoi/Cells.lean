/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Voronoi.Cells

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Voronoi.Cells`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Voronoi.mem_voronoiCell'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.mem_voronoiCell

/--
info:
'D4Packing.Voronoi.self_mem_voronoiCell'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.self_mem_voronoiCell

/--
info:
'D4Packing.Voronoi.isClosed_voronoiCell'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.isClosed_voronoiCell

/--
info:
'D4Packing.Voronoi.voronoiCell_inter_subset'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.voronoiCell_inter_subset

/--
info:
'D4Packing.Voronoi.finite_inter_closedBall_of_sep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.finite_inter_closedBall_of_sep

/--
info:
'D4Packing.Voronoi.exists_mem_voronoiCell'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.exists_mem_voronoiCell

/--
info:
'D4Packing.Voronoi.add_mem_voronoiCell'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.add_mem_voronoiCell

/--
info:
'D4Packing.Voronoi.measure_bisector'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.measure_bisector

/--
info:
'D4Packing.Voronoi.aedisjoint_voronoiCell'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.aedisjoint_voronoiCell

/--
info:
'D4Packing.Voronoi.isAddFundamentalDomain_voronoi'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.isAddFundamentalDomain_voronoi

/--
info:
'D4Packing.Voronoi.sum_measure_voronoiCell'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.sum_measure_voronoiCell

/--
info:
'D4Packing.Voronoi.sum_measure_voronoiCell_eq_covolume'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.sum_measure_voronoiCell_eq_covolume
