/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Voronoi.Partition

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Voronoi.Partition`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Voronoi.periodicSet_isAddFundamentalDomain_voronoi'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.periodicSet_isAddFundamentalDomain_voronoi

/--
info:
'D4Packing.Voronoi.periodicSet_sum_volume_voronoiCell'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.periodicSet_sum_volume_voronoiCell

/--
info:
'D4Packing.Voronoi.periodicSet_volume_voronoiCell_ne_top'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.periodicSet_volume_voronoiCell_ne_top

/--
info:
'D4Packing.Voronoi.periodicSet_sum_volume_real_voronoiCell'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.periodicSet_sum_volume_real_voronoiCell
