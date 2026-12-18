/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Voronoi.FlagFourSites

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Voronoi.FlagFourSites`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Voronoi.dirCone_union'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.dirCone_union

/--
info:
'D4Packing.Voronoi.coneSet_union'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.coneSet_union

/--
info:
'D4Packing.Voronoi.isCompact_flag'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.isCompact_flag

/--
info:
'D4Packing.Voronoi.isCompact_flagFace'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.isCompact_flagFace

/--
info:
'D4Packing.Voronoi.measurableSet_dirCone_flag'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.measurableSet_dirCone_flag

/--
info:
'D4Packing.Voronoi.measurableSet_coneSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.measurableSet_coneSet

/--
info:
'D4Packing.Voronoi.inner_qI_apexDir'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.inner_qI_apexDir

/--
info:
'D4Packing.Voronoi.finrank_perp_three'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.finrank_perp_three

/--
info:
'D4Packing.Voronoi.apexMeas_three'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.apexMeas_three

/--
info:
'D4Packing.Voronoi.lem_flag_four'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.lem_flag_four
