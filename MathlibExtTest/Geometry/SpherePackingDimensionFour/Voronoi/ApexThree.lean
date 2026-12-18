/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Voronoi.ApexThree

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Voronoi.ApexThree`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Voronoi.measure_union_halfspaces'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.measure_union_halfspaces

/--
info:
'D4Packing.Voronoi.measureReal_union_halfspaces'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.measureReal_union_halfspaces

/--
info:
'D4Packing.Voronoi.dirCone_halfspace'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.dirCone_halfspace

/--
info:
'D4Packing.Voronoi.convex_halfspace'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.convex_halfspace

/--
info:
'D4Packing.Voronoi.isApexDir_neg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.isApexDir_neg

/--
info:
'D4Packing.Voronoi.flag_halfspace'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.flag_halfspace

/--
info:
'D4Packing.Voronoi.apexDir_eq_or_neg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.apexDir_eq_or_neg

/--
info:
'D4Packing.Voronoi.exists_line_equiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.exists_line_equiv
