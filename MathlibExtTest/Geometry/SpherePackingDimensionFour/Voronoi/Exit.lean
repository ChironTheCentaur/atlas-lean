/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Voronoi.Exit

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Voronoi.Exit`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Voronoi.sq_sub_line'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.sq_sub_line

/--
info:
'D4Packing.Voronoi.line_mem_of_convex'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.line_mem_of_convex

/--
info:
'D4Packing.Voronoi.exists_exit'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.exists_exit

/--
info:
'D4Packing.Voronoi.walk_core'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.walk_core
