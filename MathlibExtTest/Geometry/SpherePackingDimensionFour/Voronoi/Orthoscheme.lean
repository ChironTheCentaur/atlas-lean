/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Voronoi.Orthoscheme

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Voronoi.Orthoscheme`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Voronoi.convex_orderSimplex'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.convex_orderSimplex

/--
info:
'D4Packing.Voronoi.convexHull_path'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.convexHull_path

/--
info:
'D4Packing.Voronoi.edgeMap_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.edgeMap_apply

/--
info:
'D4Packing.Voronoi.volume_simplex'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.volume_simplex

/--
info:
'D4Packing.Voronoi.abs_det_edgeMap_of_orthogonal'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.abs_det_edgeMap_of_orthogonal

/--
info:
'D4Packing.Voronoi.volume_orthoscheme'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.volume_orthoscheme
