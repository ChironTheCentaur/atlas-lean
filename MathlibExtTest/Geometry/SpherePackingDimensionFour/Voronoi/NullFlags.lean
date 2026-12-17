/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Voronoi.NullFlags

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Voronoi.NullFlags`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Voronoi.hypNormal_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.hypNormal_eq

/--
info:
'D4Packing.Voronoi.exists_apexPt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.exists_apexPt

/--
info:
'D4Packing.Voronoi.cone_inv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.cone_inv

/--
info:
'D4Packing.Voronoi.mem_coneK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.mem_coneK

/--
info:
'D4Packing.Voronoi.volume_Nset'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.volume_Nset

/--
info:
'D4Packing.Voronoi.inner_or_null'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.inner_or_null

/--
info:
'D4Packing.Voronoi.piece_inner_or_null'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.piece_inner_or_null

/--
info:
'D4Packing.Voronoi.volume_Nset_ord'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.volume_Nset_ord

/--
info:
'D4Packing.Voronoi.volume_piece_inter_piece'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.volume_piece_inter_piece

/--
info:
'D4Packing.Voronoi.volume_Uset_inter_piece'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.volume_Uset_inter_piece
