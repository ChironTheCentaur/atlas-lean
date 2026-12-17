/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Voronoi.ThetaFlag

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Voronoi.ThetaFlag`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Voronoi.norm_edge_pos'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.norm_edge_pos

/--
info:
'D4Packing.Voronoi.faceData_flag'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.faceData_flag

/--
info:
'D4Packing.Voronoi.flagFace_eq_faceF'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.flagFace_eq_faceF

/--
info:
'D4Packing.Voronoi.dirFracPerp_flagFace'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.dirFracPerp_flagFace
