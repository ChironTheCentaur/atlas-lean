/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Voronoi.ThetaGeo

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Voronoi.ThetaGeo`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Voronoi.norm_sq_comb'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.norm_sq_comb

/--
info:
'D4Packing.Voronoi.mem_face_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.mem_face_iff

/--
info:
'D4Packing.Voronoi.finrank_perpSp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.finrank_perpSp

/--
info:
'D4Packing.Voronoi.orthonormal_fvec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.orthonormal_fvec

/--
info:
'D4Packing.Voronoi.measurePreserving_Ψ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.measurePreserving_Ψ

/--
info:
'D4Packing.Voronoi.Ψ_coe'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.Ψ_coe

/--
info:
'D4Packing.Voronoi.norm_Ψ_sq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.norm_Ψ_sq

/--
info:
'D4Packing.Voronoi.comb_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.comb_eq_zero

/--
info:
'D4Packing.Voronoi.coord_unique'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.coord_unique

/--
info:
'D4Packing.Voronoi.mem_cone_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.mem_cone_iff

/--
info:
'D4Packing.Voronoi.sq_phi3'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.sq_phi3

/--
info:
'D4Packing.Voronoi.preimage_cone'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.preimage_cone

/--
info:
'D4Packing.Voronoi.volume_coneSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.volume_coneSet

/--
info:
'D4Packing.Voronoi.volume_ball_perp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.volume_ball_perp

/--
info:
'D4Packing.Voronoi.Etri_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.Etri_nonneg

/--
info:
'D4Packing.Voronoi.dirFracPerp_faceF'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.dirFracPerp_faceF
