/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Voronoi.FlagGeom

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Voronoi.FlagGeom`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Voronoi.pre_self'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.pre_self

/--
info:
'D4Packing.Voronoi.qI_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.qI_zero

/--
info:
'D4Packing.Voronoi.sI_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.sI_zero

/--
info:
'D4Packing.Voronoi.isApexPt_apex'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.isApexPt_apex

/--
info:
'D4Packing.Voronoi.sq_dist_qI'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.sq_dist_qI

/--
info:
'D4Packing.Voronoi.qI_mem_affineSpan'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.qI_mem_affineSpan

/--
info:
'D4Packing.Voronoi.sq_norm_edge'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.sq_norm_edge

/--
info:
'D4Packing.Voronoi.norm_edge'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.norm_edge

/--
info:
'D4Packing.Voronoi.inner_edge_edge'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.inner_edge_edge

/--
info:
'D4Packing.Voronoi.volume_flag'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.volume_flag

/--
info:
'D4Packing.Voronoi.volume_real_flag'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.volume_real_flag
