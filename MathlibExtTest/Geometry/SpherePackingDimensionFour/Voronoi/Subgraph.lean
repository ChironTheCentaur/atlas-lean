/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Voronoi.Subgraph

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Voronoi.Subgraph`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Voronoi.exists_frame_equiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.exists_frame_equiv

/--
info:
'D4Packing.Voronoi.volume_of_profile''
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.volume_of_profile'

/--
info:
'D4Packing.Voronoi.lintegral_Icc_id'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.lintegral_Icc_id

/--
info:
'D4Packing.Voronoi.lintegral_slice_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.lintegral_slice_eq

/--
info:
'D4Packing.Voronoi.measurePreserving_e22'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.measurePreserving_e22

/--
info:
'D4Packing.Voronoi.lintegral_subgraph2'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.lintegral_subgraph2

/--
info:
'D4Packing.Voronoi.lintegral_subgraph1'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.lintegral_subgraph1
