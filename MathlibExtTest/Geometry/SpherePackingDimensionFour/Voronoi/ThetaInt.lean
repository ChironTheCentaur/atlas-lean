/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Voronoi.ThetaInt

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Voronoi.ThetaInt`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Voronoi.Tq_pos'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.Tq_pos

/--
info:
'D4Packing.Voronoi.continuous_Tq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.continuous_Tq

/--
info:
'D4Packing.Voronoi.measurableSet_Sset'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.measurableSet_Sset

/--
info:
'D4Packing.Voronoi.measurableSet_Aset'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.measurableSet_Aset

/--
info:
'D4Packing.Voronoi.measurePreserving_e3'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.measurePreserving_e3

/--
info:
'D4Packing.Voronoi.lintegral_radial'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.lintegral_radial

/--
info:
'D4Packing.Voronoi.slice_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.slice_eq

/--
info:
'D4Packing.Voronoi.lintegral_Aset'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.lintegral_Aset
