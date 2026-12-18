/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Voronoi.SitesInt

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Voronoi.SitesInt`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Voronoi.lintegral_pow_Icc'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.lintegral_pow_Icc

/--
info:
'D4Packing.Voronoi.lintegral_pow_Ioc'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.lintegral_pow_Ioc

/--
info:
'D4Packing.Voronoi.measurableSet_PX1'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.measurableSet_PX1

/--
info:
'D4Packing.Voronoi.measurableSet_PX2'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.measurableSet_PX2

/--
info:
'D4Packing.Voronoi.lintegral_PX1'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.lintegral_PX1

/--
info:
'D4Packing.Voronoi.lintegral_PX2'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.lintegral_PX2
