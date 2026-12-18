/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Voronoi.OmegaInt

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Voronoi.OmegaInt`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Voronoi.Kq_pos'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.Kq_pos

/--
info:
'D4Packing.Voronoi.measurableSet_Bset'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.measurableSet_Bset

/--
info:
'D4Packing.Voronoi.measurableSet_Rset'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.measurableSet_Rset

/--
info:
'D4Packing.Voronoi.measurePreserving_e4m'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.measurePreserving_e4m

/--
info:
'D4Packing.Voronoi.lintegral_radial4'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.lintegral_radial4

/--
info:
'D4Packing.Voronoi.Etri_const_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.Etri_const_mul

/--
info:
'D4Packing.Voronoi.lintegral_tri'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.lintegral_tri

/--
info:
'D4Packing.Voronoi.lintegral_Bset'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.lintegral_Bset
