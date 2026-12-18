/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Voronoi.OmegaFlag

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Voronoi.OmegaFlag`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Voronoi.flagData_flag'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.flagData_flag

/--
info:
'D4Packing.Voronoi.flag_eq_flagS'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.flag_eq_flagS

/--
info:
'D4Packing.Voronoi.dirFrac_flag'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.dirFrac_flag

/--
info:
'D4Packing.Voronoi.lem_flag_five'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Voronoi.lem_flag_five
