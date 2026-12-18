/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.ThreePointEngine.Radial.Level

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.ThreePointEngine.Radial.Level`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Radial.sum_range_succ_eq_Icc'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.sum_range_succ_eq_Icc

/--
info:
'D4Packing.Radial.sum_bstar'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.sum_bstar

/--
info:
'D4Packing.Radial.sep_mono'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.sep_mono

/--
info:
'D4Packing.Radial.level_excl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.level_excl

/--
info:
'D4Packing.Radial.prop_level'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.prop_level
