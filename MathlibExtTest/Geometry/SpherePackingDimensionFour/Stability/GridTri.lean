/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.GridTri

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Stability.GridTri`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Bridge.hP_eval'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.hP_eval

/--
info:
'D4Packing.Bridge.Uk_eq_eval'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.Uk_eq_eval

/--
info:
'D4Packing.Bridge.mixP_eval'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.mixP_eval

/--
info:
'D4Packing.Bridge.qCell_le_sq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.qCell_le_sq

/--
info:
'D4Packing.Bridge.qCell_le_D'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.qCell_le_D

/--
info:
'D4Packing.Bridge.compat_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.compat_sound

/--
info:
'D4Packing.Bridge.cell_x'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.cell_x

/--
info:
'D4Packing.Bridge.cell_p'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.cell_p

/--
info:
'D4Packing.Bridge.tri_grid_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.tri_grid_sound
