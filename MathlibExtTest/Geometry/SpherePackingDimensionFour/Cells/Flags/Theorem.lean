/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Cells.Flags.Theorem

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Cells.Flags.Theorem`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.CellBounds.Lm2'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CellBounds.Lm2

/--
info:
'D4Packing.CellBounds.Lm_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CellBounds.Lm_one

/--
info:
'D4Packing.CellBounds.Fabcd_111'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CellBounds.Fabcd_111

/--
info:
'D4Packing.CellBounds.Fabcd_11'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CellBounds.Fabcd_11

/--
info:
'D4Packing.CellBounds.Fabcd_1'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CellBounds.Fabcd_1

/--
info:
'D4Packing.CellBounds.s_eq_x'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CellBounds.s_eq_x

/--
info:
'D4Packing.CellBounds.s_eq_x2'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CellBounds.s_eq_x2

/--
info:
'D4Packing.CellBounds.thm_flags'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CellBounds.thm_flags
