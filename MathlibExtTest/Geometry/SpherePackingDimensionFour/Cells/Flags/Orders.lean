/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Cells.Flags.Orders

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Cells.Flags.Orders`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.CellBounds.face_s_unique'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CellBounds.face_s_unique

/--
info:
'D4Packing.CellBounds.sOf_spec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CellBounds.sOf_spec

/--
info:
'D4Packing.CellBounds.xval_lt_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CellBounds.xval_lt_one

/--
info:
'D4Packing.CellBounds.delFacts'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CellBounds.delFacts

/--
info:
'D4Packing.CellBounds.bound3'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CellBounds.bound3

/--
info:
'D4Packing.CellBounds.bound4'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CellBounds.bound4

/--
info:
'D4Packing.CellBounds.prop_scalar'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CellBounds.prop_scalar
