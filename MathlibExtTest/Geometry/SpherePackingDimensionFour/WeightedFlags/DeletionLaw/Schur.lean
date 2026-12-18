/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.DeletionLaw.Schur

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.DeletionLaw.Schur`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.CellBounds.DeletionLaw.z_cramer'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CellBounds.DeletionLaw.z_cramer

/--
info:
'D4Packing.CellBounds.DeletionLaw.det_updateCol_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CellBounds.DeletionLaw.det_updateCol_one

/--
info:
'D4Packing.CellBounds.DeletionLaw.z_det'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CellBounds.DeletionLaw.z_det

/--
info:
'D4Packing.CellBounds.DeletionLaw.N_diff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CellBounds.DeletionLaw.N_diff

/--
info:
'D4Packing.CellBounds.DeletionLaw.step_sq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CellBounds.DeletionLaw.step_sq
