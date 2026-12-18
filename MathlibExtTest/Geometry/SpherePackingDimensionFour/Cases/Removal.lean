/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Removal

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Removal`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Cases.removal_core'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Cases.removal_core

/--
info:
'D4Packing.Cases.lem_removal'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Cases.lem_removal
