/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.DeletionLaw.Small

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.DeletionLaw.Small`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.CellBounds.DeletionLaw.indep_of_sphere'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CellBounds.DeletionLaw.indep_of_sphere

/--
info:
'D4Packing.CellBounds.DeletionLaw.face_of_smallSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CellBounds.DeletionLaw.face_of_smallSet
