/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import WantedExt.Geometry.SpherePackingDimensionFourJaswal.ContactPropagation.Geometry

/-! Axiom audit of
`WantedExt.Geometry.SpherePackingDimensionFourJaswal.ContactPropagation.Geometry`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.ContactPropagation.parity_round'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.ContactPropagation.parity_round

/--
info:
'D4Packing.ContactPropagation.d4_cover'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.ContactPropagation.d4_cover

/--
info:
'D4Packing.ContactPropagation.orient'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.ContactPropagation.orient
