/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import WantedExt.Geometry.SpherePackingDimensionFourJaswal.ContactPropagation.Packing

/-! Axiom audit of
`WantedExt.Geometry.SpherePackingDimensionFourJaswal.ContactPropagation.Packing`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.PackingBounds.packing_of_frames'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PackingBounds.packing_of_frames

/--
info:
'D4Packing.PackingBounds.contacts_of_translate'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PackingBounds.contacts_of_translate

/--
info:
'D4Packing.PackingBounds.frames_of_packing'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PackingBounds.frames_of_packing
