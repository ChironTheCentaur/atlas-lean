/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Counts.ContactCriterion

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Counts.ContactCriterion`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.PackingBounds.Wcount_eq_displacement_sum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PackingBounds.Wcount_eq_displacement_sum

/--
info:
'D4Packing.PackingBounds.contact_displacement_bijOn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PackingBounds.contact_displacement_bijOn

/--
info:
'D4Packing.PackingBounds.Wcount_eq_24_rigid'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PackingBounds.Wcount_eq_24_rigid

/--
info:
'D4Packing.PackingBounds.Wcount_eq_24_contacts'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PackingBounds.Wcount_eq_24_contacts
