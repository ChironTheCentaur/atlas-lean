/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Counts.Equality

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Counts.Equality`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.PackingBounds.count_support_sum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PackingBounds.count_support_sum

/--
info:
'D4Packing.PackingBounds.count_finset_ge_24_rigid'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PackingBounds.count_finset_ge_24_rigid

/--
info:
'D4Packing.PackingBounds.count_ge_24_rigid'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PackingBounds.count_ge_24_rigid

/--
info:
'D4Packing.PackingBounds.count_eq_24_of_contacts'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PackingBounds.count_eq_24_of_contacts
