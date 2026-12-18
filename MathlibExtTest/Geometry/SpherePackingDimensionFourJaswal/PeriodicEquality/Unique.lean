/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import WantedExt.Geometry.SpherePackingDimensionFourJaswal.PeriodicEquality.Unique

/-! Axiom audit of
`WantedExt.Geometry.SpherePackingDimensionFourJaswal.PeriodicEquality.Unique`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.PeriodicEquality.thm_unique'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PeriodicEquality.thm_unique

/--
info:
'D4Packing.PeriodicEquality.thm_unique_of_volume_count'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PeriodicEquality.thm_unique_of_volume_count
