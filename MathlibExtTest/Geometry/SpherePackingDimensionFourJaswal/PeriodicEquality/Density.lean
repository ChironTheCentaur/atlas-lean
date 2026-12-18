/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import WantedExt.Geometry.SpherePackingDimensionFourJaswal.PeriodicEquality.Density

/-! Axiom audit of
`WantedExt.Geometry.SpherePackingDimensionFourJaswal.PeriodicEquality.Density`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.PeriodicEquality.period_volume_pos'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PeriodicEquality.period_volume_pos

/--
info:
'D4Packing.PeriodicEquality.period_pair_injective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PeriodicEquality.period_pair_injective

/--
info:
'D4Packing.PeriodicEquality.translatedBalls_volume'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PeriodicEquality.translatedBalls_volume

/--
info:
'D4Packing.PeriodicEquality.translatedBalls_bounds'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PeriodicEquality.translatedBalls_bounds

/--
info:
'D4Packing.PeriodicEquality.periodic_density_limit'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PeriodicEquality.periodic_density_limit

/--
info:
'D4Packing.PeriodicEquality.period_volume_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PeriodicEquality.period_volume_eq
