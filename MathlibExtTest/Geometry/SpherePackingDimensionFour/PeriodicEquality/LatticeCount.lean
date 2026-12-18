/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.PeriodicEquality.LatticeCount

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.PeriodicEquality.LatticeCount`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.PeriodicEquality.latticeSlice_finite'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PeriodicEquality.latticeSlice_finite

/--
info:
'D4Packing.PeriodicEquality.mem_latticeSlice'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PeriodicEquality.mem_latticeSlice

/--
info:
'D4Packing.PeriodicEquality.latticeSlice_limit'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PeriodicEquality.latticeSlice_limit

/--
info:
'D4Packing.PeriodicEquality.shifted_latticeSlice_limit'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PeriodicEquality.shifted_latticeSlice_limit
