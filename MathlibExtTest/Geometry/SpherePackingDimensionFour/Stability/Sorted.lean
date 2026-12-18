/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.Sorted

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Stability.Sorted`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Bridge.Pairing.p_lt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.Pairing.p_lt

/--
info:
'D4Packing.Bridge.Pairing.not_strong'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.Pairing.not_strong

/--
info:
'D4Packing.Bridge.pair_decomp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.pair_decomp

/--
info:
'D4Packing.Bridge.sigma_eq_sum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.sigma_eq_sum

/--
info:
'D4Packing.Bridge.exists_sorted_pairing'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.exists_sorted_pairing

/--
info:
'D4Packing.Bridge.sum_lt_const'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.sum_lt_const

/--
info:
'D4Packing.Bridge.itemB_bound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.itemB_bound
