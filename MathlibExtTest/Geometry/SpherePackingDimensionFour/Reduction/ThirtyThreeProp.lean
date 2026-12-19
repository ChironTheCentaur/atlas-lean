/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.ThirtyThreeProp

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.ThirtyThreeProp`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Reduction.Config.of_finset_half'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Reduction.Config.of_finset_half

/--
info:
'D4Packing.Reduction.radial33'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Reduction.radial33

/--
info:
'D4Packing.Reduction.g_lower'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Reduction.g_lower

/--
info:
'D4Packing.Reduction.prop_33_of'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Reduction.prop_33_of

/--
info:
'D4Packing.Reduction.prop_33'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Reduction.prop_33
