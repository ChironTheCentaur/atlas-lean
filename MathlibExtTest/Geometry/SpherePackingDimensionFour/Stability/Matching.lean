/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.Matching

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Stability.Matching`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Bridge.Strong.symm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.Strong.symm

/--
info:
'D4Packing.Bridge.Strong.ne'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.Strong.ne

/--
info:
'D4Packing.Bridge.inner_gt_of_two_strong'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.inner_gt_of_two_strong

/--
info:
'D4Packing.Bridge.strong_unique'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.strong_unique
