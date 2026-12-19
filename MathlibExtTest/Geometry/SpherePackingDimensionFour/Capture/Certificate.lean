/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.Certificate

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Capture.Certificate`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Capture.s2_const'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.s2_const

/--
info:
'D4Packing.Capture.s3_const'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.s3_const

/--
info:
'D4Packing.Capture.s4_const'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.s4_const

/--
info:
'D4Packing.Capture.sum_all_inner'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.sum_all_inner

/--
info:
'D4Packing.Capture.slice_of_check'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.slice_of_check

/--
info:
'D4Packing.Capture.prop_slices_vcert_of_checks'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.prop_slices_vcert_of_checks
