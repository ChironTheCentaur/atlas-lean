/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.MidRangeCoeffs

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Capture.MidRangeCoeffs`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Capture.Files.inner_FB_Om'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.inner_FB_Om

/--
info:
'D4Packing.Capture.Files.statB_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.statB_mulVec

/--
info:
'D4Packing.Capture.Files.elimB_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.elimB_eq

/--
info:
'D4Packing.Capture.Files.pow2neg_nn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.pow2neg_nn

/--
info:
'D4Packing.Capture.Files.edgesB_adj'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.edgesB_adj

/--
info:
'D4Packing.Capture.Files.checkB_of_coeff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.checkB_of_coeff
