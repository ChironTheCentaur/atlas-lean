/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.KroneckerPack

open SpherePackingDimensionFour.Capture.KPack

-- A small packing reads back its signed digits.
example : digZ 4 0 13 = 5 := by decide
example : digZ 4 1 (16 * 3 + 13) = -5 := by decide

/--
info: 'SpherePackingDimensionFour.Capture.KPack.offs_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.KPack.offs_eq

/--
info: 'SpherePackingDimensionFour.Capture.KPack.sum_digits_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.KPack.sum_digits_lt

/--
info: 'SpherePackingDimensionFour.Capture.KPack.digN_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.KPack.digN_sum

/--
info: 'SpherePackingDimensionFour.Capture.KPack.eq_sum_digN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.KPack.eq_sum_digN

/--
info: 'SpherePackingDimensionFour.Capture.KPack.digZ_pack' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.KPack.digZ_pack
