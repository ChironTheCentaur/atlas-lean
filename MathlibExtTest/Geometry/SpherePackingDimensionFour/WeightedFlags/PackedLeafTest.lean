/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.PackedLeafTest

namespace MathlibExtTest.Geometry.SpherePackingDimensionFour.WeightedFlags.PackedLeafTest

open D4Packing.Scalar.Dep

-- Three 4-bit lanes read back by halving.
example : lanesDC 20 4 3 (1 + 2 * 16 + 3 * 256) = [1, 2, 3] := by decide +kernel

-- Three columns of two lanes (`n = 1`, `K = 3`): column `c` is lanes `2c` and `2c + 1`.
example : columns 4 3 1 (1 + 2 * 16 + 3 * 256 + 4 * 4096 + 5 * 65536 + 6 * 1048576) =
    [[1, 2], [3, 4], [5, 6]] := by decide +kernel

-- A leaf of nonnegative columns (bias `0`) passes.
example : leafPass 4 3 1 0 0 (1 + 2 * 16 + 3 * 256 + 4 * 4096 + 5 * 65536 + 6 * 1048576) =
    true := by decide +kernel

-- Negative control: with bias `5`, column `[1 - 5, 2 - 5]` is negative throughout and fails.
example : leafPass 4 3 1 5 0 (1 + 2 * 16 + 3 * 256 + 4 * 4096 + 5 * 65536 + 6 * 1048576) =
    false := by decide +kernel

/--
info: 'D4Packing.Scalar.Dep.laneAt_mod' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms laneAt_mod

/--
info: 'D4Packing.Scalar.Dep.laneAt_shiftRight' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms laneAt_shiftRight

/--
info: 'D4Packing.Scalar.Dep.lanesDC_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms lanesDC_eq

/--
info: 'D4Packing.Scalar.Dep.laneAt_laneAt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms laneAt_laneAt

/--
info: 'D4Packing.Scalar.Dep.length_columns' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms length_columns

/--
info: 'D4Packing.Scalar.Dep.getD_columns' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms getD_columns

/--
info: 'D4Packing.Scalar.Dep.bound_eq_boundW' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms bound_eq_boundW

/--
info: 'D4Packing.Scalar.Dep.colPassW_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms colPassW_weight

/--
info: 'D4Packing.Scalar.Dep.colPass_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms colPass_sound

/--
info: 'D4Packing.Scalar.Dep.leafPass_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms leafPass_sound

/--
info: 'D4Packing.Scalar.Dep.leafPass_chunk_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms leafPass_chunk_sound

end MathlibExtTest.Geometry.SpherePackingDimensionFour.WeightedFlags.PackedLeafTest
