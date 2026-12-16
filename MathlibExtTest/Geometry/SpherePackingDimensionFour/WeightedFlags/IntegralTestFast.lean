/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.IntegralTestFast

namespace MathlibExtTest.Geometry.SpherePackingDimensionFour.WeightedFlags.IntegralTestFast

open D4Packing.Scalar.Dep

-- The Pascal change of basis agrees with `change` on a small vector, padded and truncated.
example : changeF 4 [3, -1, 4, 1, -5] = change 4 [3, -1, 4, 1, -5] ∧
    changeF 2 [3, -1, 4, 1, -5] = change 2 [3, -1, 4, 1, -5] ∧
    changeF 6 [3, -1] = change 6 [3, -1] := by decide +kernel

-- The Pascal halves agree with `halfL` and `halfR`, including on the empty list.
example : halfLF [2, -7, 1, 8] = halfL [2, -7, 1, 8] ∧ halfRF [2, -7, 1, 8] = halfR [2, -7, 1, 8] ∧
    halfLF [] = halfL [] := by decide +kernel

-- The structural transpose of a `2 × 3` matrix.
example : transposeS 3 [[1, 2, 3], [4, 5, 6]] = [[1, 4], [2, 5], [3, 6]] := by decide +kernel

-- Blocks of length `2`.
example : chunks 2 3 [1, 2, 3, 4, 5, 6] = [[1, 2], [3, 4], [5, 6]] := by decide +kernel

-- The fast halving and box test agree with the package on a `2 × (2 × 3)` tensor.
example : splitTF [[1, -2, 3, 0, 5, -1], [2, 2, -4, 1, 0, 3]] 1 2 false true =
    splitT [[1, -2, 3, 0, 5, -1], [2, 2, -4, 1, 0, 3]] 1 2 false true ∧
    splitTF [[1, -2, 3, 0, 5, -1], [2, 2, -4, 1, 0, 3]] 1 2 true false =
    splitT [[1, -2, 3, 0, 5, -1], [2, 2, -4, 1, 0, 3]] 1 2 true false := by decide +kernel

example : boxMissedF [[1, -2, 3, 0, 5, -1], [2, 2, -4, 1, 0, 3]] 1 2 (1 / 2) (1 / 4) 1 1 =
    boxMissedC [[1, -2, 3, 0, 5, -1], [2, 2, -4, 1, 0, 3]] 1 2 (1 / 2) (1 / 4) 1 1 := by
  decide +kernel

-- The fast root tensor agrees with `convert` at order `1`.
example : convertF (termsB 1) 1 = convert (termsB 1) 1 := by decide +kernel

/--
info: 'D4Packing.Scalar.Dep.bin_succ' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.bin_succ

/--
info: 'D4Packing.Scalar.Dep.bin_eq_choose' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.bin_eq_choose

/--
info: 'D4Packing.Scalar.Dep.list_sum_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.list_sum_range

/--
info: 'D4Packing.Scalar.Dep.pent_step_mid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.pent_step_mid

/--
info: 'D4Packing.Scalar.Dep.pent_step_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.pent_step_zero

/--
info: 'D4Packing.Scalar.Dep.pent_step_last' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.pent_step_last

/--
info: 'D4Packing.Scalar.Dep.pascal_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.pascal_eq

/--
info: 'D4Packing.Scalar.Dep.length_padTo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.length_padTo

/--
info: 'D4Packing.Scalar.Dep.getD_padTo' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.getD_padTo

/--
info: 'D4Packing.Scalar.Dep.changeF_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.changeF_eq

/--
info: 'D4Packing.Scalar.Dep.halfLF_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.halfLF_eq

/--
info: 'D4Packing.Scalar.Dep.halfRF_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.halfRF_eq

/--
info: 'D4Packing.Scalar.Dep.length_transpose' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.length_transpose

/--
info: 'D4Packing.Scalar.Dep.transposeS_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.transposeS_eq

/--
info: 'D4Packing.Scalar.Dep.chunks_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.chunks_eq

/--
info: 'D4Packing.Scalar.Dep.length_halfL' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.length_halfL

/--
info: 'D4Packing.Scalar.Dep.length_halfR' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.length_halfR

/--
info: 'D4Packing.Scalar.Dep.rowsOK_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.rowsOK_iff

/--
info: 'D4Packing.Scalar.Dep.splitTF_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.splitTF_eq

/--
info: 'D4Packing.Scalar.Dep.zip_map_range' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.zip_map_range

/--
info: 'D4Packing.Scalar.Dep.boundT_wtab' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.boundT_wtab

/--
info: 'D4Packing.Scalar.Dep.zip_range_transpose' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.zip_range_transpose

/--
info: 'D4Packing.Scalar.Dep.boxMissedF_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.boxMissedF_eq

/--
info: 'D4Packing.Scalar.Dep.length_change' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.length_change

/--
info: 'D4Packing.Scalar.Dep.transposeS_map_change' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.transposeS_map_change

/--
info: 'D4Packing.Scalar.Dep.transposeS_change' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.transposeS_change

/--
info: 'D4Packing.Scalar.Dep.length_flatten_transpose' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.length_flatten_transpose

/--
info: 'D4Packing.Scalar.Dep.convertF_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.convertF_eq

/--
info: 'D4Packing.Scalar.Dep.BoxTree.PassesF.passes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.BoxTree.PassesF.passes

/--
info: 'D4Packing.Scalar.Dep.ineq25Check_of_passesF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.ineq25Check_of_passesF

end MathlibExtTest.Geometry.SpherePackingDimensionFour.WeightedFlags.IntegralTestFast
