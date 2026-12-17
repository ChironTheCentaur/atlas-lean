/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.IntegralTestColumn

namespace MathlibExtTest.Geometry.SpherePackingDimensionFour.WeightedFlags.IntegralTestColumn

open D4Packing.Scalar.Dep

-- `bin` is the binomial coefficient (ported `bin_choose`), checked on one value.
example : bin 42 21 = Nat.choose 42 21 := bin_choose 42 21

-- Negative control: `bound` of a column with a negative top coefficient is negative at `θ = 0`.
example : bound [1, -5] 0 < 0 := by decide +kernel

/--
info: 'D4Packing.Scalar.Dep.lsum_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lsum_range

/--
info: 'D4Packing.Scalar.Dep.evZ_padd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms evZ_padd

/--
info: 'D4Packing.Scalar.Dep.evZ_psmul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms evZ_psmul

/--
info: 'D4Packing.Scalar.Dep.evZ_pmul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms evZ_pmul

/--
info: 'D4Packing.Scalar.Dep.evZ_ppow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms evZ_ppow

/--
info: 'D4Packing.Scalar.Dep.evZ_append' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms evZ_append

/--
info: 'D4Packing.Scalar.Dep.evZ_replicate_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms evZ_replicate_zero

/--
info: 'D4Packing.Scalar.Dep.evZ_pmon' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms evZ_pmon

/--
info: 'D4Packing.Scalar.Dep.evZ_replicate_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms evZ_replicate_one

/--
info: 'D4Packing.Scalar.Dep.evZ_foldl_padd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms evZ_foldl_padd

/--
info: 'D4Packing.Scalar.Dep.evZ_map_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms evZ_map_range

/--
info: 'D4Packing.Scalar.Dep.evZ_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms evZ_eq_sum

/--
info: 'D4Packing.Scalar.Dep.evZ_map_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms evZ_map_le

/--
info: 'D4Packing.Scalar.Dep.evZ_divOneSubX' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms evZ_divOneSubX

/--
info: 'D4Packing.Scalar.Dep.bin_choose' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms bin_choose

/--
info: 'D4Packing.Scalar.Dep.coef_change' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms coef_change

/--
info: 'D4Packing.Scalar.Dep.change_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms change_eval

/--
info: 'D4Packing.Scalar.Dep.coef_map_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms coef_map_range

/--
info: 'D4Packing.Scalar.Dep.getD_map_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms getD_map_range

/--
info: 'D4Packing.Scalar.Dep.coef_col' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms coef_col

/--
info: 'D4Packing.Scalar.Dep.transpose_getD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms transpose_getD

/--
info: 'D4Packing.Scalar.Dep.getD_map_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms getD_map_lt

/--
info: 'D4Packing.Scalar.Dep.coef_flatten' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms coef_flatten

/--
info: 'D4Packing.Scalar.Dep.bb_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms bb_nonneg

/--
info: 'D4Packing.Scalar.Dep.bv_change' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms bv_change

/--
info: 'D4Packing.Scalar.Dep.evZ_trunc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms evZ_trunc

/--
info: 'D4Packing.Scalar.Dep.BN_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms BN_eq

/--
info: 'D4Packing.Scalar.Dep.BN_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms BN_mono

/--
info: 'D4Packing.Scalar.Dep.BN_anti' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms BN_anti

/--
info: 'D4Packing.Scalar.Dep.zm_le' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms zm_le

/--
info: 'D4Packing.Scalar.Dep.zm_anti' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms zm_anti

/--
info: 'D4Packing.Scalar.Dep.zip_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms zip_range

/--
info: 'D4Packing.Scalar.Dep.bound_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms bound_eq

/--
info: 'D4Packing.Scalar.Dep.dvd_dl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms dvd_dl

/--
info: 'D4Packing.Scalar.Dep.int_basis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms int_basis

/--
info: 'D4Packing.Scalar.Dep.weight_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms weight_eq

/--
info: 'D4Packing.Scalar.Dep.bv_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms bv_cont

/--
info: 'D4Packing.Scalar.Dep.col_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms col_nonneg

/--
info: 'D4Packing.Scalar.Dep.col_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms col_bound

end MathlibExtTest.Geometry.SpherePackingDimensionFour.WeightedFlags.IntegralTestColumn
