/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Discount

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Discount`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Marked.Uk_sin'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Marked.Uk_sin

/--
info:
'D4Packing.Marked.abs_sin_nat_mul_le''
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Marked.abs_sin_nat_mul_le'

/--
info:
'D4Packing.Marked.Uk_neg_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Marked.Uk_neg_one

/--
info:
'D4Packing.Marked.abs_Uk_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Marked.abs_Uk_le

/--
info:
'D4Packing.Marked.abs_Zk_le_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Marked.abs_Zk_le_one

/--
info:
'D4Packing.Marked.γ_le_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Marked.γ_le_one

/--
info:
'D4Packing.Marked.abs_Zk_le_γ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Marked.abs_Zk_le_γ

/--
info:
'D4Packing.Marked.far_unique'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Marked.far_unique

/--
info:
'D4Packing.Marked.System.le_hmax'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Marked.System.le_hmax

/--
info:
'D4Packing.Marked.lem_discount_a'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Marked.lem_discount_a

/--
info:
'D4Packing.Marked.bf_add_left'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Marked.bf_add_left

/--
info:
'D4Packing.Marked.bf_add_right'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Marked.bf_add_right

/--
info:
'D4Packing.Marked.bf_sub_left'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Marked.bf_sub_left

/--
info:
'D4Packing.Marked.bf_sub_right'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Marked.bf_sub_right

/--
info:
'D4Packing.Marked.bf_smul_left'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Marked.bf_smul_left

/--
info:
'D4Packing.Marked.bf_smul_right'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Marked.bf_smul_right

/--
info:
'D4Packing.Marked.bf_sum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Marked.bf_sum

/--
info:
'D4Packing.Marked.bf_comm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Marked.bf_comm

/--
info:
'D4Packing.Marked.bf_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Marked.bf_nonneg

/--
info:
'D4Packing.Marked.bf_abs_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Marked.bf_abs_le

/--
info:
'D4Packing.Marked.sum_ite_left'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Marked.sum_ite_left

/--
info:
'D4Packing.Marked.sum_ite_right'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Marked.sum_ite_right

/--
info:
'D4Packing.Marked.rand_mean_identity'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Marked.rand_mean_identity

/--
info:
'D4Packing.Marked.System.lab_vec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Marked.System.lab_vec

/--
info:
'D4Packing.Marked.System.pvec_vec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Marked.System.pvec_vec

/--
info:
'D4Packing.Marked.System.dv_form'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Marked.System.dv_form

/--
info:
'D4Packing.Marked.lem_discount_b'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Marked.lem_discount_b

/--
info:
'D4Packing.Marked.lemDiscountB'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Marked.lemDiscountB
