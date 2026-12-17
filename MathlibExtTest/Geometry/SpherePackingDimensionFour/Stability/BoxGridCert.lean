/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MathlibExt.Geometry.SpherePackingDimensionFour.Stability.BoxGridCert

/-!
# `BoxGridCert`: axiom audit

Every theorem of the module, with its axioms pinned by `#guard_msgs`.
-/

/--
info: 'D4Packing.Bridge.BoxCert.nodeMin_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.nodeMin_le

/--
info: 'D4Packing.Bridge.BoxCert.qry_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.BoxCert.qry_le

/--
info: 'D4Packing.Bridge.BoxCert.btLow_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.BoxCert.btLow_ge

/--
info: 'D4Packing.Bridge.BoxCert.qry_le_btLow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.qry_le_btLow

/--
info: 'D4Packing.Bridge.BoxCert.block_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.block_sound

/--
info: 'D4Packing.Bridge.BoxCert.findT_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.findT_sound

/--
info: 'D4Packing.Bridge.BoxCert.recsOK_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.recsOK_sound

/--
info: 'D4Packing.Bridge.BoxCert.ordFloor_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.ordFloor_eq

/--
info: 'D4Packing.Bridge.BoxCert.getD_of_drop' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.BoxCert.getD_of_drop

/--
info: 'D4Packing.Bridge.BoxCert.rankWalk_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.rankWalk_sound

/--
info: 'D4Packing.Bridge.BoxCert.ofL_set' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.BoxCert.ofL_set

/--
info: 'D4Packing.Bridge.BoxCert.NStep.apply_length' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.NStep.apply_length

/--
info: 'D4Packing.Bridge.BoxCert.NStep.apply_narrow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.NStep.apply_narrow

/--
info: 'D4Packing.Bridge.BoxCert.narrow_foldl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.narrow_foldl

/--
info: 'D4Packing.Bridge.BoxCert.narrowRun_narrow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.narrowRun_narrow

/--
info: 'D4Packing.Bridge.BoxCert.zipMin_length' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.zipMin_length

/--
info: 'D4Packing.Bridge.BoxCert.zipMin_le_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.zipMin_le_left

/--
info: 'D4Packing.Bridge.BoxCert.zipMin_le_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.zipMin_le_right

/--
info: 'D4Packing.Bridge.BoxCert.dpGo_length' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.BoxCert.dpGo_length

/--
info: 'D4Packing.Bridge.BoxCert.dpGo_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.dpGo_spec

/--
info: 'D4Packing.Bridge.BoxCert.length_mul_le_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.length_mul_le_sum

/--
info: 'D4Packing.Bridge.BoxCert.dpRows_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.dpRows_spec

/--
info: 'D4Packing.Bridge.BoxCert.dpVal_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.BoxCert.dpVal_le

/--
info: 'D4Packing.Bridge.BoxCert.sum_twelve' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.sum_twelve

/--
info: 'D4Packing.Bridge.BoxCert.check_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.check_sound

/--
info: 'D4Packing.Bridge.BoxCert.zonP_eval_q' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.zonP_eval_q

/--
info: 'D4Packing.Bridge.BoxCert.hP_eval_q' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.hP_eval_q

/--
info: 'D4Packing.Bridge.BoxCert.polyA_eval_q' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.polyA_eval_q

/--
info: 'D4Packing.Bridge.BoxCert.polyB_eval_q' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.polyB_eval_q

/--
info: 'D4Packing.Bridge.BoxCert.sum_Icc_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.sum_Icc_one

/--
info: 'D4Packing.Bridge.BoxCert.Uq_13' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.BoxCert.Uq_13

/--
info: 'D4Packing.Bridge.BoxCert.Uq_14' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.BoxCert.Uq_14

/--
info: 'D4Packing.Bridge.BoxCert.Uq_15' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.BoxCert.Uq_15

/--
info: 'D4Packing.Bridge.BoxCert.Uq_16' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.BoxCert.Uq_16

/--
info: 'D4Packing.Bridge.BoxCert.Uq_17' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.BoxCert.Uq_17

/--
info: 'D4Packing.Bridge.BoxCert.Tq_13' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.BoxCert.Tq_13

/--
info: 'D4Packing.Bridge.BoxCert.Tq_14' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.BoxCert.Tq_14

/--
info: 'D4Packing.Bridge.BoxCert.Tq_15' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.BoxCert.Tq_15

/--
info: 'D4Packing.Bridge.BoxCert.Uq_eq_13' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.BoxCert.Uq_eq_13

/--
info: 'D4Packing.Bridge.BoxCert.Uq_eq_14' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.BoxCert.Uq_eq_14

/--
info: 'D4Packing.Bridge.BoxCert.Uq_eq_15' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.BoxCert.Uq_eq_15

/--
info: 'D4Packing.Bridge.BoxCert.Uq_eq_16' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.BoxCert.Uq_eq_16

/--
info: 'D4Packing.Bridge.BoxCert.Uq_eq_17' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.BoxCert.Uq_eq_17

/--
info: 'D4Packing.Bridge.BoxCert.Tq_eq_13' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.BoxCert.Tq_eq_13

/--
info: 'D4Packing.Bridge.BoxCert.Tq_eq_14' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.BoxCert.Tq_eq_14

/--
info: 'D4Packing.Bridge.BoxCert.Tq_eq_15' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.BoxCert.Tq_eq_15

/--
info: 'D4Packing.Bridge.BoxCert.hornN_cast' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.BoxCert.hornN_cast

/--
info: 'D4Packing.Bridge.BoxCert.cvNat_eq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.BoxCert.cvNat_eq
