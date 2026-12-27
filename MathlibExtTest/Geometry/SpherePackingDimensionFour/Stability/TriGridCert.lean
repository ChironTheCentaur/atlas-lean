/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.TriGridCert

/-!
# `TriGridCert`: axiom audit

Every theorem of the module, with its axioms pinned by `#guard_msgs`.
-/

/--
info: 'D4Packing.Bridge.TriCert.U_eval_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.U_eval_eq

/--
info: 'D4Packing.Bridge.TriCert.T_eval_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.T_eval_eq

/--
info: 'D4Packing.Bridge.TriCert.mixP_eval_q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.mixP_eval_q

/--
info: 'D4Packing.Bridge.TriCert.monoP_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.monoP_eval

/--
info: 'D4Packing.Bridge.TriCert.monoP_dd_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.monoP_dd_eval

/--
info: 'D4Packing.Bridge.TriCert.chebBound_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.chebBound_of

/--
info: 'D4Packing.Bridge.TriCert.cellVal_eq_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.cellVal_eq_of

/--
info: 'D4Packing.Bridge.TriCert.Uq_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Uq_2

/--
info: 'D4Packing.Bridge.TriCert.Uq_3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Uq_3

/--
info: 'D4Packing.Bridge.TriCert.Uq_4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Uq_4

/--
info: 'D4Packing.Bridge.TriCert.Uq_5' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Uq_5

/--
info: 'D4Packing.Bridge.TriCert.Uq_6' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Uq_6

/--
info: 'D4Packing.Bridge.TriCert.Uq_7' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Uq_7

/--
info: 'D4Packing.Bridge.TriCert.Uq_8' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Uq_8

/--
info: 'D4Packing.Bridge.TriCert.Uq_9' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Uq_9

/--
info: 'D4Packing.Bridge.TriCert.Uq_10' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Uq_10

/--
info: 'D4Packing.Bridge.TriCert.Uq_11' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Uq_11

/--
info: 'D4Packing.Bridge.TriCert.Uq_12' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Uq_12

/--
info: 'D4Packing.Bridge.TriCert.Uq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Uq_zero

/--
info: 'D4Packing.Bridge.TriCert.Uq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Uq_one

/--
info: 'D4Packing.Bridge.TriCert.Uq_eq_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Uq_eq_2

/--
info: 'D4Packing.Bridge.TriCert.Uq_eq_3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Uq_eq_3

/--
info: 'D4Packing.Bridge.TriCert.Uq_eq_4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Uq_eq_4

/--
info: 'D4Packing.Bridge.TriCert.Uq_eq_5' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Uq_eq_5

/--
info: 'D4Packing.Bridge.TriCert.Uq_eq_6' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Uq_eq_6

/--
info: 'D4Packing.Bridge.TriCert.Uq_eq_7' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Uq_eq_7

/--
info: 'D4Packing.Bridge.TriCert.Uq_eq_8' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Uq_eq_8

/--
info: 'D4Packing.Bridge.TriCert.Uq_eq_9' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Uq_eq_9

/--
info: 'D4Packing.Bridge.TriCert.Uq_eq_10' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Uq_eq_10

/--
info: 'D4Packing.Bridge.TriCert.Uq_eq_11' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Uq_eq_11

/--
info: 'D4Packing.Bridge.TriCert.Uq_eq_12' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Uq_eq_12

/--
info: 'D4Packing.Bridge.TriCert.Tq_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Tq_2

/--
info: 'D4Packing.Bridge.TriCert.Tq_3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Tq_3

/--
info: 'D4Packing.Bridge.TriCert.Tq_4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Tq_4

/--
info: 'D4Packing.Bridge.TriCert.Tq_5' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Tq_5

/--
info: 'D4Packing.Bridge.TriCert.Tq_6' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Tq_6

/--
info: 'D4Packing.Bridge.TriCert.Tq_7' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Tq_7

/--
info: 'D4Packing.Bridge.TriCert.Tq_8' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Tq_8

/--
info: 'D4Packing.Bridge.TriCert.Tq_9' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Tq_9

/--
info: 'D4Packing.Bridge.TriCert.Tq_10' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Tq_10

/--
info: 'D4Packing.Bridge.TriCert.Tq_11' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Tq_11

/--
info: 'D4Packing.Bridge.TriCert.Tq_12' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Tq_12

/--
info: 'D4Packing.Bridge.TriCert.Tq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Tq_zero

/--
info: 'D4Packing.Bridge.TriCert.Tq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Tq_one

/--
info: 'D4Packing.Bridge.TriCert.Tq_eq_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Tq_eq_2

/--
info: 'D4Packing.Bridge.TriCert.Tq_eq_3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Tq_eq_3

/--
info: 'D4Packing.Bridge.TriCert.Tq_eq_4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Tq_eq_4

/--
info: 'D4Packing.Bridge.TriCert.Tq_eq_5' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Tq_eq_5

/--
info: 'D4Packing.Bridge.TriCert.Tq_eq_6' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Tq_eq_6

/--
info: 'D4Packing.Bridge.TriCert.Tq_eq_7' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Tq_eq_7

/--
info: 'D4Packing.Bridge.TriCert.Tq_eq_8' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Tq_eq_8

/--
info: 'D4Packing.Bridge.TriCert.Tq_eq_9' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Tq_eq_9

/--
info: 'D4Packing.Bridge.TriCert.Tq_eq_10' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Tq_eq_10

/--
info: 'D4Packing.Bridge.TriCert.Tq_eq_11' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Tq_eq_11

/--
info: 'D4Packing.Bridge.TriCert.Tq_eq_12' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.Tq_eq_12

/--
info: 'D4Packing.Bridge.TriCert.MinTree.valid_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.MinTree.valid_sound

/--
info: 'D4Packing.Bridge.TriCert.MinTree.query_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.MinTree.query_sound

/--
info: 'D4Packing.Bridge.TriCert.covers_le' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.covers_le

/--
info: 'D4Packing.Bridge.TriCert.covers_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.covers_sound

/--
info: 'D4Packing.Bridge.TriCert.min4_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.min4_le

/--
info: 'D4Packing.Bridge.TriCert.le_max4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.le_max4

/--
info: 'D4Packing.Bridge.TriCert.qLow_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.qLow_le

/--
info: 'D4Packing.Bridge.TriCert.qCell_le_D2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.qCell_le_D2

/--
info: 'D4Packing.Bridge.TriCert.radT_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.radT_le

/--
info: 'D4Packing.Bridge.TriCert.compat_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.compat_ge

/--
info: 'D4Packing.Bridge.TriCert.compat_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.compat_le

/--
info: 'D4Packing.Bridge.TriCert.cellLow_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.cellLow_ge

/--
info: 'D4Packing.Bridge.TriCert.leaf_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.leaf_sound

/--
info: 'D4Packing.Bridge.TriCert.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.TriCert.check_sound
