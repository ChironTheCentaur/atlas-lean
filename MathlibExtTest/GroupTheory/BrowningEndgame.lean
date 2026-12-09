/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BrowningEndgame

open MathlibExt.GroupTheory.BrowningCommProb

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.coe_mul_comm_of_mem_range' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coe_mul_comm_of_mem_range

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.TrivialAction' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms TrivialAction

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.devK' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms devK

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.devK_mem_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms devK_mem_range

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.mul_comm_of_mem_range' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mul_comm_of_mem_range

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.invDevK' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms invDevK

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.invDevK_mem_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms invDevK_mem_range

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.toA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms toA

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.apply_toA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms apply_toA

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.devA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms devA

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.invDevA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms invDevA

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.coe_e_devA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms coe_e_devA

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.coe_e_invDevA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms coe_e_invDevA

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.card_commuteIn_eq_solCount' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms card_commuteIn_eq_solCount

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.card_commuteIn_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms card_commuteIn_eq_zero

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.sum_solCount' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sum_solCount

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.tendsto_apply_of_finite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_apply_of_finite

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.tendsto_solCount_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_solCount_div

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.commute_mul_center_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms commute_mul_center_iff

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.sectionEquiv' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms sectionEquiv

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.card_commute_eq_of_central' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms card_commute_eq_of_central

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.commProb_eq_of_central' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms commProb_eq_of_central

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.kerComm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms kerComm

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.mem_kerComm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms mem_kerComm

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.kerComm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms kerComm_le

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.kerComm_normal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms kerComm_normal

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.liftQuot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms liftQuot

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.ker_liftQuot_le_center' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ker_liftQuot_le_center

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.commute_mk_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms commute_mk_iff

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.commProb_quot_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms commProb_quot_eq

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.liftComm' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in
#print axioms liftComm

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.card_eq_card_ker_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms card_eq_card_ker_mul

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.tendsto_pairCount_div_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_pairCount_div_sub

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.commProb_eq_sum_pairCount' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms commProb_eq_sum_pairCount

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.tendsto_commProb_of_trivial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_commProb_of_trivial

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.dich_of_forall_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dich_of_forall_ne_top

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.forall_ne_top_tendsto_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms forall_ne_top_tendsto_comp

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.exists_subseq_tendsto_commProb_of_trivial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_subseq_tendsto_commProb_of_trivial
