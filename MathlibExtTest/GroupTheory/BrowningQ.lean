/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BrowningQ

open MathlibExt.GroupTheory.BrowningCommProb

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.conjInv_mem' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms conjInv_mem

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.conjDev_mem' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms conjDev_mem

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.devHom_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms devHom_apply

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.of_commutatorElement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms of_commutatorElement

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.devHom_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms devHom_mul

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.devHom_eq_one_of_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms devHom_eq_one_of_mem

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.devHom_mul_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms devHom_mul_of_mem

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.devRank_mul_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms devRank_mul_of_mem

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.devRank_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms devRank_of_mem

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.devRank_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms devRank_mul_le

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.range_devHom_le_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms range_devHom_le_inv

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.devRank_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms devRank_inv

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.card_subtype_le_card_ker' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms card_subtype_le_card_ker

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.card_prod_le_of_fiber' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms card_prod_le_of_fiber

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.card_devSol_mul_devRank_left_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms card_devSol_mul_devRank_left_le

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.card_devSol_mul_devRank_right_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms card_devSol_mul_devRank_right_le

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.card_commuteIn_mul_devRank_left_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms card_commuteIn_mul_devRank_left_le

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.card_commuteIn_mul_devRank_right_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms card_commuteIn_mul_devRank_right_le

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.devRank_eq_devRankAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms devRank_eq_devRankAt

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.mem_qSub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms mem_qSub

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.pairCount_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms pairCount_eq

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.pairCount_mul_left_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pairCount_mul_left_le

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.pairCount_mul_right_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pairCount_mul_right_le

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.card_commute_over' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms card_commute_over

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.card_commute_comap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms card_commute_comap

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.card_commute_eq_sum_pairCount' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms card_commute_eq_sum_pairCount

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.commProb_sub_eq_sum_offTerm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms commProb_sub_eq_sum_offTerm

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.offTerm_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms offTerm_nonneg

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.div_card_sq_le_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms div_card_sq_le_inv

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.tendsto_zero_of_le_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_zero_of_le_inv

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.tendsto_offTerm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_offTerm

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.tendsto_commProb_sub_qSub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_commProb_sub_qSub

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.tendsto_commProb_of_qSub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_commProb_of_qSub

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.exists_subseq_bddOrTendsto_devRankAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_subseq_bddOrTendsto_devRankAt

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.exists_subseq_tendsto_commProb_sub_qSub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_subseq_tendsto_commProb_sub_qSub
