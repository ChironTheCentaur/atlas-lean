/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianClosed

/-!
# Axiom checks for `AssociatedStirlingEulerianClosed`
-/

open MetaMathlibExt

/-- info: 'MetaMathlibExt.circularEulerian_eq_eulerian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms circularEulerian_eq_eulerian

/-- info: 'MetaMathlibExt.rMinusAssociatedStirlingEulerian_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rMinusAssociatedStirlingEulerian_succ

/-- info: 'MetaMathlibExt.rAssociatedStirlingEulerian_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rAssociatedStirlingEulerian_recurrence

/-- info: 'MetaMathlibExt.rAssociatedStirlingEulerian_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rAssociatedStirlingEulerian_succ

/-- info: 'MetaMathlibExt.derangement_excedance_cycle_sum_neg_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms derangement_excedance_cycle_sum_neg_two

/-- info: 'MetaMathlibExt.exp_circularPermEGF_eq_permEGF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exp_circularPermEGF_eq_permEGF

/-- info: 'MetaMathlibExt.circularRMinusPermEGF_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms circularRMinusPermEGF_eq

/-- info: 'MetaMathlibExt.circularRCyclePermEGF_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms circularRCyclePermEGF_eq

/-- info: 'MetaMathlibExt.exp_circularRPlusPermEGF_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exp_circularRPlusPermEGF_eq

/-- info: 'MetaMathlibExt.rMinusAssociatedPermEGF_eq_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rMinusAssociatedPermEGF_eq_exp

/--
info: 'MetaMathlibExt.exp_circularRMinusPermEGF_eq_rMinusAssociatedPermEGF' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exp_circularRMinusPermEGF_eq_rMinusAssociatedPermEGF

/-- info: 'MetaMathlibExt.exp_eulerianEGF_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exp_eulerianEGF_primitive

/-- info: 'MetaMathlibExt.rMinusAssociatedPermEGF_cycleCount_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rMinusAssociatedPermEGF_cycleCount_eq

/-- info: 'MetaMathlibExt.rMinusAssociatedPermEGF_q_eq_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rMinusAssociatedPermEGF_q_eq_exp

/-- info: 'MetaMathlibExt.rMinusAssociatedPermEGF_q_eq_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rMinusAssociatedPermEGF_q_eq_pow

/-- info: 'MetaMathlibExt.rCycleStirlingEulerian_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rCycleStirlingEulerian_succ

/-- info: 'MetaMathlibExt.rCyclePermEGF_eq_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rCyclePermEGF_eq_exp

/-- info: 'MetaMathlibExt.rCyclePermEGF_cycleCount_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rCyclePermEGF_cycleCount_eq

/-- info: 'MetaMathlibExt.rCyclePermEGF_q_eq_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rCyclePermEGF_q_eq_exp

/-- info: 'MetaMathlibExt.sum_rCyclePerm_cycleCount_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_rCyclePerm_cycleCount_eq

/-- info: 'MetaMathlibExt.card_rCyclePerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_rCyclePerm

/-- info: 'MetaMathlibExt.rCyclePermCountEGF_eq_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rCyclePermCountEGF_eq_exp

/-- info: 'MetaMathlibExt.rAssociatedPermEGF_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rAssociatedPermEGF_eq

/--
info: 'MetaMathlibExt.exp_circularRPlusPermEGF_eq_rAssociatedPermEGF' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exp_circularRPlusPermEGF_eq_rAssociatedPermEGF

/-- info: 'MetaMathlibExt.rAssociatedPermEGF_cycleCount_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rAssociatedPermEGF_cycleCount_eq

/-- info: 'MetaMathlibExt.rAssociatedPermEGF_q_eq_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rAssociatedPermEGF_q_eq_pow

/-- info: 'MetaMathlibExt.involutionEGF_q_eq_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms involutionEGF_q_eq_exp

/-- info: 'MetaMathlibExt.fixedPointFreeInvolutionEGF_q_eq_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fixedPointFreeInvolutionEGF_q_eq_exp

/-- info: 'MetaMathlibExt.permEGF_cycleCount_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms permEGF_cycleCount_eq

/-- info: 'MetaMathlibExt.permEGF_q_eq_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms permEGF_q_eq_pow

/--
info: 'MetaMathlibExt.rMinusAssociatedPermEGF_firstPoints_iterate_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rMinusAssociatedPermEGF_firstPoints_iterate_derivative

/--
info: 'MetaMathlibExt.rMinusAssociatedPermEGF_firstPoints_cycleCount_iterate_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rMinusAssociatedPermEGF_firstPoints_cycleCount_iterate_derivative

/--
info: 'MetaMathlibExt.rMinusAssociatedPermEGF_firstPoints_q_iterate_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rMinusAssociatedPermEGF_firstPoints_q_iterate_derivative

/-- info: 'MetaMathlibExt.rCyclePermEGF_firstPoints_iterate_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rCyclePermEGF_firstPoints_iterate_derivative

/--
info: 'MetaMathlibExt.rCyclePermEGF_firstPoints_cycleCount_iterate_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rCyclePermEGF_firstPoints_cycleCount_iterate_derivative

/--
info: 'MetaMathlibExt.rCyclePermEGF_firstPoints_q_iterate_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rCyclePermEGF_firstPoints_q_iterate_derivative

/--
info: 'MetaMathlibExt.rAssociatedPermEGF_firstPoints_iterate_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rAssociatedPermEGF_firstPoints_iterate_derivative

/--
info: 'MetaMathlibExt.rAssociatedPermEGF_firstPoints_cycleCount_iterate_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rAssociatedPermEGF_firstPoints_cycleCount_iterate_derivative

/--
info: 'MetaMathlibExt.rAssociatedPermEGF_firstPoints_q_iterate_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rAssociatedPermEGF_firstPoints_q_iterate_derivative

/-- info: 'MetaMathlibExt.involution_excedance_cycle_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms involution_excedance_cycle_sum

/-- info: 'MetaMathlibExt.fixedPointFreeInvolution_excedance_cycle_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fixedPointFreeInvolution_excedance_cycle_sum

/-- info: 'MetaMathlibExt.permEGF_firstPoints_iterate_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms permEGF_firstPoints_iterate_derivative

/--
info: 'MetaMathlibExt.permEGF_firstPoints_cycleCount_iterate_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms permEGF_firstPoints_cycleCount_iterate_derivative

/-- info: 'MetaMathlibExt.permEGF_firstPoints_q_iterate_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms permEGF_firstPoints_q_iterate_derivative

/-- info: 'MetaMathlibExt.firstPoints_excedance_cycle_sum_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms firstPoints_excedance_cycle_sum_neg

/-- info: 'MetaMathlibExt.firstPoints_excedance_cycle_sum_neg_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms firstPoints_excedance_cycle_sum_neg_succ

/--
info: 'MetaMathlibExt.derangementEGF_firstPoints_q_iterate_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms derangementEGF_firstPoints_q_iterate_derivative

/--
info: 'MetaMathlibExt.derangement_firstPoints_excedance_cycle_sum_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms derangement_firstPoints_excedance_cycle_sum_neg

/--
info: 'MetaMathlibExt.derangement_firstPoints_excedance_cycle_sum_neg_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms derangement_firstPoints_excedance_cycle_sum_neg_succ

/-- info: 'MetaMathlibExt.fixedPointsPermEGF_iterate_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fixedPointsPermEGF_iterate_derivative

/--
info: 'MetaMathlibExt.fixedPointsPermEGF_cycleCount_iterate_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fixedPointsPermEGF_cycleCount_iterate_derivative

/-- info: 'MetaMathlibExt.fixedPointsPermEGF_q_iterate_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fixedPointsPermEGF_q_iterate_derivative

/-- info: 'MetaMathlibExt.fixedPointsPerm_excedance_cycle_sum_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fixedPointsPerm_excedance_cycle_sum_neg

/-- info: 'MetaMathlibExt.fixedPointsPerm_excedance_cycle_sum_neg_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fixedPointsPerm_excedance_cycle_sum_neg_succ

/-- info: 'MetaMathlibExt.prescribedCyclePermEGF_iterate_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prescribedCyclePermEGF_iterate_derivative

/--
info: 'MetaMathlibExt.prescribedCyclePermEGF_cycleCount_iterate_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prescribedCyclePermEGF_cycleCount_iterate_derivative

/-- info: 'MetaMathlibExt.prescribedCyclePermEGF_q_iterate_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prescribedCyclePermEGF_q_iterate_derivative

/-- info: 'MetaMathlibExt.cycleLengthsInEGF_q_eq_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cycleLengthsInEGF_q_eq_exp

/--
info: 'MetaMathlibExt.prescribedCycleLengthsInEGF_q_iterate_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prescribedCycleLengthsInEGF_q_iterate_derivative

/-- info: 'MetaMathlibExt.cycleLengthsNotInEGF_q_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cycleLengthsNotInEGF_q_eq
