/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BrowningInduction

open MathlibExt.GroupTheory.BrowningCommProb

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.exists_subseq_mulEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_subseq_mulEquiv

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.SubseqConcl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SubseqConcl

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.SubseqConcl.of_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SubseqConcl.of_comp

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.commutator_self_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms commutator_self_le

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.map_subtype_commutator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms map_subtype_commutator

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.coe_mem_commutator_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coe_mem_commutator_iff

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.centralizer_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms centralizer_of_le

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.eK' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms eK

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.coe_eK' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms coe_eK

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.eK_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms eK_injective

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.range_eK_le_center' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms range_eK_le_center

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.commutator_le_range_eK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms commutator_le_range_eK

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.trivialAction_eK' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms trivialAction_eK

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.exists_subseq_quotient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_subseq_quotient

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.exists_subseq_commutator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_subseq_commutator

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.qSub_comp_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms qSub_comp_eq

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.comapSubtypeEquiv' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms comapSubtypeEquiv

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.devRank_comap_subtype' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms devRank_comap_subtype

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.devRank_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms devRank_congr

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.Thm41' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thm41

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.subseqConcl_of_trivial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subseqConcl_of_trivial

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.subseqConcl_of_devRank_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subseqConcl_of_devRank_le

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.subseqConcl_of_raw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms subseqConcl_of_raw

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.thm41' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms thm41

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.subseqLimit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms subseqLimit

/--
info: 'MathlibExt.GroupTheory.BrowningCommProb.commProb_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms commProb_closed

/--
info: 'MathlibExt.GroupTheory.CommProbClosedWanted.GroupTheory.commProb_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.GroupTheory.CommProbClosedWanted.GroupTheory.commProb_closed

/-- The moved statement, verbatim as it was wanted. -/
example : IsClosed ({p : ℝ | ∃ (G : Type) (hG : Group G), @commProb G hG.toMul = p}) :=
  MathlibExt.GroupTheory.CommProbClosedWanted.GroupTheory.commProb_closed
