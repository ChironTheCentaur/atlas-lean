/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepLine
public import Mathlib

/-!
# Tests for `Scaling.LawSepLine`

Axiom audit of 28 declarations (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSepLine

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.planarPt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.planarPt

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.planarVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.planarVec

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.continuous_planarPt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.continuous_planarPt

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.continuous_planarVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.continuous_planarVec

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.continuous_perp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.continuous_perp

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.perp_add_planarVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.perp_add_planarVec

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.planarPt_perp_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.planarPt_perp_add

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.perp_perp_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.perp_perp_add

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.norm_planarVec_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.norm_planarVec_le

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.update_append_centre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.update_append_centre

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.append_centre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.append_centre

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.integrable_lineMoment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.integrable_lineMoment

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.lineMoment_eq_sepKernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.lineMoment_eq_sepKernel

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.planarAvg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.planarAvg

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.planarSwap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.planarSwap

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.measurePreserving_planarSwap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.measurePreserving_planarSwap

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.integral_planar_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.integral_planar_swap

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.continuous_planarAvg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.continuous_planarAvg

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.cρ_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.cρ_neg

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.integrable_cρ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.integrable_cρ

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.integral_cρ_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.integral_cρ_pos

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.lineTest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.lineTest

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.continuous_lineTest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.continuous_lineTest

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.lineTest_plane' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.lineTest_plane

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.exists_lineTest_supp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.exists_lineTest_supp

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.exists_lineTest_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.exists_lineTest_bound

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.lineProfile' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.lineProfile

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.integral_lineTest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.integral_lineTest

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSepLine
