/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawTwoSepGeom
public import Mathlib

/-!
# Tests for `Scaling.LawTwoSepGeom`

Axiom audit of every theorem of the file (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawTwoSepGeom

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.exists_slotSet_sep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.exists_slotSet_sep

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.le_dist_of_near_slot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.le_dist_of_near_slot

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.IsQiuSide.φ_move' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.IsQiuSide.φ_move

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.IsQiuSide.perp_move' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.IsQiuSide.perp_move

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.IsQiuSide.perp_mem_of_φ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.IsQiuSide.perp_mem_of_φ

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.IsQiuSide.eq_perp_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.IsQiuSide.eq_perp_add

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.IsQiuSide.of_Gb_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.IsQiuSide.of_Gb_ne_zero

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.norm_planar_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.norm_planar_le

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.near_slot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.near_slot

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.abs_glue_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.abs_glue_le

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.clusterSep_of_isQiuSide' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.clusterSep_of_isQiuSide

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.pairFamily_separated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.pairFamily_separated

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawTwoSepGeom
