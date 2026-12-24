/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawTwoSepAssembly
public import Mathlib

/-!
# Tests for `Scaling.LawTwoSepAssembly`

Axiom audit of every theorem of the file (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawTwoSepAssembly

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.exists_bound_iteratedFDeriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.exists_bound_iteratedFDeriv

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.contDiff_kerScal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.contDiff_kerScal

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.u_mem_of_dyadicBumpC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.u_mem_of_dyadicBumpC

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.gap_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.gap_pos

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.gapShift_relative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.gapShift_relative

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.relative_eq_polar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.relative_eq_polar

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.planeRot_e_coordFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.planeRot_e_coordFrame

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.planeRot_e_diagFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.planeRot_e_diagFrame

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.coordReal_perp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.coordReal_perp

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.diagReal_perp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.diagReal_perp

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.blockFn_qiu_eq_qgProfile' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.blockFn_qiu_eq_qgProfile

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.twoSepIdentity_evenQ_qiu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.twoSepIdentity_evenQ_qiu

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.summable_term_of_isQiuPair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.summable_term_of_isQiuPair

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawTwoSepAssembly
