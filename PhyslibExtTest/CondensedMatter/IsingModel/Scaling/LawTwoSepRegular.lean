/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawTwoSepRegular
public import Mathlib

/-!
# Tests for `Scaling.LawTwoSepRegular`

Axiom audit of every theorem of the file (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawTwoSepRegular

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.contDiff_integral_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.contDiff_integral_mul

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.exists_regular_smoothKer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.exists_regular_smoothKer

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.contDiff_quad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.contDiff_quad

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.contDiff_move' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.contDiff_move

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.contDiff_of_additive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.contDiff_of_additive

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.contDiff_pairFamily' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.contDiff_pairFamily

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.sepConf_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.sepConf_eq_integral

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.continuous_baseTest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.continuous_baseTest

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.hasCompactSupport_baseTest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.hasCompactSupport_baseTest

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.pairKer_eq_smoothKer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.pairKer_eq_smoothKer

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.blockFn_eq_integral_of_smoothKer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.blockFn_eq_integral_of_smoothKer

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawTwoSepRegular
