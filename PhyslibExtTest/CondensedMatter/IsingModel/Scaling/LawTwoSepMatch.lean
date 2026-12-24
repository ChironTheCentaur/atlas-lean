/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawTwoSepMatch
public import Mathlib

/-!
# Tests for `Scaling.LawTwoSepMatch`

Axiom audit of every theorem of the file (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawTwoSepMatch

/--
info: 'StatMech.Ising.Scaling.SepDensity.isSepDensity_comp_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.SepDensity.isSepDensity_comp_equiv

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.PosMap.integral_eq_integral_fiber' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.PosMap.integral_eq_integral_fiber

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.integral_halves' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.integral_halves

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.slotEquiv_blkL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.slotEquiv_blkL

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.slotEquiv_blkR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.slotEquiv_blkR

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.slotEquiv_outL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.slotEquiv_outL

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.slotEquiv_outR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.slotEquiv_outR

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.integrable_evenQr_integrand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.integrable_evenQr_integrand

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.twoPoint_comp_slotEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.twoPoint_comp_slotEquiv

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.prod_twoTests_slotEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.prod_twoTests_slotEquiv

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.sepConf_zero_eq_evenQr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.sepConf_zero_eq_evenQr

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawTwoSepMatch
