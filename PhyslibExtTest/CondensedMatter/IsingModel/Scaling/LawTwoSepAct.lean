/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawTwoSepAct
public import Mathlib

/-!
# Tests for `Scaling.LawTwoSepAct`

Axiom audit of every declaration (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawTwoSepAct

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.pairTests' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.pairTests

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.pairMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.pairMap

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.pairTests_pairMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.pairTests_pairMap

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.continuous_pairMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.continuous_pairMap

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.injective_pairMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.injective_pairMap

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.measurePreserving_pairMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.measurePreserving_pairMap

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.pairMap_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.pairMap_add

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.integral_pairTests' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.integral_pairTests

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.integrable_pairTests' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.integrable_pairTests

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.signedPermR_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.signedPermR_add

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.tau_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.tau_add

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.measurePreserving_tau' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.measurePreserving_tau

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.tendsto_form_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.tendsto_form_comp

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.supportedIn_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.supportedIn_sub

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.lawRS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.lawRS

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.halfCls' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.halfCls

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.monoHalf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.monoHalf

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.MomentAct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.MomentAct

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.PosApprox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.PosApprox

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.tendsto_halfCls_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.tendsto_halfCls_mono

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.MomentAct.pairing_eq_isingMoment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.MomentAct.pairing_eq_isingMoment

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.MomentAct.pairing_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.MomentAct.pairing_eq_integral

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawTwoSepAct
