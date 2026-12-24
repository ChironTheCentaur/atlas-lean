/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawStationary
public import Mathlib

/-!
# Tests for `Scaling.LawStationary`

Axiom audit of the headlines (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawStationary

open StatMech.Ising.Scaling.LawPairing

/--
info: 'StatMech.Ising.Scaling.LawPairing.isingMoment_congr_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms isingMoment_congr_radius

/--
info: 'StatMech.Ising.Scaling.LawPairing.isingMoment_translate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms isingMoment_translate

/--
info: 'StatMech.Ising.Scaling.LawPairing.isingMoment_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms isingMoment_sub_le

/--
info: 'StatMech.Ising.Scaling.LawPairing.tendsto_isingMoment_of_unif' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms tendsto_isingMoment_of_unif

/--
info: 'StatMech.Ising.Scaling.LawPairing.slabIdx' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms slabIdx

/--
info: 'StatMech.Ising.Scaling.LawPairing.triForm_monoFun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms triForm_monoFun

/--
info: 'StatMech.Ising.Scaling.LawPairing.SlabApprox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms SlabApprox

/--
info: 'StatMech.Ising.Scaling.LawPairing.triForm_eq_isingMoment_of_approx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms triForm_eq_isingMoment_of_approx

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawStationary
