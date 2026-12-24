/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.RotInvJoin
public import Mathlib

/-!
# Tests for `Scaling.RotInvJoin`

Axiom audit of 3 declarations (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.RotInvJoin

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.EvenStripsHold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.EvenStripsHold

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.pinnedEq_of_evenStrips' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.pinnedEq_of_evenStrips

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.momentRotInv_ising3_of_evenStrips' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.momentRotInv_ising3_of_evenStrips

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.RotInvJoin
