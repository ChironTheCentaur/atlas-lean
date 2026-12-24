/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.FourCurrents.Visits
public import Mathlib

/-!
# Tests for `FourCurrents.Visits`

Axiom audit (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.FourCurrents.Visits

/--
info: 'StatMech.Ising.FourCurrents.pairCount_star' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.FourCurrents.pairCount_star

/--
info: 'StatMech.Ising.FourCurrents.sq_visits_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.FourCurrents.sq_visits_le

end PhyslibExtTest.CondensedMatter.IsingModel.FourCurrents.Visits
