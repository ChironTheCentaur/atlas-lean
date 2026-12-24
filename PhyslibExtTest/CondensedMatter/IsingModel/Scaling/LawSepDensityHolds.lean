/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepDensityHolds
public import Mathlib

/-!
# Tests for `Scaling.LawSepDensityHolds`

Axiom audit of 2 declarations (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSepDensityHolds


/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.isSepDensity_S' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.isSepDensity_S

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.isSepDensity_S'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.isSepDensity_S'

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSepDensityHolds
