/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawOffsetTests
public import Mathlib

/-!
# Tests for `Scaling.LawOffsetTests`

Axiom audit of the headlines (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawOffsetTests

open StatMech.Ising.Scaling.LawL4

/--
info: 'StatMech.Ising.Scaling.LawL4.continuous_offU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms continuous_offU

/--
info: 'StatMech.Ising.Scaling.LawL4.offU_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms offU_eq

/--
info: 'StatMech.Ising.Scaling.LawL4.offU_eq_translate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms offU_eq_translate

/--
info: 'StatMech.Ising.Scaling.LawL4.supCont_offTest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms supCont_offTest

/--
info: 'StatMech.Ising.Scaling.LawL4.eventually_clampBox_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eventually_clampBox_eq

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawOffsetTests
