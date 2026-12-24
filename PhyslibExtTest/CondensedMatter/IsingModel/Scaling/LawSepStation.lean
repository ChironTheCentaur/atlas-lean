/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepStation
public import Mathlib

/-!
# Tests for `Scaling.LawSepStation`

Axiom audit of the headlines (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSepStation

open StatMech.Ising.Scaling.Law.SepBlock

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.outerKernel_diag_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms outerKernel_diag_eq

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.outerKernel_diag_eq_of_sep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms outerKernel_diag_eq_of_sep

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.integral_block_value_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms integral_block_value_eq

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.sepBlockIdentity_of_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms sepBlockIdentity_of_hasSum

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.sepBlockIdentity_of_sep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms sepBlockIdentity_of_sep

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSepStation
