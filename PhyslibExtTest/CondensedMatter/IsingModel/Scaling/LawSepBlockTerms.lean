/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepBlockTerms
public import Mathlib

/-!
# Tests for `Scaling.LawSepBlockTerms`

Axiom audit of the headlines (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSepBlockTerms

open StatMech.Ising.Scaling.Law.SepBlock

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.offsetTests' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms offsetTests

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.triForm_eq_sep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms triForm_eq_sep

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.triForm_coeff_eq_sep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms triForm_coeff_eq_sep

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSepBlockTerms
