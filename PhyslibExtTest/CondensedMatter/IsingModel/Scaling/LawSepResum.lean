/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepResum
public import Mathlib

/-!
# Tests for `Scaling.LawSepResum`

Axiom audit of the headlines (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSepResum

open StatMech.Ising.Scaling.Law.SepBlock

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.torusChar_neg_quadPt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms torusChar_neg_quadPt

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.hasSum_resum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms hasSum_resum

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.hasSum_resum_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms hasSum_resum_pair

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSepResum
