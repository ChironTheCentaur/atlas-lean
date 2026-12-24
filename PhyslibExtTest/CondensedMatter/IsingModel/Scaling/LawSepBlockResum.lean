/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepBlockResum
public import Mathlib

/-!
# Tests for `Scaling.LawSepBlockResum`

Axiom audit of the headlines (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSepBlockResum

open StatMech.Ising.Scaling.Law.SepBlock

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.torusChar_quadPt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms torusChar_quadPt

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.iter_square_eq_torusCoeff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms iter_square_eq_torusCoeff

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.torusCoeff_integral_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms torusCoeff_integral_swap

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.measurable_outerKernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms measurable_outerKernel

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.norm_outerKernel_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_outerKernel_le

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.triForm_offset_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms triForm_offset_eq

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.hasSum_triForm_block' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms hasSum_triForm_block

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSepBlockResum
