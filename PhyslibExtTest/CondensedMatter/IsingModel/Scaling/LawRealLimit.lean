/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawRealLimit
public import Mathlib

/-!
# Tests for `Scaling.LawRealLimit`

Necessity control (backs the FALSE plant "the truncation at a FIXED level converges to the
identity" of the gate): `truncC 1 2 = 1 ≠ 2`, so `L ↦ truncC 1 z` does not tend to `z`.

Axiom audit of the headlines.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawRealLimit

open StatMech.Ising.Scaling.Law StatMech.Ising.Scaling.LawPairing StatMech.Ising.Scaling.SlabInsertion

/-- Control: a fixed level `1` does not leave `2` unchanged. -/
example : truncC 1 (2 : ℂ) ≠ 2 := by
  intro h
  have := congrArg Complex.re h
  simp [truncC] at this

/--
info: 'StatMech.Ising.Scaling.LawPairing.eLpNorm_triple_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eLpNorm_triple_le

/--
info: 'StatMech.Ising.Scaling.LawPairing.integrable_triple' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms integrable_triple

/--
info: 'StatMech.Ising.Scaling.LawPairing.norm_integral_triple_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_integral_triple_le

/--
info: 'StatMech.Ising.Scaling.LawPairing.norm_lawB_truncSlab_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_lawB_truncSlab_le

/--
info: 'StatMech.Ising.Scaling.LawPairing.tendsto_lawB_truncSlab' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms tendsto_lawB_truncSlab

/--
info: 'StatMech.Ising.Scaling.LawPairing.tendsto_tsum_lawB_truncSlab' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms tendsto_tsum_lawB_truncSlab

/--
info: 'StatMech.Ising.Scaling.LawPairing.tendsto_pairing_lawChartPairing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms tendsto_pairing_lawChartPairing

/--
info: 'StatMech.Ising.Scaling.Law.tendsto_truncC_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms tendsto_truncC_nat

/--
info: 'StatMech.Ising.Scaling.Law.tendsto_truncBlocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms tendsto_truncBlocks

/--
info: 'StatMech.Ising.Scaling.Law.tendsto_pairing_truncBlocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms tendsto_pairing_truncBlocks

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawRealLimit
