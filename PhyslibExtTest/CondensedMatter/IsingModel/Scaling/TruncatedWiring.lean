/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TruncatedWiring
public import Mathlib

/-!
# Tests for `Scaling.TruncatedWiring`

Necessity control (backs the FALSE plant "truncation difference bound `0`" of the gate): two
levels truncate `z = 2` differently, `truncC 2 2 - truncC 1 2 = 1 ≠ 0`.

Axiom audit of all five theorems.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.TruncatedWiring

open StatMech.Ising.Scaling.SlabInsertion

/-- Control: the truncation levels `1` and `2` differ at `z = 2`. -/
example : truncC 2 (2 : ℂ) - truncC 1 2 ≠ 0 := by
  simp only [truncC, Complex.norm_ofNat]
  norm_num

/--
info: 'StatMech.Ising.Scaling.SlabInsertion.norm_truncC_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_truncC_sub_le

/--
info: 'StatMech.Ising.Scaling.SlabInsertion.cost_of_polar_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cost_of_polar_sub

/--
info: 'StatMech.Ising.Scaling.SlabInsertion.continuous_truncC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms continuous_truncC

/--
info: 'StatMech.Ising.Scaling.SlabInsertion.norm_truncC_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_truncC_le

/--
info: 'StatMech.Ising.Scaling.SlabInsertion.norm_truncC_le_level' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_truncC_le_level

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.TruncatedWiring
