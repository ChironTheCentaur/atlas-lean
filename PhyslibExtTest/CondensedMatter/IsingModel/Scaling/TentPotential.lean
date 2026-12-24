/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TentPotential
public import Mathlib

/-!
# Tests for `Scaling.TentPotential`

Axiom audit (standard axioms only) and a use of the statements.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.TentPotential

/--
info: 'StatMech.Ising.Scaling.Field.sum_abs_tau_second_diff_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.sum_abs_tau_second_diff_le

/--
info: 'StatMech.Ising.Scaling.Field.abs_pot_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.abs_pot_le

/--
info: 'StatMech.Ising.Scaling.Field.abs_pot_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.abs_pot_sub_le

/--
info: 'StatMech.Ising.Scaling.Field.abs_pot_second_diff_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.abs_pot_second_diff_le

open StatMech.Ising.Scaling.Field in
/-- The tent of width `2`: `1 / 2` at `0`, `1 / 4` at `1`, `0` at `2`. -/
example : tau 2 0 = 1 / 2 ∧ tau 2 1 = 1 / 4 ∧ tau 2 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [tau]

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.TentPotential
