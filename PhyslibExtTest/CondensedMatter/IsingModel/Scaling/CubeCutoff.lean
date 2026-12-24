/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.CubeCutoff
public import Mathlib

/-!
# Tests for `Scaling.CubeCutoff`

Axiom audit (standard axioms only) and a use of the statements.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.CubeCutoff

/--
info: 'StatMech.Ising.Scaling.Field.abs_bump_second_diff_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.abs_bump_second_diff_le

/--
info: 'StatMech.Ising.Scaling.Field.abs_cubeCut_second_diff_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.abs_cubeCut_second_diff_le

/--
info: 'StatMech.Ising.Scaling.Field.abs_scaleOp_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.abs_scaleOp_mul_le

open StatMech.Ising.Scaling.Field in
/-- The profile is `1`, `1 / 2` and `0` at `0`, `1 / 2` and `1`. -/
example : bump 0 = 1 ∧ bump (1 / 2) = 1 / 2 ∧ bump 1 = 0 := by
  refine ⟨bump_of_nonpos le_rfl, ?_, bump_of_one_le le_rfl⟩
  norm_num [bump, posSq]

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.CubeCutoff
