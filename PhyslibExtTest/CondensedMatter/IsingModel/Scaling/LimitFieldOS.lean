/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LimitFieldOS
public import Mathlib

/-!
# Tests for `Scaling.LimitFieldOS`

Axiom audit (standard axioms only) and a use of the statements.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LimitFieldOS

/--
info: 'StatMech.Ising.Scaling.Field.IsFieldLimit.rp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.IsFieldLimit.rp

/--
info: 'StatMech.Ising.Scaling.Field.IsFieldLimit.second_moment_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.IsFieldLimit.second_moment_ge

/--
info: 'StatMech.Ising.Scaling.Field.limitField_properties' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.limitField_properties

/--
info: 'StatMech.Ising.Scaling.Field.exists_limitField_properties' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.exists_limitField_properties

/--
info: 'StatMech.Ising.Scaling.Field.exists_correlated_limitField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.exists_correlated_limitField

open StatMech.Ising.Scaling.Field Matrix in
/-- `reflect` in the plane `{z 0 = 1}` is `z 0 ↦ 2 - z 0`. -/
example (f : Test 3) (z : Fin 3 → ℝ) : reflect ![1, 0, 0] 1 f z = f ![2 - z 0, z 1, z 2] := by
  rw [reflect_apply (by simp [dotProduct, Fin.sum_univ_three])]
  congr 1
  funext i
  fin_cases i <;> simp [dotProduct, Fin.sum_univ_three]
  ring

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LimitFieldOS
