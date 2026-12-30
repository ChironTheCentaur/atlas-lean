/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LimitFieldLaw
public import Mathlib

/-!
# Tests for `Scaling.LimitFieldLaw`

Axiom audit (standard axioms only) and a use of the statements.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LimitFieldLaw

/--
info: 'StatMech.Ising.Scaling.Field.IsFieldLimit.ae_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.IsFieldLimit.ae_linear

/--
info: 'StatMech.Ising.Scaling.Field.IsFieldLimit.integral_cosh_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.IsFieldLimit.integral_cosh_le

/--
info: 'StatMech.Ising.Scaling.Field.IsFieldLimit.tendsto_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.IsFieldLimit.tendsto_moment

/--
info: 'StatMech.Ising.Scaling.Field.IsFieldLimit.map_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.IsFieldLimit.map_neg

/--
info: 'StatMech.Ising.Scaling.Field.IsFieldLimit.map_euclid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.IsFieldLimit.map_euclid

open StatMech.Ising.Scaling.Field in
/-- The identity motion acts trivially on tests. -/
example (hO : StatMech.Ising.Scaling.Transfer.IsOrth (1 : Matrix (Fin 3) (Fin 3) ℝ)) (f : Test 3) :
    euclid hO 0 f = f := by
  ext z
  rw [euclid_apply, Matrix.transpose_one, Matrix.one_mulVec, sub_zero]

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LimitFieldLaw
