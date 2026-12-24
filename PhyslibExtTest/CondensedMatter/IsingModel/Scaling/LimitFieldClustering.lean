/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LimitFieldClustering
public import Mathlib

/-!
# Tests for `Scaling.LimitFieldClustering`

Axiom audit (standard axioms only) and a use of the statements.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LimitFieldClustering

/--
info: 'StatMech.Ising.Scaling.Field.IsFieldLimit.abs_cov_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.IsFieldLimit.abs_cov_le

/--
info: 'StatMech.Ising.Scaling.Field.exists_critG_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.exists_critG_le

/--
info: 'StatMech.Ising.Scaling.Field.exists_covariance_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.exists_covariance_le

/--
info: 'StatMech.Ising.Scaling.Field.exists_cov_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.exists_cov_le

open StatMech.Ising.Scaling.Field

/-- `v ↦ v 0` is Lipschitz with constant `1` in the sense used here, and a constant is not needed
for constant functions: the hypothesis `LipOne` is not vacuous. -/
example : LipOne (k := 2) 1 fun v => v 0 := fun u v => by
  rw [one_mul, Fin.sum_univ_two]; linarith [abs_nonneg (u 1 - v 1)]

example : ¬ LipOne (k := 1) 1 fun v => 2 * v 0 := fun h => by
  have := h (fun _ => 1) 0; norm_num at this

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LimitFieldClustering
