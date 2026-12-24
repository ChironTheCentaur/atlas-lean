/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LipschitzCovariance
public import Mathlib

/-!
# Tests for `Scaling.LipschitzCovariance`

Axiom audit (standard axioms only) and a use of the statements.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LipschitzCovariance

/--
info: 'StatMech.Ising.Scaling.Field.expJ_fkg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.expJ_fkg

/--
info: 'StatMech.Ising.Scaling.Field.abs_expJ_cov_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.abs_expJ_cov_le

/--
info: 'StatMech.Ising.Scaling.Field.tendsto_boxExp_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.tendsto_boxExp_continuous

/--
info: 'StatMech.Ising.Scaling.Field.integral_spin_freeState' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.integral_spin_freeState

/--
info: 'StatMech.Ising.Scaling.Field.freeState_abs_cov_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.freeState_abs_cov_le

open MeasureTheory StatMech.Lattice StatMech.ConfigSpace StatMech.Ising
open StatMech.Ising.Scaling.LatticeReflection StatMech.Ising.Scaling.Transfer
open StatMech.Ising.Scaling.Field

/-- For two single spins the inequality is an equality of the form `|a| ≤ a`: the covariance of
`σ_x` and `σ_y` is nonnegative. -/
example (x y : Site 3) :
    |∫ ω, spin ω x * spin ω y ∂(critFree 3) -
      (∫ ω, spin ω x ∂(critFree 3)) * ∫ ω, spin ω y ∂(critFree 3)| ≤
      ∫ ω, spin ω x * spin ω y ∂(critFree 3) := by
  have := freeState_abs_cov_le (betaC_nonneg 3) (A := {x}) (B := {y}) (a := 1) (b := 1)
    (continuous_spin_apply x) (continuous_spin_apply y) (fun ω ω' => by simp) fun ω ω' => by simp
  simpa using this

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LipschitzCovariance
