/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.MirrorSum

/-! Tests for `MirrorSum` (rung M4a): the diagonal of two copies of `ℂ`, a necessity control for
the positivity hypothesis, and the axiom audit of the headlines. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.MirrorSum

open StatMech.Ising.Scaling.MirrorSum StatMech.Ising.Scaling.OddOrder

/-- The diagonal acts coordinatewise. -/
example (v : PiLp 2 fun _ : Fin 2 => ℂ) (i : Fin 2) :
    diag (fun _ : Fin 2 => (2 : ℂ) • (1 : ℂ →L[ℂ] ℂ)) v i = 2 * v i := by
  simp

/-- Necessity control: `-1` is not a positive operator, so `diag_spec` needs `0 ≤ S i`. -/
example : ¬ (0 : ℂ →L[ℂ] ℂ) ≤ -1 := by
  intro h
  exact one_ne_zero (le_antisymm (neg_nonneg.1 h) zero_le_one)

/--
info: 'StatMech.Ising.Scaling.MirrorSum.cfc_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cfc_diag

/--
info: 'StatMech.Ising.Scaling.MirrorSum.diag_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms diag_spec

/--
info: 'StatMech.Ising.Scaling.MirrorSum.stripVector_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms stripVector_inj

/--
info: 'StatMech.Ising.Scaling.MirrorSum.sum_inputs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms sum_inputs

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.MirrorSum
