/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Infrared.SlidingScale.ScaleSum
public import Mathlib

/-!
# Tests for `Infrared.SlidingScale.ScaleSum`

Axiom audit (standard axioms only) and a use of the statements.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Infrared.SlidingScale.ScaleSum

/--
info: 'StatMech.Ising.Infrared.SlidingScale.sum_increment_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Infrared.SlidingScale.sum_increment_le

/--
info: 'StatMech.Ising.Infrared.SlidingScale.sum_scaleMult_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Infrared.SlidingScale.sum_scaleMult_sq_le

/--
info: 'StatMech.Ising.Infrared.SlidingScale.exists_sum_scales_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Infrared.SlidingScale.exists_sum_scales_le

open StatMech.Ising.Infrared.SlidingScale Finset in
/-- The increments of `n ↦ n²` are the odd numbers. -/
example (s : ℕ) : increment (fun n => (n : ℝ) ^ 2) (s + 1) = 2 * s + 1 := by
  simp only [increment_succ]; push_cast; ring

open StatMech.Ising.Infrared.SlidingScale in
/-- At zero momentum the symbol vanishes and every multiplier is `1`. -/
example (s : ℕ) : scaleMult s (0 : Fin 3 → ℝ) = 1 := by simp [scaleMult, latSymbol]

end PhyslibExtTest.CondensedMatter.IsingModel.Infrared.SlidingScale.ScaleSum
