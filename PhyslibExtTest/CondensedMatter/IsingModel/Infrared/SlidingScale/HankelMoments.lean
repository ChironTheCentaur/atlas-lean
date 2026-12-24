/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Infrared.SlidingScale.HankelMoments
public import Mathlib

/-!
# Tests for `Infrared.SlidingScale.HankelMoments`

Axiom audit (standard axioms only) and a use of the statements.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Infrared.SlidingScale.HankelMoments

/--
info: 'StatMech.Ising.Infrared.SlidingScale.exists_measure_of_hankel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Infrared.SlidingScale.exists_measure_of_hankel

open StatMech.Ising.Infrared.SlidingScale MeasureTheory Finset in
/-- The constant sequence `1` has nonnegative Hankel forms, so it is a moment sequence. -/
example : ∃ μ : Measure unitInterval, IsFiniteMeasure μ ∧
    ∀ n : ℕ, (1 : ℝ) = ∫ x, (x : ℝ) ^ n ∂μ := by
  have h : HankelNonneg fun _ => 1 := fun N c => by
    have : ∑ i ∈ range N, ∑ j ∈ range N, c i * c j * 1 = (∑ i ∈ range N, c i) ^ 2 := by
      simp_rw [mul_one, sq, sum_mul_sum]
    rw [this]; positivity
  exact exists_measure_of_hankel (f := fun _ => 1) (C := 1) (by simp) h h

end PhyslibExtTest.CondensedMatter.IsingModel.Infrared.SlidingScale.HankelMoments
