/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LimitFieldGlobalBound
public import Mathlib

/-!
# Tests for `Scaling.LimitFieldGlobalBound`

Axiom audit (standard axioms only) and a use of the statements.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LimitFieldGlobalBound

/--
info: 'StatMech.Ising.Scaling.Field.exists_second_moment_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.exists_second_moment_le

/--
info: 'StatMech.Ising.Scaling.Field.IsFieldLimit.even_moment_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.IsFieldLimit.even_moment_le

/--
info: 'StatMech.Ising.Scaling.Field.exists_even_moment_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.exists_even_moment_le

open MeasureTheory Filter Topology StatMech.Ising.Scaling.Field
open StatMech.Ising.Scaling.AngularInduction

/-- The fourth moment of a nonnegative test is at most three times the square of its variance. -/
example {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Test 3 → ℝ)} (h : IsFieldLimit φ μ)
    (hφ : Tendsto φ atTop atTop) (f : Test 3) (hf : ∀ y, 0 ≤ f y) :
    ∫ X, X f ^ 4 ∂(μ : Measure (Test 3 → ℝ)) ≤
      3 * (∫ X, X f ^ 2 ∂(μ : Measure (Test 3 → ℝ))) ^ 2 := by
  have h1 := h.even_moment_le two_lt_three hφ f 2
  have h2 : (sumAbs fun _ : Fin 1 => f) = f := by
    ext y; simp [sumAbs_apply, abs_of_nonneg (hf y)]
  rw [h2] at h1
  exact h1

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LimitFieldGlobalBound
