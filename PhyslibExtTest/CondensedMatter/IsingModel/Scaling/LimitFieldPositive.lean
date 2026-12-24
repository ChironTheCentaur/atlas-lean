/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LimitFieldPositive
public import Mathlib

/-!
# Tests for `Scaling.LimitFieldPositive`

Axiom audit (standard axioms only) and a use of the statements.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LimitFieldPositive

/--
info: 'StatMech.Ising.Scaling.Field.covariance_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.covariance_ge

/--
info: 'StatMech.Ising.Scaling.Field.covariance_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.covariance_pos

open MeasureTheory Filter StatMech.Ising.Scaling.Field StatMech.Ising.Scaling.Transfer in
/-- A nonzero nonnegative test has positive variance in every limit field. -/
example {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Test 3 → ℝ)} (hμ : IsFieldLimit φ μ)
    (hφ : Tendsto φ atTop atTop) (f : Test 3) (hf0 : ∀ y, 0 ≤ f y) (hf : f ≠ 0) :
    0 < ∫ X, X f * X f ∂(μ : Measure (Test 3 → ℝ)) :=
  covariance_pos hμ hφ f f hf0 hf0 hf hf

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LimitFieldPositive
