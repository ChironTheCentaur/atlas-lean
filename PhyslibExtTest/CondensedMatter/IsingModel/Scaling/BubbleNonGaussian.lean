/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.BubbleNonGaussian
public import Mathlib

/-!
# Tests for `Scaling.BubbleNonGaussian`

Axiom audit (standard axioms only) and the headline with the hypothesis written out.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.BubbleNonGaussian

/--
info: 'StatMech.Ising.Scaling.Field.exists_fourth_cumulant_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.exists_fourth_cumulant_le

/--
info: 'StatMech.Ising.Scaling.Field.integral_pow_four_gaussianReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.integral_pow_four_gaussianReal

/--
info: 'StatMech.Ising.Scaling.Field.not_isGaussian_of_bubbleBound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.not_isGaussian_of_bubbleBound

open MeasureTheory Filter ProbabilityTheory StatMech.Lattice in
open StatMech.Ising.Scaling StatMech.Ising.Scaling.Field in
/-- The conditional statement, with the bubble bound written out. -/
example {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Test 3 → ℝ)} (hμ : IsFieldLimit φ μ)
    (hφ : Tendsto φ atTop atTop)
    (hB : ∃ C : ℝ, ∀ j, ((φ j : ℕ) : ℝ) ^ 3 * ∑ x ∈ symBox 3 (φ j), critG 3 x ^ 2 ≤
      C * (∑ x ∈ symBox 3 (φ j), critG 3 x) ^ 2)
    (f : Test 3) (hf0 : ∀ y, 0 ≤ f y) (hf : f ≠ 0) :
    ¬ IsGaussian ((μ : Measure (Test 3 → ℝ)).map fun X => X f) :=
  hB.elim fun C h =>
    not_isGaussian_of_bubbleBound hμ hφ ⟨C, (Eventually.of_forall h).frequently⟩ hf0 hf

/-- The fourth moment of the standard Gaussian law is `3`. -/
example : ∫ x, x ^ 4 ∂(ProbabilityTheory.gaussianReal 0 1) = 3 := by
  rw [StatMech.Ising.Scaling.Field.integral_pow_four_gaussianReal]; norm_num

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.BubbleNonGaussian
