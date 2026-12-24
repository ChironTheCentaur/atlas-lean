/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.BubbleGrowth
public import Mathlib

/-!
# Tests for `Scaling.BubbleGrowth`

Axiom audit (standard axioms only) and the headline with the growth hypothesis written out.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.BubbleGrowth

/--
info: 'StatMech.Ising.Scaling.Field.exists_bubbleBound_of_growth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.exists_bubbleBound_of_growth

/--
info: 'StatMech.Ising.Scaling.Field.exists_nonGaussian_limitField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.exists_nonGaussian_limitField

open MeasureTheory Filter ProbabilityTheory StatMech.Lattice in
open StatMech.Ising.Scaling StatMech.Ising.Scaling.Field in
/-- The conditional existence statement, with `χ` written out. -/
example (h : ∃ᶠ n : ℕ in atTop, (n : ℝ) ^ (1.51 : ℝ) ≤ ∑ x ∈ symBox 3 n, critG 3 x) :
    ∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure (Test 3 → ℝ)), Tendsto φ atTop atTop ∧
      IsFieldLimit φ μ ∧ ∀ f : Test 3, (∀ y, 0 ≤ f y) → f ≠ 0 →
        ¬ IsGaussian ((μ : Measure (Test 3 → ℝ)).map fun X => X f) :=
  exists_nonGaussian_limitField (ε := 0.01) (by norm_num)
    (by rw [show (3 / 2 + 0.01 : ℝ) = 1.51 by norm_num]; exact h)

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.BubbleGrowth
