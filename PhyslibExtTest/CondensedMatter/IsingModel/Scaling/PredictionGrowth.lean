/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.PredictionGrowth
public import Mathlib

/-!
# Tests for `Scaling.PredictionGrowth`

Axiom audit (standard axioms only) and a use of the statements.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.PredictionGrowth

/--
info: 'StatMech.Ising.Scaling.Field.chi_le_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.chi_le_weighted

/--
info: 'StatMech.Ising.Scaling.Field.cube_mul_axis_ge_of_prediction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.cube_mul_axis_ge_of_prediction

/--
info: 'StatMech.Ising.Scaling.Field.chi_growth_of_prediction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.chi_growth_of_prediction

/--
info: 'StatMech.Ising.Scaling.Field.separated_pos_of_prediction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.separated_pos_of_prediction

open MeasureTheory Filter StatMech.Ising.Scaling.Field in
/-- Given the prediction bound, no limit field has the covariance of white noise. -/
example (h : PredictionBound) {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Test 3 → ℝ)}
    (hφ : Tendsto φ atTop atTop) (hμ : IsFieldLimit φ μ) :
    ¬ ∀ f g : Test 3, ∫ X, X f * X g ∂(μ : Measure (Test 3 → ℝ)) = ∫ y, f y * g y := by
  intro hw
  obtain ⟨f, g, -, -, ⟨δ, hδ, hs⟩, hp⟩ := separated_pos_of_prediction h hφ hμ
  have h0 : ∀ y, f y * g y = 0 := fun y => by
    by_contra hne
    have := hs y y (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)
    rw [dist_self] at this
    linarith
  rw [hw f g] at hp
  simp [h0] at hp

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.PredictionGrowth
