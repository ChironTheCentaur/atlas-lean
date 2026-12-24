/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SpreadDichotomy
public import Mathlib

/-!
# Tests for `Scaling.SpreadDichotomy`

Axiom audit (standard axioms only) and a use of the statements.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.SpreadDichotomy

/--
info: 'StatMech.Ising.Scaling.Field.IsFieldLimit.covariance_eq_of_not_grows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.IsFieldLimit.covariance_eq_of_not_grows

/--
info: 'StatMech.Ising.Scaling.Field.IsFieldLimit.exists_separated_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.IsFieldLimit.exists_separated_pos

/--
info: 'StatMech.Ising.Scaling.Field.IsFieldLimit.grows_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.IsFieldLimit.grows_iff

/--
info: 'StatMech.Ising.Scaling.Field.forall_limit_correlated_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.forall_limit_correlated_iff

/--
info: 'StatMech.Ising.Scaling.Field.exists_spreadScale_window' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.exists_spreadScale_window

open MeasureTheory Filter StatMech.Ising.Scaling.Field in
/-- Both sides of the dichotomy together: every limit field either correlates two tests at positive
distance, or has the covariance of white noise. -/
example {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Test 3 → ℝ)} (h : IsFieldLimit φ μ)
    (hφ : Tendsto φ atTop atTop) :
    (∃ f g : Test 3, (∃ δ > 0, ∀ y z, f y ≠ 0 → g z ≠ 0 → δ ≤ dist y z) ∧
      0 < ∫ X, X f * X g ∂(μ : Measure (Test 3 → ℝ))) ∨
    ∀ f g : Test 3, ∫ X, X f * X g ∂(μ : Measure (Test 3 → ℝ)) = ∫ y, f y * g y := by
  by_cases hg : Grows 3 φ
  · obtain ⟨f, g, -, -, hs, hp⟩ := h.exists_separated_pos (by norm_num) hφ hg
    exact Or.inl ⟨f, g, hs, hp⟩
  · exact Or.inr (h.covariance_eq_of_not_grows (by norm_num) hφ hg)

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.SpreadDichotomy
