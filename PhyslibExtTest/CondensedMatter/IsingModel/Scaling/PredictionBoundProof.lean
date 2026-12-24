/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.PredictionBoundProof
public import Mathlib

/-!
# Tests for `Scaling.PredictionBoundProof`

Axiom audit (standard axioms only) and a use of the statements.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.PredictionBoundProof

/--
info: 'StatMech.Ising.Scaling.Field.axisAt_le_twoPoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.axisAt_le_twoPoint

/--
info: 'StatMech.Ising.Scaling.Field.exists_prediction_subcritical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.exists_prediction_subcritical

/--
info: 'StatMech.Ising.Scaling.Field.predictionBound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.predictionBound

/--
info: 'StatMech.Ising.Scaling.Field.critical_cube_mul_axis_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.critical_cube_mul_axis_ge

/--
info: 'StatMech.Ising.Scaling.Field.critical_chi_growth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.critical_chi_growth

/--
info: 'StatMech.Ising.Scaling.Field.separated_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.separated_pos

open StatMech.Ising StatMech.Ising.Infrared.SlidingScale MeasureTheory Finset in
/-- The prediction bound with every quantity written out: `∫ σ_0 σ_{n e₀}` in the free state at the
critical point. -/
example : ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 1 ≤ R →
    let g : ℕ → ℝ := fun n =>
      ∫ ω, spin ω (0 : Fin 3 → ℤ) * spin ω ![(n : ℤ), 0, 0] ∂(freeState 3 (betaC 3) 0 : Measure _)
    g (20 * R) * ∑ j ∈ range (R + 1), ((j : ℝ) + 2) * g j ≤ C * (R : ℝ) ^ 2 * g R ^ 2 := by
  obtain ⟨C, hC, h⟩ := Scaling.Field.predictionBound
  refine ⟨C, hC, fun R hR => ?_⟩
  have e : ∀ n : ℕ, ∫ ω, spin ω (0 : Fin 3 → ℤ) * spin ω ![(n : ℤ), 0, 0]
      ∂(freeState 3 (betaC 3) 0 : Measure _) = Scaling.Field.axisG n := fun n => by
    have := integral_spin_mul_spin (Scaling.Transfer.betaC_nonneg 3) (0 : Fin 3 → ℤ)
      ![(n : ℤ), 0, 0]
    rwa [sub_zero] at this
  simp only [e]
  exact h R hR

open MeasureTheory Filter StatMech.Ising.Scaling.Field in
/-- No limit field of the critical 3D Ising model has the covariance of white noise. -/
example {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Test 3 → ℝ)}
    (hφ : Tendsto φ atTop atTop) (hμ : IsFieldLimit φ μ) :
    ¬ ∀ f g : Test 3, ∫ X, X f * X g ∂(μ : Measure (Test 3 → ℝ)) = ∫ y, f y * g y := by
  intro hw
  obtain ⟨f, g, -, -, ⟨δ, hδ, hs⟩, hp⟩ := separated_pos hφ hμ
  have h0 : ∀ y, f y * g y = 0 := fun y => by
    by_contra hne
    have := hs y y (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)
    rw [dist_self] at this
    linarith
  rw [hw f g] at hp
  simp [h0] at hp

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.PredictionBoundProof
