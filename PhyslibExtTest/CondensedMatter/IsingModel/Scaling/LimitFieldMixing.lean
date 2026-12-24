/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LimitFieldMixing
public import Mathlib

/-!
# Tests for `Scaling.LimitFieldMixing`

Axiom audit (standard axioms only) and a use of the statements.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LimitFieldMixing

/--
info: 'StatMech.Ising.Scaling.Field.span_lipCyl_dense' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.span_lipCyl_dense

/--
info: 'StatMech.Ising.Scaling.Field.IsFieldLimit.mixing_L2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.IsFieldLimit.mixing_L2

/--
info: 'StatMech.Ising.Scaling.Field.IsFieldLimit.mixing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.IsFieldLimit.mixing

/--
info: 'StatMech.Ising.Scaling.Field.IsFieldLimit.moment_clustering' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.IsFieldLimit.moment_clustering

/--
info: 'StatMech.Ising.Scaling.Field.IsFieldLimit.ergodic_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.IsFieldLimit.ergodic_shift

open MeasureTheory Filter Topology StatMech.Ising.Scaling.Field
open StatMech.Ising.Scaling.AngularInduction

/-- Inside every sequence of scales there are scales with a limit field that has the properties of
`OSProperties` and is mixing. -/
example {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) :
    ∃ (θ : ℕ → ℕ) (μ : ProbabilityMeasure (Test 3 → ℝ)), Tendsto θ atTop atTop ∧
      IsFieldLimit (fun n => ψ (θ n)) μ ∧ OSProperties (μ : Measure (Test 3 → ℝ)) ∧
      ∀ S T : Set (Test 3 → ℝ), MeasurableSet S → MeasurableSet T →
        Tendsto (fun b => (μ : Measure (Test 3 → ℝ)).real (S ∩ shift b ⁻¹' T))
          (cocompact (Fin 3 → ℝ))
          (𝓝 ((μ : Measure (Test 3 → ℝ)).real S * (μ : Measure (Test 3 → ℝ)).real T)) := by
  obtain ⟨θ, μ, hθ, hμ, hos⟩ := exists_limitField_properties hψ
  exact ⟨θ, μ, hθ, hμ, hos, fun S T hS hT => hμ.mixing (hψ.comp hθ) hS hT⟩

/-- The two-point function clusters: far away tests become uncorrelated. -/
example {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Test 3 → ℝ)} (h : IsFieldLimit φ μ)
    (hφ : Tendsto φ atTop atTop) (f g : Test 3) :
    Tendsto (fun b => ∫ X, X f * X (translate b g) ∂(μ : Measure (Test 3 → ℝ)))
      (cocompact (Fin 3 → ℝ)) (𝓝 ((∫ X, X f ∂(μ : Measure (Test 3 → ℝ))) *
        ∫ X, X g ∂(μ : Measure (Test 3 → ℝ)))) := by
  simpa using h.moment_clustering hφ (fun _ : Fin 1 => f) fun _ : Fin 1 => g

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LimitFieldMixing
