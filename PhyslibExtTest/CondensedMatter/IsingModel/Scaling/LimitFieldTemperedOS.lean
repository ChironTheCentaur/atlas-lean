/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LimitFieldTemperedOS
public import Mathlib

/-!
# Tests for `Scaling.LimitFieldTemperedOS`

Axiom audit (standard axioms only) and a use of the statements.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LimitFieldTemperedOS

/--
info: 'StatMech.Ising.Scaling.Field.continuous_testSize' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.continuous_testSize

/--
info: 'StatMech.Ising.Scaling.Field.IsFieldLimit.tempered_euclid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.IsFieldLimit.tempered_euclid

/--
info: 'StatMech.Ising.Scaling.Field.IsFieldLimit.tempered_rp_L2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.IsFieldLimit.tempered_rp_L2

/--
info: 'StatMech.Ising.Scaling.Field.IsFieldLimit.tempered_mixing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.IsFieldLimit.tempered_mixing

/--
info: 'StatMech.Ising.Scaling.Field.CoshBound.abs_schwinger_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.CoshBound.abs_schwinger_le

/--
info: 'StatMech.Ising.Scaling.Field.CoshBound.differentiable_genFun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.CoshBound.differentiable_genFun

/--
info: 'StatMech.Ising.Scaling.Field.limitField_tempered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.limitField_tempered

open MeasureTheory Filter Topology SchwartzMap StatMech.Ising.Scaling.Field

/-- Inside every sequence of scales there are scales with a limit field that is a random tempered
distribution with all the listed properties. -/
example {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) :
    ∃ (K : ℝ) (θ : ℕ → ℕ) (μ : ProbabilityMeasure (Test 3 → ℝ))
      (T : (Test 3 → ℝ) → 𝓢(Fin 3 → ℝ, ℝ) →L[ℝ] ℝ), Tendsto θ atTop atTop ∧
      IsFieldLimit (fun n => ψ (θ n)) μ ∧
      TemperedOSProperties K (μ : Measure (Test 3 → ℝ)) T := by
  obtain ⟨K, -, hK⟩ := limitField_tempered
  obtain ⟨θ, μ, hθ, hμ, -⟩ := exists_limitField_properties hψ
  obtain ⟨T, hT⟩ := hK hμ (hψ.comp hθ)
  exact ⟨K, θ, μ, T, hθ, hμ, hT⟩

/-- The two-point function of Schwartz tests clusters. -/
example {K : ℝ} {μ : Measure (Test 3 → ℝ)} {T : (Test 3 → ℝ) → 𝓢(Fin 3 → ℝ, ℝ) →L[ℝ] ℝ}
    (h : TemperedOSProperties K μ T) (f g : 𝓢(Fin 3 → ℝ, ℝ)) :
    Tendsto (fun b => ∫ X, T X f * T X (compSubConstCLM ℝ b g) ∂μ) (cocompact (Fin 3 → ℝ))
      (𝓝 ((∫ X, T X f ∂μ) * ∫ X, T X g ∂μ)) := by
  simpa using h.clustering 1 1 (fun _ => f) fun _ => g

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LimitFieldTemperedOS
