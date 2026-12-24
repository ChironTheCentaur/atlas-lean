/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LimitFieldSchwinger
public import Mathlib

/-!
# Tests for `Scaling.LimitFieldSchwinger`

Axiom audit (standard axioms only) and a use of the statements.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LimitFieldSchwinger

/--
info: 'StatMech.Ising.Scaling.Field.dampedOp_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.dampedOp_moment

/--
info: 'StatMech.Ising.Scaling.Field.limitField_schwinger' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.limitField_schwinger

open MeasureTheory Filter SchwartzMap StatMech.Ising.Scaling.Field StatMech.SchwartzKernel

/-- Inside every sequence of scales there is a limit field whose two-point function is a nonzero
tempered distribution on `(ℝ³)²`, with the bound for `k = 2`. -/
example {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) :
    ∃ (α : ℝ) (θ : ℕ → ℕ) (μ : ProbabilityMeasure (Test 3 → ℝ))
      (S₂ : 𝓢(Fin 2 → Fin 3 → ℝ, ℝ) →L[ℝ] ℝ), IsFieldLimit (fun n => ψ (θ n)) μ ∧ S₂ ≠ 0 ∧
      ∀ F, |S₂ F| ≤ α * 2 ^ 26 * schwartzNorm 48 F := by
  obtain ⟨K, -, hK⟩ := limitField_tempered
  obtain ⟨α, -, hα⟩ := limitField_schwinger
  obtain ⟨θ, μ, hθ, hμ, -⟩ := exists_limitField_properties hψ
  obtain ⟨T, hT⟩ := hK hμ (hψ.comp hθ)
  obtain ⟨S, hS, hb⟩ := hα hμ (hψ.comp hθ) T hT.version
  refine ⟨α, θ, μ, S 2, hμ, fun h0 => ?_, fun F => by simpa using hb 2 F⟩
  obtain ⟨f, hf⟩ := hT.nonzero
  have h1 := hS 2 fun _ => f
  rw [h0] at h1
  simp only [zero_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
  linarith

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LimitFieldSchwinger
