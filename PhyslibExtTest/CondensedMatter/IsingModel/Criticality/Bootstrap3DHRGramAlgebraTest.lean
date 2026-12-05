/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHRGramAlgebra

/-! Tests: the `d = 3` Verma Gram form, basis independence of `vᵀ G⁻¹ v`, and the bridge to
`RadialGramData`. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DHRGramAlgebra

open StatMech.Ising.Criticality.Bootstrap3D Matrix

/-- Level one for a scalar: `⟨Δ| K_0 P_0 |Δ⟩ = 2Δ`. -/
example (Δ : ℝ) : vermaGram Δ (tensorS 0) [0] default [0] default = 2 * Δ := by
  rw [gram_level_one, isScalarRep_tensorS_zero]
  simp

/-- Level one for a scalar: different directions are orthogonal. -/
example (Δ : ℝ) : vermaGram Δ (tensorS 0) [0] default [1] default = 0 := by
  rw [gram_level_one, isScalarRep_tensorS_zero]
  simp

/-- At `Δ = 1/2` the `P²` state is null. -/
example : ∑ μ : Fin 3, ∑ ρ : Fin 3,
    vermaGram (1 / 2) (tensorS 0) [μ, μ] default [ρ, ρ] default = 0 := by
  rw [gram_PsqNorm _ isScalarRep_tensorS_zero]
  norm_num

/-- At the spin-1 bound `Δ = 2` the divergence `P_μ |μ⟩` is null (conserved current). -/
example : ∑ μ : Fin 3, ∑ ν : Fin 3, vermaGram 2 vectorS [μ] μ [ν] ν = 0 := by
  rw [gram_vector_trace]
  norm_num

/-- The scalar C2 Prop fails at `Δ = 1/4`. -/
example : ¬ VermaGramPositive (1 / 4) 0 :=
  not_vermaGramPositive_scalar (by norm_num) (by norm_num)

/-- Completeness and Verma unitarity give `RadialGegenbauerPositivity` at every spin. -/
example (hC : ∀ ℓ, HRVermaCompleteness ℓ)
    (hU : ∀ (ℓ : ℕ) (Δ : ℝ), ((ℓ = 0 ∧ 1 / 2 < Δ) ∨ (2 ≤ ℓ ∧ Even ℓ ∧ (ℓ : ℝ) + 1 ≤ Δ)) →
      ¬ casimirResonant Δ ℓ → VermaGramPositive Δ ℓ) (ℓ : ℕ) :
    RadialGegenbauerPositivity ℓ :=
  radialGegenbauerPositivity_of_verma (hC ℓ) (hU ℓ)

/-- `B` is unchanged when a family is rescaled by `2`. -/
example (Δ : ℝ) {n k : ℕ} (E : Matrix (VState (Fin 0 → Fin 3) n) (Fin k) ℝ)
    (ω : VState (Fin 0 → Fin 3) n → ℝ) :
    hrB Δ (tensorS 0) (E * (2 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ)) ω =
      hrB Δ (tensorS 0) E ω :=
  hrB_mul _ _ _ _ (by simp) _

end PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DHRGramAlgebra
