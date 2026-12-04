/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DVermaGramPositive

/-! Tests: scalar Verma unitarity at every level above `Δ = 1/2`, its sharpness, and the
polynomial model of the Gram form. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DVermaGramPositive

open StatMech.Ising.Criticality.Bootstrap3D StatMech.Ising.Criticality.Bootstrap3D.VermaPoly
  MvPolynomial Matrix

/-- P39-C2 for the scalar at `Δ = 0.51815` (the 3D Ising `σ`). -/
example : VermaGramPositive (51815 / 100000) 0 :=
  vermaGramPositive_scalar (by norm_num)

/-- The bound is sharp: positivity holds just above `1/2` and fails just below it. -/
example : VermaGramPositive (1 / 2 + 1 / 1000) 0 ∧ ¬ VermaGramPositive (1 / 2 - 1 / 1000) 0 :=
  ⟨vermaGramPositive_scalar (by norm_num),
    not_vermaGramPositive_scalar (by norm_num) (by norm_num)⟩

/-- The polynomial model reproduces #101's level-one entry `⟨Δ| K_0 P_0 |Δ⟩ = 2Δ`. -/
example (Δ : ℝ) : qf Δ (X 0) (X 0) = 2 * Δ := by
  have e := vermaGram_scalar Δ [0] default [0] default
  simp only [wp_cons, wp_nil, mul_one] at e
  rw [← e, gram_level_one, isScalarRep_tensorS_zero]
  simp

/-- The `P²` norm `24 Δ (Δ - 1/2)` through the polynomial model. -/
example (Δ : ℝ) : qf Δ x2 x2 = 24 * Δ * (Δ - 1 / 2) := by
  have h : x2 = x2 ^ 1 * 1 := by ring
  rw [h, qf_diag Δ (isHomogeneous_one _ _) (by simp [lap_apply])
    (isHomogeneous_one _ _) (by simp [lap_apply])]
  have h1 : ff 1 1 = 1 := by rw [← map_one C, ff_C]; simp
  simp [mu, ee, cn, h1]
  ring

/-- The `K`s commute. -/
example (Δ : ℝ) (f : V) : kOp Δ 0 (kOp Δ 2 f) = kOp Δ 2 (kOp Δ 0 f) := kOp_comm Δ 0 2 f

/-- The `Λ = 7` headline with unitarity needed only for spinning operators. -/
example (hP : ∀ ℓ : ℕ, 6 ≤ ℓ → Even ℓ → CasimirFormalB2Exact ℓ)
    (hC : ∀ ℓ : ℕ, HRVermaCompleteness ℓ)
    (hU : ∀ (ℓ : ℕ) (Δ : ℝ), 2 ≤ ℓ → Even ℓ → (ℓ : ℝ) + 1 ≤ Δ →
      ¬ casimirResonant Δ ℓ → VermaGramPositive Δ ℓ)
    (S : Unitary3DCrossingSolution7RP ising3dDeltaSigma) :
    ∃ i : S.ι, S.spin i = 0 ∧ S.dim i < (73 : ℝ) / 50 ∧ 1 / (3 - S.dim i) < (50 : ℝ) / 77 :=
  bootstrap3d_ising_lambda7_verma_gap_and_nu_bound_spinning hP hC hU S

end PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DVermaGramPositive
