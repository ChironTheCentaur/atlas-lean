/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHRCompleteness

/-! Tests: the three-point Ward ket, the pinned external state, and the level-2 certificate. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DHRCompleteness

open StatMech.Ising.Criticality.Bootstrap3D StatMech.Ising.Criticality.Bootstrap3D.VermaPoly
  MvPolynomial

/-- The Ward identity at the 3D Ising `σ`, level `2 → 4`, direction `x = e₃`. -/
example (μ : Fin 3) :
    kOp (51815 / 100000) μ (wardKet e3 (51815 / 100000) 4) =
      wardR e3 μ * wardKet e3 (51815 / 100000) 2 :=
  kOp_wardKet e3 (by norm_num) μ 2

/-- The Ward ket starts at `1`, and odd levels vanish. -/
example (Δ : ℝ) (x : Fin 3 → ℝ) : wardKet x Δ 0 = 1 ∧ wardKet x Δ 1 = 0 :=
  ⟨wardKet_zero x Δ, wardKet_one x Δ⟩

/-- Level-2 sector norms at `Δ = 1`: `B_{2,0} = 1/3`, `B_{2,2} = 2/3`. -/
example : qf 1 (wardP20 1) (wardP20 1) = 1 / 3 ∧ qf 1 (wardP22 1) (wardP22 1) = 2 / 3 := by
  rw [qf_wardP20 (by norm_num), qf_wardP22 (by norm_num)]
  norm_num

/-- The level-2 certificate: every Casimir equation within levels `≤ 2` holds. -/
example (m : ℤ) : casEqn (51815 / 100000) 0 (wardRowTwo (51815 / 100000)) 2 m = 0 :=
  casEqn_wardRowTwo (by norm_num) 2 m (by norm_num)

/-- The scalar completeness Prop of #101 from the pinned Casimir Ward identity. -/
example (hW : HRWardCompleteness0) : HRVermaCompleteness 0 :=
  hrVermaCompleteness_zero_of_ward hW

/-- The `Λ = 7` headline with the scalar inputs reduced to `HRWardCompleteness0`. -/
example (hP : ∀ ℓ : ℕ, 6 ≤ ℓ → Even ℓ → CasimirFormalB2Exact ℓ)
    (hW : HRWardCompleteness0)
    (hC : ∀ ℓ : ℕ, 2 ≤ ℓ → HRVermaCompleteness ℓ)
    (hU : ∀ (ℓ : ℕ) (Δ : ℝ), 2 ≤ ℓ → Even ℓ → (ℓ : ℝ) + 1 ≤ Δ →
      ¬ casimirResonant Δ ℓ → VermaGramPositive Δ ℓ)
    (S : Unitary3DCrossingSolution7RP ising3dDeltaSigma) :
    ∃ i : S.ι, S.spin i = 0 ∧ S.dim i < (73 : ℝ) / 50 ∧
      1 / (3 - S.dim i) < (50 : ℝ) / 77 :=
  bootstrap3d_ising_lambda7_ward_gap_and_nu_bound hP hW hC hU S

end PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DHRCompleteness
