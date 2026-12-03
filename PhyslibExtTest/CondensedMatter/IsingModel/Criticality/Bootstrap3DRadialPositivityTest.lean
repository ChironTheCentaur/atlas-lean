/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DRadialPositivity

/-! Tests: Legendre rows, resonances, `b_4 ≥ 1`, and the `Λ = 7` bound without `c_k` positivity
fields. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DRadialPositivity

open StatMech.Ising.Criticality.Bootstrap3D

/-- `P_2(cos θ) = 3/8 e^{2iθ} + 1/4 + 3/8 e^{-2iθ}`: the middle and top Legendre coefficients. -/
example : legCoeff 2 0 = 1 / 4 ∧ legCoeff 2 2 = 3 / 8 ∧ legCoeff 2 1 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [legCoeff, legAlpha, Nat.choose, Int.even_iff]

/-- `P_2(cos θ) = ∑_m legCoeff 2 m cos(mθ)` (the rows of `legCoeff` are Legendre). -/
example (θ : ℝ) :
    legCoeff 2 2 * Real.cos (2 * θ) + legCoeff 2 0 + legCoeff 2 (-2) * Real.cos (-2 * θ) =
      (3 * Real.cos θ ^ 2 - 1) / 2 := by
  have h2 : legCoeff 2 2 = 3 / 8 := by
    norm_num [legCoeff, legAlpha, Nat.choose, Int.even_iff]
  have h0 : legCoeff 2 0 = 1 / 4 := by
    norm_num [legCoeff, legAlpha, Nat.choose, Int.even_iff]
  have hm : legCoeff 2 (-2) = 3 / 8 := by
    norm_num [legCoeff, legAlpha, Nat.choose, Int.even_iff]
  rw [h2, h0, hm, neg_mul, Real.cos_neg, Real.cos_two_mul]
  ring

/-- The stress tensor point `Δ = 3`, `ℓ = 2` is a Casimir resonance. -/
example : casimirResonant 3 2 := by
  have := casimirResonant_unitarity (ℓ := 2) (by norm_num)
  norm_num at this
  exact this

/-- `b_4 ≥ 1` at the 3D Ising `ε` dimension. -/
example : 1 ≤ casimir3d_b4 (14126 / 10000) 0 :=
  one_le_casimir3d_b4 (Or.inl ⟨rfl, by norm_num⟩)

/-- A formal scalar solution at `Δ = 2` with `c_0 ≥ 0` has `c_0 ≤ c_2`, with no hypothesis. -/
example (F : CasimirFormalBlock 2 0) (h0 : 0 ≤ F.levelSum 0) : F.levelSum 0 ≤ F.levelSum 4 :=
  F.levelSum_zero_le_levelSum_four (Or.inl ⟨rfl, by norm_num⟩) (by norm_num) (by norm_num) h0

/-- The headline bound for solutions without `c_k` positivity fields. -/
example (hP : ∀ ℓ : ℕ, 6 ≤ ℓ → Even ℓ → CasimirFormalB2Exact ℓ)
    (hRP : ∀ ℓ : ℕ, RadialGegenbauerPositivity ℓ)
    (S : Unitary3DCrossingSolution7RP ising3dDeltaSigma) :
    ∃ i : S.ι, S.spin i = 0 ∧ S.dim i < 73 / 50 :=
  let ⟨i, h0, h1, _⟩ := bootstrap3d_ising_lambda7_rp_gap_and_nu_bound hP hRP S
  ⟨i, h0, h1⟩

end PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DRadialPositivity
