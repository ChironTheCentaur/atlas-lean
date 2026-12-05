/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DVermaGramSpinning

/-! Tests: spinning Verma unitarity above `Δ = ℓ + 1`, the level-one eigenvalue bound, the
bridge to #101's Gram form, and the `Λ = 7` headline with no unitarity hypothesis. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DVermaGramSpinning

open StatMech.Ising.Criticality.Bootstrap3D StatMech.Ising.Criticality.Bootstrap3D.VermaSpin
  StatMech.Ising.Criticality.Bootstrap3D.VermaPoly MvPolynomial Matrix

/-- P39-C2 for the stress tensor (`ℓ = 2`) just above its unitarity bound `Δ = 3`. -/
example : VermaGramPositive (3 + 1 / 1000) 2 :=
  vermaGramPositive_spin (by norm_num)

/-- Every even spin of the `Λ = 7` spectrum, at any `Δ > ℓ + 1`. -/
example (ℓ : ℕ) (Δ : ℝ) (h : (ℓ : ℝ) + 1 < Δ) : VermaGramPositive Δ ℓ :=
  vermaGramPositive_spin h

/-- #102's spinning hypothesis `hU`, in its exact form. -/
example : ∀ (ℓ : ℕ) (Δ : ℝ), 2 ≤ ℓ → Even ℓ → (ℓ : ℝ) + 1 ≤ Δ →
    ¬ casimirResonant Δ ℓ → VermaGramPositive Δ ℓ :=
  fun _ _ h2 _ hΔ hres => vermaGramPositive_of_nonresonant (by omega) hΔ hres

/-- The unitarity bound `Δ = ℓ + 1` itself is a Casimir resonance (excluded by `hU`). -/
example : casimirResonant 3 2 := by
  have := casimirResonant_succ (ℓ := 2) (by norm_num)
  norm_num at this
  exact this

/-- The bridge reproduces #101's level-one entry `⟨a| K_μ P_ν |b⟩`. -/
example (Δ : ℝ) (hΔ : Δ ≠ 0) (μ ν : Fin 3) (a b : Fin 2 → Fin 3) :
    2 * Δ * bt (1 / (2 * Δ)) (st [μ] a) (st [ν] b) =
      2 * (Δ * (if μ = ν then 1 else 0) * (if a = b then 1 else 0) - tensorS 2 μ ν a b) := by
  rw [← gram_level_one, vermaGram_spin hΔ]
  simp

/-- The pairing is symmetric for every `t` (not only at the physical `t = 1/(2Δ)`). -/
example (t : ℝ) (p q : W 2) : bt t p q = bt t q p := bt_symm t p q

/-- The `K`s of the spinning model commute. -/
example (t : ℝ) (u : W 3) : kW t 0 (kW t 2 u) = kW t 2 (kW t 0 u) := kW_comm t 0 2 u

/-- The `Λ = 7` headline with no Verma unitarity hypothesis left. -/
example (hP : ∀ ℓ : ℕ, 6 ≤ ℓ → Even ℓ → CasimirFormalB2Exact ℓ)
    (hC : ∀ ℓ : ℕ, HRVermaCompleteness ℓ)
    (S : Unitary3DCrossingSolution7RP ising3dDeltaSigma) :
    ∃ i : S.ι, S.spin i = 0 ∧ S.dim i < (73 : ℝ) / 50 ∧ 1 / (3 - S.dim i) < (50 : ℝ) / 77 :=
  bootstrap3d_ising_lambda7_verma_gap_and_nu_bound_unitary hP hC S

end PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DVermaGramSpinning
