/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DRadialPositivityReduction

/-! Tests: uniqueness of formal solutions off resonances and the reduction of
`RadialGegenbauerPositivity` to one Gegenbauer-positive block. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DRadialPositivityReduction

open StatMech.Ising.Criticality.Bootstrap3D Matrix

/-- The scalar at `Δ = 2` is not a Casimir resonance (`C(2 + n, j) ≥ 0 > -2 = C(2, 0)`). -/
theorem not_casimirResonant_two_zero : ¬ casimirResonant 2 0 := by
  rintro ⟨n, j, hn, -, h⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  simp only [casimir3d, Nat.cast_zero] at h
  nlinarith [mul_nonneg hj hj]

/-- Two formal scalar solutions at `Δ = 2` are proportional. -/
example (F G : CasimirFormalBlock 2 0) (hG : G.a 0 0 ≠ 0) (n m : ℤ) :
    F.a n m = (F.a 0 0 / G.a 0 0) * G.a n m := by
  have := F.a_eq_mul_of_nonresonant not_casimirResonant_two_zero G (by simpa using hG) n m
  simpa using this

/-- A formal scalar solution at `Δ = 2` with `a 0 0 = 0` vanishes. -/
example (F : CasimirFormalBlock 2 0) (h : F.a 0 0 = 0) (n m : ℤ) : F.a n m = 0 :=
  F.eq_zero_of_nonresonant not_casimirResonant_two_zero (by simpa using h) n m

/-- The existence form gives the all-solutions form, at every spin. -/
example (h : ∀ ℓ, GegenbauerPositiveBlockExists ℓ) (ℓ : ℕ) : RadialGegenbauerPositivity ℓ :=
  radialGegenbauerPositivity_of_exists (h ℓ)

/-- The Gram form is equivalent to the existence form. -/
example (ℓ : ℕ) : HRRadialGram ℓ ↔ GegenbauerPositiveBlockExists ℓ := hrRadialGram_iff ℓ

/-- `vᵀ I⁻¹ v ≥ 0`. -/
example (v : Fin 3 → ℝ) : 0 ≤ v ⬝ᵥ ((1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ *ᵥ v) :=
  dotProduct_inv_mulVec_nonneg 1 Matrix.PosDef.one v

end PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DRadialPositivityReduction
