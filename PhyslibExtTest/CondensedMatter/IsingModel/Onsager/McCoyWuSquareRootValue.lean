/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.McCoyWuSquareRootValue
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Onsager.McCoyWuSquareRootValue`

* The east-west row symbols vanish and the defect determinant is a square, above `β_c`.
* The MPW evaluation `x⁻¹ - (x⁻¹ - x) H_{WW} = φ_β`.
* The normalised square root exists (non-vacuity) and `McCoyWuSquareRootValue` holds.
* The magnetization corollary needs only the two remaining named `Prop`s.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Onsager.McCoyWuSquareRootValue

open StatMech.Onsager StatMech.Ising Polynomial

-- The `θ₂` integral at a concrete `0 < B < A`: `∫ (1 + cos θ)/(2 - cos θ) = 2π (1 + 2 - √3)/√3`.
example : (∫ θ in (0 : ℝ)..2 * Real.pi,
      ((1 : ℂ) + 1 * Real.cos θ + 0 * Real.sin θ) / ((2 - 1 * Real.cos θ : ℝ) : ℂ)) =
    1 * ((2 * Real.pi / Real.sqrt (2 ^ 2 - 1 ^ 2) : ℝ) : ℂ) +
      1 * (((2 * (2 * Real.pi / Real.sqrt (2 ^ 2 - 1 ^ 2)) - 2 * Real.pi) / 1 : ℝ) : ℂ) :=
  mw_integral_trig one_pos (by norm_num) 1 1 0

-- Odd cofactors integrate to zero.
example (β θ : ℝ) (hβ : ons_betaC < β) : mwRowSymbol β 0 2 θ = 0 := mwRowSymbol_zero_two hβ θ

-- The infinite-volume defect determinant is a square.
example (β s : ℝ) (N : ℕ) (hβ : ons_betaC < β) :
    mwDefectDet β N s = ((mwSqrtPoly β N).eval (s : ℂ)) ^ 2 :=
  ((mwSqrtPoly_spec hβ N).2.2.1 s).symm

-- The Montroll–Potts–Ward evaluation of the west-west symbol at `s = x⁻¹`.
example (β θ : ℝ) (hβ : ons_betaC < β) :
    yangSymbol β θ = ((Real.tanh β)⁻¹ : ℂ) -
      ((Real.tanh β)⁻¹ - Real.tanh β) * mwRowSymbol β 2 2 θ :=
  yangSymbol_eq_rowSymbol hβ θ

-- `McCoyWuSquareRootValue` is not vacuous: a normalised square root exists, with the MPW value.
example (β : ℝ) (N : ℕ) (hβ : ons_betaC < β) :
    ∃ p : ℂ[X], p.natDegree ≤ N ∧ p.eval (Real.tanh β : ℂ) = (Real.tanh β : ℂ) ^ N ∧
      (∀ s : ℝ, p.eval (s : ℂ) ^ 2 = mwDefectDet β N s) ∧
        p.eval (((Real.tanh β)⁻¹ : ℝ) : ℂ) = toeplitzDet (yangSymbol β) N := by
  obtain ⟨h1, h2, h3, h4⟩ := mwSqrtPoly_spec hβ N
  exact ⟨_, h1, h2, h3, h4⟩

example (β : ℝ) (N : ℕ) (hβ : ons_betaC < β) : McCoyWuSquareRootValue β N (mwDefectDet β N) :=
  mcCoyWuSquareRootValue_mwDefectDet hβ N

-- What remains for the lattice magnetization: the torus thermodynamic limit and determinant
-- asymptotics with the explicit limit `mwDefectDet`.
example (β : ℝ) (hβ : ons_betaC < β) (h1 : TorusRowThermodynamicLimit β)
    (h : ∀ N, TorusSectorSquareLimit β N (mwDefectDet β N)) :
    StatMech.Ising.magnetization 2 β = yangMagnetization β :=
  ising2D_magnetization_eq_yang_of_defectLimit hβ h1 h

end PhyslibExtTest.CondensedMatter.IsingModel.Onsager.McCoyWuSquareRootValue
