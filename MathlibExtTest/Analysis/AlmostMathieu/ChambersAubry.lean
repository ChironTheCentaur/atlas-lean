/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.AlmostMathieu.ChambersAubry

/-! Tests for `MathlibExt.Analysis.AlmostMathieu.ChambersAubry`. -/

set_option autoImplicit false

open MathlibExt.Analysis.AlmostMathieu

-- Chambers' formula at `α = 1/3`: only `cos(6πθ)` and `cos(6πκ)` carry the phase dependence.
example (coupling θ κ : ℝ) (E : ℂ) :
    (E • (1 : Matrix (Fin 3) (Fin 3) ℂ) - floquetMatrix 3 1 coupling θ κ).det =
      chambersQ 3 1 coupling E - 2 * (coupling : ℂ) ^ 3 * (Real.cos (2 * Real.pi * 3 * θ) : ℂ) -
        2 * (Real.cos (2 * Real.pi * 3 * κ) : ℂ) := by
  simpa using chambers_formula 3 1 (by norm_num) coupling θ κ E

-- Consequence: the Floquet determinant is unchanged by `θ ↦ θ + 1/q`.
example (coupling θ κ : ℝ) (E : ℂ) :
    (E • (1 : Matrix (Fin 2) (Fin 2) ℂ) - floquetMatrix 2 1 coupling (θ + 1 / 2) κ).det =
      (E • (1 : Matrix (Fin 2) (Fin 2) ℂ) - floquetMatrix 2 1 coupling θ κ).det := by
  rw [chambers_formula 2 1 (by norm_num), chambers_formula 2 1 (by norm_num)]
  have : Real.cos (2 * Real.pi * (2 : ℕ) * (θ + 1 / 2)) = Real.cos (2 * Real.pi * (2 : ℕ) * θ) := by
    rw [show 2 * Real.pi * ((2 : ℕ) : ℝ) * (θ + 1 / 2) =
      2 * Real.pi * (2 : ℕ) * θ + ((1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi]
  rw [this]

-- Aubry duality at `α = 2/5`, `λ = 2`: `Q_2(E) = 2^5 Q_{1/2}(E/2)`.
example (E : ℂ) :
    chambersQ 5 2 2 E = (2 : ℂ) ^ 5 * chambersQ 5 2 (2 : ℝ)⁻¹ (E / 2) := by
  have h := chambersQ_aubry 5 2 (by norm_num) (coupling := 2) (by norm_num) E
  simpa using h

-- The intertwining relation itself, at `α = 1/4`.
example (θ κ : ℝ) :
    Matrix.dftMatrix 4 1 * floquetMatrix 4 1 3 θ κ =
      ((3 : ℝ) : ℂ) • (floquetMatrix 4 1 (3 : ℝ)⁻¹ (-κ) θ * Matrix.dftMatrix 4 1) := by
  exact_mod_cast dftMatrix_mul_floquetMatrix 4 1 (coupling := 3) (by norm_num) θ κ

#print axioms MathlibExt.Analysis.AlmostMathieu.chambers_formula
#print axioms MathlibExt.Analysis.AlmostMathieu.coeff_det_eq
#print axioms MathlibExt.Analysis.AlmostMathieu.coeff_det_eq_zero_of_notMem
#print axioms MathlibExt.Analysis.AlmostMathieu.dftMatrix_mul_floquetMatrix
#print axioms MathlibExt.Analysis.AlmostMathieu.det_floquet_aubry
#print axioms MathlibExt.Analysis.AlmostMathieu.chambersQ_aubry
