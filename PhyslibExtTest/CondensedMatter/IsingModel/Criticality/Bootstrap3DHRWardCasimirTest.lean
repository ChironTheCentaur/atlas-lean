/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHRWardCasimir

/-! Tests: the radial Casimir Ward recursion and its ingredients. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DHRWardCasimir

open StatMech.Ising.Criticality.Bootstrap3D StatMech.Ising.Criticality.Bootstrap3D.VermaPoly
  MvPolynomial

/-- The four-level recursion at the 3D Ising `ε` dimension, any point `x`, any level. -/
example (x : Fin 3 → ℝ) (k : ℤ) :
    cQ (1412625 / 1000000) x k - cE1 x * cQ (1412625 / 1000000) x (k - 2) +
        cE2 x * cQ (1412625 / 1000000) x (k - 4) - cE3 x * cQ (1412625 / 1000000) x (k - 6) =
      cf x (padZ (sM (1412625 / 1000000) x) (k - 2)) +
      cf x ((aM x - cE1 x • 1) * padZ (sM (1412625 / 1000000) x) (k - 4)) +
      cf x ((aM x ^ 2 - cE1 x • aM x + cE2 x • 1) * padZ (sM (1412625 / 1000000) x) (k - 6)) :=
  wardCasimir_recursion (by norm_num) x k

/-- The bra step at level `2 → 4`. -/
example (Δ : ℝ) (hΔ : 1 / 2 < Δ) (x : Fin 3 → ℝ) :
    qM Δ x 4 = aM x * qM Δ x 2 + sM Δ x 2 :=
  qM_add_two hΔ x 2

/-- Cayley–Hamilton on the `e₃` axis itself: `A(e₃) = 1`, `e₁ = 3`, `e₂ = 3`, `e₃ = 1`. -/
example : cE1 e3 = 3 ∧ cE2 e3 = 3 ∧ cE3 e3 = 1 := by
  simp [cE1, cE2, cE3, e3, xx, Fin.sum_univ_three]
  norm_num

/-- The quadratic Casimir in the polynomial model, any homogeneous `f`. -/
example (Δ : ℝ) {f : V} {n : ℕ} (hf : f.IsHomogeneous n) :
    ∑ μ : Fin 3, X μ * kOp Δ μ f = C (2 * n * (Δ + n - 1)) * f - x2 * lap f :=
  sum_X_mul_kOp Δ hf

end PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DHRWardCasimir
