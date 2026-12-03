/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedRadialRecursionLambda5
public import Mathlib

/-!
# Tests for `Criticality.Bootstrap3DMixedRadialRecursionLambda5`

* At `δ = 0`, `rpB5` vanishes and `rpB4` is the equal-external level-4 closed form.
* At spin `0` the spin formulas reduce to the scalar ones.
* Spin-`1` and spin-`0` values of `b₄^{RP}`, `b₅^{RP}` at `δ = 1/2` agree with the independent exact
  Casimir solver (`97229 / 62720`, `93599 / 250880`, `287 / 192`, `299 / 768`).
* The pairing inequalities hold at the P9 point `δ = 0.48185`, and for exact block data.
-/

@[expose] public section

namespace PhyslibExtTest.Criticality.Bootstrap3DMixedRadialRecursionLambda5

open StatMech.Ising.Criticality.Bootstrap3D

example (Δ : ℝ) (ℓ : ℕ) : rpB5 Δ ℓ 0 = 0 := rpB5_zero_delta Δ ℓ

example : rpB4 4 1 0 = 1 + (4 - 1) * (4 + 1) * (4 - 1 - 1) * ((4 + 2) ^ 2 * (7 * 4 + 3) -
    (7 * 4 + 2) * 1 * (1 + 1)) / (2 * (4 + 1 + 1) * (4 + 1 + 3) * (2 * 4 - 1) * (2 * 4 + 1) *
    (4 - 1) * (4 - 1 + 2)) := by
  have h := rpB4_zero_delta (Δ := 4) (ℓ := 1) (by norm_num)
  norm_num at h ⊢
  exact h

example (δ : ℝ) : rpB4 3 0 δ = rpB4Scalar 3 δ := rpB4_scalar (by norm_num) (by norm_num) δ

example (δ : ℝ) : rpB5 3 0 δ = rpB5Scalar 3 δ := rpB5_scalar (by norm_num) (by norm_num) δ

/-- Spin `1`, `Δ = 4`, `δ = 1/2`, from the closed form. -/
example : rpB4 4 1 (1 / 2) = 97229 / 62720 := by
  simp only [rpB4, rpN4, rpD8]
  norm_num

example : rpB5 4 1 (1 / 2) = 93599 / 250880 := by
  simp only [rpB5, rpN5, rpD10, rpD8]
  norm_num

/-- Spin `0`, `Δ = 3`, `δ = 1/2`, from the scalar closed forms. -/
example : rpB4Scalar 3 (1 / 2) = 287 / 192 := by
  simp only [rpB4Scalar, rpN4Scalar]
  norm_num

example : rpB5Scalar 3 (1 / 2) = 299 / 768 := by
  simp only [rpB5Scalar, rpN5Scalar]
  norm_num

example : rpB2 (5 / 2) 1 (48185 / 100000) ≤ rpB4 (5 / 2) 1 (48185 / 100000) :=
  rpB2_le_rpB4 (by norm_num) _

example : rpB3 (5 / 2) 1 (48185 / 100000) ≤ rpB5 (5 / 2) 1 (48185 / 100000) :=
  rpB3_le_rpB5 (by norm_num) _

example (δ : ℝ) : rpB2Scalar (51815 / 100000) δ ≤ rpB4Scalar (51815 / 100000) δ :=
  rpB2Scalar_le_rpB4Scalar (by norm_num) δ

example (δ : ℝ) : rpB3Scalar (51815 / 100000) δ ≤ rpB5Scalar (51815 / 100000) δ :=
  rpB3Scalar_le_rpB5Scalar (by norm_num) δ

example {ds de Δ : ℝ} {ℓ : ℕ} (B : MixedOddBlockDataExact5 ds de Δ ℓ) :
    B.c 0 ≤ B.c 2 ∧ B.c 1 ≤ B.c 3 ∧ B.c 2 ≤ B.c 4 ∧ B.c 3 ≤ B.c 5 :=
  ⟨B.c_le_c_add_two (by norm_num), B.c_le_c_add_two (by norm_num),
    B.c_le_c_add_two (by norm_num), B.c_le_c_add_two (by norm_num)⟩

end PhyslibExtTest.Criticality.Bootstrap3DMixedRadialRecursionLambda5
