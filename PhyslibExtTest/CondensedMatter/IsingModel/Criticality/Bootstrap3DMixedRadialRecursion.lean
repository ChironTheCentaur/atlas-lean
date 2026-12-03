/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedRadialRecursion
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedRadialRecursion`

* At `δ = 0` the spin ratio `rpB2` is the equal-external `casimir3d_b2`, and `rpB3` vanishes.
* At spin `0` the spin formulas reduce to the scalar ones.
* A spin-`1` value of `b₃^{RP}` agrees with the independent Casimir solver (`2137/7840`).
* The pairing inequalities hold at the P9 point `δ = 0.48185` for a spin-`1` block at `Δ = 5/2`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedRadialRecursion

open StatMech.Ising.Criticality.Bootstrap3D

example (Δ : ℝ) (ℓ : ℕ) : rpB2 Δ ℓ 0 = casimir3d_b2 Δ ℓ := rpB2_zero_delta Δ ℓ

example (Δ : ℝ) (ℓ : ℕ) : rpB3 Δ ℓ 0 = 0 := rpB3_zero_delta Δ ℓ

example (δ : ℝ) : rpB2 3 0 δ = rpB2Scalar 3 δ := rpB2_scalar (by norm_num) (by norm_num) δ

example (δ : ℝ) : rpB3 3 0 δ = rpB3Scalar 3 δ := rpB3_scalar (by norm_num) (by norm_num) δ

/-- The spin-`1`, `Δ = 4`, `δ = 1/2` third ratio, from the closed form. -/
example : rpB3 4 1 (1 / 2) = 2137 / 7840 := by
  simp only [rpB3, rpB3Num, rpP5, rpD6]
  norm_num

example : (1 : ℝ) ≤ rpB2 (5 / 2) 1 (48185 / 100000) :=
  one_le_rpB2 le_rfl (by norm_num) _

example : rpB1 (5 / 2) 1 (48185 / 100000) ≤ rpB3 (5 / 2) 1 (48185 / 100000) :=
  rpB1_le_rpB3 le_rfl (by norm_num) _

example (δ : ℝ) : rpB1 (51815 / 100000) 0 δ ≤ rpB3Scalar (51815 / 100000) δ :=
  rpB1_le_rpB3Scalar (by norm_num) δ

end PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedRadialRecursion
