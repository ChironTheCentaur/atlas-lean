/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SpectralMultiplier

/-! Tests for `SpectralMultiplier` (Qiu `sec:raw` piece 3a): the instance on `ℂ`, a necessity
control for the contraction hypothesis, and an axiom audit of the headlines. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.SpectralMultiplier

open StatMech.Ising.Scaling.SpectralMultiplier
open scoped ComplexOrder

/-- The bound on the C⋆-algebra `ℂ` at `S = 1/2`, `ℓ = 1`, `a = 2`. -/
example : ‖((1 / 2 : ℂ)) ^ (2 * 1) * ((1 / 2 : ℂ) - 1) ^ 2‖ ≤ ((2 : ℕ) / (2 * (1 : ℕ)) : ℝ) ^ 2 :=
  norm_pow_mul_sub_one_pow_le' (by rw [Complex.nonneg_iff]; norm_num) (by norm_num) 2 1 le_rfl

/-- **Necessity control for `‖S‖ ≤ 1`**: at `S = 2 ∈ ℂ` (positive, norm `2`), `ℓ = a = 1`, the
left side is `4` and the right side `1/2`, so the bound fails without the contraction. -/
example : ¬ (‖(2 : ℂ) ^ (2 * 1) * ((2 : ℂ) - 1) ^ 1‖ ≤ ((1 : ℕ) / (2 * (1 : ℕ)) : ℝ) ^ 1) := by
  norm_num

/--
info: 'StatMech.Ising.Scaling.SpectralMultiplier.pow_mul_one_sub_pow_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.SpectralMultiplier.pow_mul_one_sub_pow_le

/--
info: 'StatMech.Ising.Scaling.SpectralMultiplier.norm_pow_mul_sub_one_pow_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.SpectralMultiplier.norm_pow_mul_sub_one_pow_le

/--
info: 'ContinuousLinearMap.norm_pow_mul_sub_one_pow_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ContinuousLinearMap.norm_pow_mul_sub_one_pow_le

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.SpectralMultiplier
