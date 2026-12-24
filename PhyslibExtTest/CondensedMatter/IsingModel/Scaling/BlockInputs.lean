/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.BlockInputs
public import Mathlib

/-!
# Tests for `Scaling.BlockInputs`

* The two index forms of `ℤ²` agree on a concrete index, and the weight conversion
  `(1 + |m|)^{-4} = wN(m)^{-4}` at `m = (2, -3)` evaluates to `6^{-4}`.
* `costM` at concrete data is positive.
* Axiom audit of the headlines.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.BlockInputs

open StatMech.Ising.Scaling.BlockInputs StatMech.Ising.Scaling.KernelSum

example : toPair ![2, -3] = (2, -3) := rfl

example : wN (![2, -3] : Fin 2 → ℤ) = 6 := by
  rw [wN_eq]; simp [toPair]; norm_num

example : wN (![2, -3] : Fin 2 → ℤ) ^ (-(4 : ℝ)) = ((6 : ℝ) ^ 4)⁻¹ := by
  rw [← inv_pow_four_eq]; simp [toPair]; norm_num

example : 0 < costM 1 1 1 5 1 3 := costM_pos one_pos one_pos one_pos 3

/--
info: 'StatMech.Ising.Scaling.BlockInputs.norm_slab_coeff_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_slab_coeff_le

/--
info: 'StatMech.Ising.Scaling.BlockInputs.blockHyp_of_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms blockHyp_of_cost

/--
info: 'StatMech.Ising.Scaling.BlockInputs.eq_two_of_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eq_two_of_cost

/-- The outer weight of eq. `(two)` at `(3, 0)`: `fourierWeight = 1/16`, while
`(1 + |i|₁)^{-4} = 1/256`; `CoeffDecay` now asks only for the former. -/
example : StatMech.Ising.Scaling.BlockInputs.fw ![3, 0] = 1 / 16 := by
  norm_num [StatMech.Ising.Scaling.BlockInputs.fw, StatMech.Ising.Scaling.BlockInputs.toPair,
    StatMech.Ising.Scaling.AngleCharts.fourierWeight]

/--
info: 'StatMech.Ising.Scaling.BlockInputs.summable_fw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.BlockInputs.summable_fw

/--
info: 'StatMech.Ising.Scaling.BlockInputs.costRealInputW_of_costRealInput' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.BlockInputs.costRealInputW_of_costRealInput

/--
info: 'StatMech.Ising.Scaling.BlockInputs.coeffDecay_of_offsetFourierDecay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.BlockInputs.coeffDecay_of_offsetFourierDecay

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.BlockInputs
