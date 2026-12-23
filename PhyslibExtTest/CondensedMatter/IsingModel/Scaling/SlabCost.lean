/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SlabCost
public import Mathlib

/-!
# Tests for `Scaling.SlabCost`

Necessity controls (each backs a FALSE-statement plant of the gate):
* `Re w ≤ 0` in `norm_powA_le_one`: `‖max(1,2)^1‖ = 2 > 1`.
* `Re w ≤ N` in `norm_powA_sq_le`: `v = 2`, `w = 1`, `N = 0`: `4 > 1 + 1`.
* `Im z ≤ Y` in `fUp_re_le_one`: `μ = Y = 1`, `z = π + 3i`: `Re f₊ = sinh 2 / sinh 1 = 2 cosh 1 > 1`.
* `y ≤ Y - 1` in `sinh_ratio_ge`: `μ = Y = y = 1`: `(1 - e^{-2}) e^{-1} > 0 = sinh 0 / sinh 1`.

Axiom audit of the headlines.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.SlabCost

open StatMech.Ising.Scaling.SlabCost

/-- Control: without `Re w ≤ 0` the multiplier symbol is not bounded by `1`. -/
example : ¬ ‖powA 1 2‖ ≤ 1 := by
  rw [norm_powA]; norm_num

/-- Control: without `Re w ≤ N` the bound `|A^w|² ≤ 1 + |v|^{2N}` fails. -/
example : ¬ ‖powA 1 2‖ ^ 2 ≤ ‖(1 : ℂ)‖ ^ 2 + ‖(2 : ℂ) ^ 0‖ ^ 2 := by
  rw [norm_powA]; norm_num

/-- Control: above the top side `Re f₊` exceeds `1`. -/
example : 1 < (fUp 1 1 ((Real.pi : ℂ) + 3 * Complex.I)).re := by
  rw [fUp_re]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.add_im, Complex.ofReal_im, Complex.mul_im]
  norm_num
  have h2 : Real.sinh 2 = 2 * Real.sinh 1 * Real.cosh 1 := by
    rw [show (2 : ℝ) = 2 * 1 by norm_num, Real.sinh_two_mul]; ring
  have hs : 0 < Real.sinh 1 := Real.sinh_pos_iff.2 one_pos
  have hc : 1 ≤ Real.cosh 1 := Real.one_le_cosh 1
  rw [h2, lt_div_iff₀ hs]
  nlinarith

/-- Control: at `y = Y` the ratio vanishes, so `y ≤ Y - 1` is needed. -/
example : ¬ (1 - Real.exp (-(2 * 1))) * Real.exp (-(1 * 1)) ≤
    Real.sinh (1 * (1 - 1)) / Real.sinh (1 * 1) := by
  rw [sub_self, mul_zero, Real.sinh_zero, zero_div, not_le]
  have : Real.exp (-(2 * 1)) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have := Real.exp_pos (-(1 * 1))
  nlinarith

/--
info: 'StatMech.Ising.Scaling.SlabCost.norm_cfc_apply_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_cfc_apply_sq_le

/--
info: 'StatMech.Ising.Scaling.SlabCost.mult_eq_exp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms mult_eq_exp

/--
info: 'StatMech.Ising.Scaling.SlabCost.differentiable_mult' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms differentiable_mult

/--
info: 'StatMech.Ising.Scaling.SlabCost.norm_mult_apply_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_mult_apply_sq_le

/--
info: 'StatMech.Ising.Scaling.SlabCost.norm_apply_le_norm_mult_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_apply_le_norm_mult_one

/--
info: 'StatMech.Ising.Scaling.SlabCost.norm_mult_fUp_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_mult_fUp_apply_le

/--
info: 'StatMech.Ising.Scaling.SlabCost.norm_apply_le_of_threeLines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_apply_le_of_threeLines

/--
info: 'StatMech.Ising.Scaling.SlabCost.sinh_ratio_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms sinh_ratio_ge

/--
info: 'StatMech.Ising.Scaling.SlabCost.norm_apply_le_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_apply_le_cost

/--
info: 'StatMech.Ising.Scaling.SlabCost.norm_sqrt_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_sqrt_apply

/--
info: 'StatMech.Ising.Scaling.SlabCost.sqrt_pow_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms sqrt_pow_two_mul

/--
info: 'StatMech.Ising.Scaling.SlabCost.exists_holomorphic_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_holomorphic_limit

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.SlabCost
