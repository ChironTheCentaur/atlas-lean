/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.KernelGaussian
public import Mathlib

/-!
# Tests for `Scaling.KernelGaussian`

* Control for the constant `4` in `exp_abs_im_div_four_le_norm_sin`: at `z = i`,
  `‖sin z‖ = sinh 1 < e/2`, so the bound with `2` in place of `4` is false.
* Control for `norm_sin_le_exp_abs_im`: at `z = π/2 + i`, `‖sin z‖ = cosh 1 > e/2`, so the bound
  with `e^{|y|}/2` is false.
* Control for `sq_add_ge`: `a² - e² ≤ (a+e)²` fails at `a = 2`, `e = -1`.
* Axiom audit of the headlines.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.KernelGaussian

open StatMech.Ising.Scaling.KernelGaussian Complex

/-- Control: `‖sin i‖ < e/2`, so `e^{|y|}/2 ≤ ‖sin z‖` is false at `z = i` (`|y| = 1`). -/
example : ¬ Real.exp |(I : ℂ).im| / 2 ≤ ‖Complex.sin I‖ := by
  have h := norm_sin_sq I
  simp only [I_re, I_im, Real.sin_zero, abs_one] at h ⊢
  have hs : Real.sinh 1 < Real.exp 1 / 2 := by
    rw [Real.sinh_eq]; linarith [Real.exp_pos (-1)]
  have hs0 : 0 < Real.sinh 1 := Real.sinh_pos_iff.2 one_pos
  have hn : ‖Complex.sin I‖ = Real.sinh 1 := by
    have h2 : ‖Complex.sin I‖ ^ 2 = Real.sinh 1 ^ 2 := by rw [h]; ring
    exact (pow_left_inj₀ (norm_nonneg _) hs0.le two_ne_zero).1 h2
  rw [hn]; linarith

/-- Control: `‖sin(π/2 + i)‖ > e/2`, so `‖sin z‖ ≤ e^{|y|}/2` is false. -/
example : ¬ ‖Complex.sin ((Real.pi / 2 : ℝ) + I)‖ ≤ Real.exp |(((Real.pi / 2 : ℝ) : ℂ) + I).im| / 2 := by
  have h := norm_sin_sq (((Real.pi / 2 : ℝ) : ℂ) + I)
  simp only [add_re, ofReal_re, I_re, add_zero, add_im, ofReal_im, I_im, zero_add,
    Real.sin_pi_div_two, abs_one] at h ⊢
  have hc : Real.exp 1 / 2 < Real.cosh 1 := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-1)]
  have hc2 : Real.cosh 1 ^ 2 = Real.sinh 1 ^ 2 + 1 := Real.cosh_sq 1
  have hn : ‖Complex.sin (((Real.pi / 2 : ℝ) : ℂ) + I)‖ = Real.cosh 1 := by
    have h2 : ‖Complex.sin (((Real.pi / 2 : ℝ) : ℂ) + I)‖ ^ 2 = Real.cosh 1 ^ 2 := by rw [h, hc2]; ring
    exact (pow_left_inj₀ (norm_nonneg _) (Real.cosh_pos 1).le two_ne_zero).1 h2
  rw [hn]; linarith

/-- Control: `a² - e² ≤ (a+e)²` is false at `a = 2`, `e = -1`. -/
example : ¬ ((2 : ℝ) ^ 2 - (-1) ^ 2 ≤ (2 + -1) ^ 2) := by norm_num

/--
info: 'StatMech.Ising.Scaling.KernelGaussian.kernelWeight_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms kernelWeight_le

/--
info: 'StatMech.Ising.Scaling.KernelGaussian.kbound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms kbound

/--
info: 'StatMech.Ising.Scaling.KernelGaussian.one_add_sq_pow_mul_exp_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms one_add_sq_pow_mul_exp_le

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.KernelGaussian
