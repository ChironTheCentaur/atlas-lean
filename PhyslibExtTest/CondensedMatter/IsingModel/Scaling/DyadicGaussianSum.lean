/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.DyadicGaussianSum
public import Mathlib

/-!
# Tests for `Scaling.DyadicGaussianSum`

* Control for `onePlusExp_le`: the factor `2` is needed (`1 + e⁰ = 2 > e⁰`).
* Control for `dyadicSum_le`: at `c = 0`, `N = 0` the terms are all `1`, so the sum diverges;
  the hypothesis `0 < c` cannot be weakened to `0 ≤ c`.
* Control for `hEven_inv_le`: at `μ = 0` (`c_* = 1`, `Y = 4`, `R = 1`) the bound fails
  (`e^{12} > e^4(1+e^4)`); the hypothesis `1 ≤ μ` cannot be weakened to `0 ≤ μ`.
* Instances: `dyadicSum_le` at `N = 4`, `c = 1`; `dyadic_hEven_sum_le` at Qiu's even-order
  `μ = 6/5`, `N = 4`.
* Axiom audit of the headlines.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.DyadicGaussianSum

open Real StatMech.Ising.Scaling.DyadicGaussianSum

/-- The factor `2` in `onePlusExp_le` cannot be dropped. -/
theorem control_onePlusExp_factor : ¬ ∀ t : ℝ, 1 + exp (-t) ≤ exp |t| := by
  intro h
  have := h 0
  simp at this
  linarith

/-- `dyadicSum_le` fails at `c = 0`: the terms are constant `1`. -/
theorem control_dyadic_c_zero (Y : ℝ) :
    ¬ Summable (fun k : ℤ =>
        (1 + exp (Y - log ((2 : ℝ) ^ k))) ^ (0 : ℕ) *
          exp (-(0 : ℝ) * (log ((2 : ℝ) ^ k) - Y) ^ 2)) := by
  simpa only [pow_zero, neg_zero, zero_mul, Real.exp_zero, one_mul, summable_const_iff]
    using one_ne_zero

/-- `hEven_inv_le` fails at `μ = 0`. -/
theorem control_hEven_mu_zero :
    ¬ ((hEven 1 0 4 1)⁻¹ ≤ hEvenConst 1 0 * exp (0 * 4) * (1 + exp (4 - log 1))) := by
  have hmin : min (exp (-(0 * (4 + 2) : ℝ))) (1 * exp (-(2 * (4 + 2) : ℝ))) = exp (-12) := by
    norm_num
  have h4 : (5 : ℝ) ≤ exp 4 := by linarith [add_one_le_exp (4 : ℝ)]
  have h8 : 0 < exp (8 : ℝ) := exp_pos _
  have h12 : exp (12 : ℝ) = exp 4 * exp 8 := by rw [← exp_add]; norm_num
  have h48 : exp (4 : ℝ) ≤ exp 8 := exp_le_exp.mpr (by norm_num)
  have h44 : exp (4 : ℝ) * exp 4 = exp 8 := by rw [← exp_add]; norm_num
  unfold hEven hEvenConst
  rw [hmin, one_mul, ← exp_neg, neg_neg, inv_one, one_mul, log_one, sub_zero, zero_mul,
    exp_zero, mul_one, max_eq_right (exp_le_exp.mpr (by norm_num)), h12]
  intro h
  nlinarith

/-- An instance of `dyadicSum_le`. -/
example (Y : ℝ) :
    ∑' k : ℤ, (1 + exp (Y - log ((2 : ℝ) ^ k))) ^ 4 * exp (-1 * (log ((2 : ℝ) ^ k) - Y) ^ 2) ≤
      dyadicConst 4 1 :=
  (dyadicSum_le 4 one_pos Y).2

/-- An instance of `dyadic_hEven_sum_le` at Qiu's even-order `μ = 6/5`. -/
example (Y : ℝ) (hY : 0 ≤ Y) :
    ∑' k : ℤ, (hEven (1 / 100) (6 / 5) Y ((2 : ℝ) ^ k))⁻¹ ^ 4 *
        exp (-1 * (log ((2 : ℝ) ^ k) - Y) ^ 2) ≤
      hEvenConst (1 / 100) (6 / 5) ^ 4 * dyadicConst 4 1 * exp ((4 : ℕ) * (6 / 5) * Y) :=
  (dyadic_hEven_sum_le 4 one_pos (by norm_num) (by norm_num) hY).2

/--
info: 'StatMech.Ising.Scaling.DyadicGaussianSum.summable_exp_neg_mul_int_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms summable_exp_neg_mul_int_sq

/--
info: 'StatMech.Ising.Scaling.DyadicGaussianSum.latticeGauss_tsum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms latticeGauss_tsum_le

/--
info: 'StatMech.Ising.Scaling.DyadicGaussianSum.onePlusExp_pow_mul_gauss_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms onePlusExp_pow_mul_gauss_le

/--
info: 'StatMech.Ising.Scaling.DyadicGaussianSum.dyadicSum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms dyadicSum_le

/--
info: 'StatMech.Ising.Scaling.DyadicGaussianSum.hEven_inv_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms hEven_inv_le

/--
info: 'StatMech.Ising.Scaling.DyadicGaussianSum.dyadic_hEven_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms dyadic_hEven_sum_le

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.DyadicGaussianSum
