/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.StripTail
public import Mathlib

/-!
# Tests for `Scaling.StripTail`

* Control for `0 ≤ Y` in `norm_le_strip_upper` and for `|Y|` in `norm_le_strip`: the constant
  `g = e^{-1}` (`a = C = K = 1`) meets every hypothesis, but at `x = 0`, `Y = -1` the bound with
  `e^{-λY}` in place of `e^{-λ|Y|}` would give `e^{-1} ≤ exp(-e^{π/2})`, which is false.
* Control for the real-line hypothesis: the constant `g = 1` is bounded by `C = 1` on the strip, and
  the conclusion at `x = Y = 0` with `K = 1` reads `1 ≤ e^{-1}`, false.
* Axiom audit of the headlines.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.StripTail

open StatMech.Ising.Scaling.ReflectionSemigroup Complex Set
open scoped Real

/-- Control (sign of `Y`): the hypotheses hold for `g = e^{-1}` ... -/
example : (∀ z ∈ Icc (-1 : ℝ) 1 ×ℂ univ, ‖(fun _ : ℂ => ((Real.exp (-1) : ℝ) : ℂ)) z‖ ≤ 1) ∧
    (∀ x ∈ Icc (-1 : ℝ) 1, ‖(fun _ : ℂ => ((Real.exp (-1) : ℝ) : ℂ)) x‖ ≤ 1 * Real.exp (-1)) := by
  refine ⟨fun z _ => ?_, fun x _ => ?_⟩
  · simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by norm_num)
  · simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul]
    exact le_rfl

/-- ... but the bound with `e^{-λY}`, `Y = -1`, fails. -/
example : ¬ ‖(fun _ : ℂ => ((Real.exp (-1) : ℝ) : ℂ)) ((0 : ℝ) + ((-1 : ℝ) : ℂ) * I)‖ ≤
    1 * Real.exp (-(1 * (Real.exp (-(π / (2 * 1) * (-1))) * Real.cos (π / (2 * 1) * 0)))) := by
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_zero,
    Real.cos_zero, mul_one, one_mul]
  rw [not_le, Real.exp_lt_exp]
  have : 1 < Real.exp (-(π / 2 * -1)) := Real.one_lt_exp_iff.2 (by linarith [Real.pi_pos])
  linarith

/-- Control (real-line hypothesis): for `g = 1` the conclusion at `x = Y = 0`, `K = 1` fails. -/
example : ¬ ‖(fun _ : ℂ => (1 : ℂ)) ((0 : ℝ) + ((0 : ℝ) : ℂ) * I)‖ ≤
    1 * Real.exp (-(1 * (Real.exp (-(π / (2 * 1) * |(0 : ℝ)|)) * Real.cos (π / (2 * 1) * 0)))) := by
  simp only [norm_one, abs_zero, mul_zero, neg_zero, Real.exp_zero, Real.cos_zero, mul_one,
    one_mul, not_le]
  exact Real.exp_lt_one_iff.2 (by norm_num)

/--
info: 'StatMech.Ising.Scaling.ReflectionSemigroup.norm_le_strip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_le_strip

/--
info: 'StatMech.Ising.Scaling.ReflectionSemigroup.cutDecay_strip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cutDecay_strip

/--
info: 'StatMech.Ising.Scaling.ReflectionSemigroup.norm_cut_hol_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_cut_hol_apply_le

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.StripTail
