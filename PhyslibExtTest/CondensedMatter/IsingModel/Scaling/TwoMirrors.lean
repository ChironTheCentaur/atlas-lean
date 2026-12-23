/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TwoMirrors
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Scaling.TwoMirrors`

* Necessity control: on `E = ℂ`, `V_P = 1` and `V_Q z = exp (4 i z)` satisfy every hypothesis of
  `two_mirror_core` except the `x + y` Gram form for `V_Q` (its Gram kernel is `exp (4i(y - x))`),
  and have mixed term `exp (4iu)`, i.e. `c₄ = 1 ≠ 0`. So the Gram hypothesis cannot be dropped.
* Use on a nontrivial instance: `V z = exp (z) • v` has Gram kernel `exp (x + y) ‖v‖²` on reals, so
  its norm on the imaginary axis is constant.
* Axiom audit of every headline.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.TwoMirrors

open Complex StatMech.Ising.Scaling.TwoMirrors

/-- Necessity control, the mixed term. -/
example (u : ℝ) : inner ℂ (1 : ℂ) (exp (4 * I * u)) =
    1 * exp (4 * I * u) + 0 * exp (-4 * I * u) := by
  simp

/-- Necessity control, `V_P = 1` does have the `x + y` Gram form. -/
example : ∃ g : ℝ → ℂ, ∀ x y : ℝ, |x| < 1 → |y| < 1 →
    inner ℂ ((fun _ : ℂ => (1 : ℂ)) x) ((fun _ : ℂ => (1 : ℂ)) y) = g (x + y) :=
  ⟨fun _ => 1, fun _ _ _ _ => by simp⟩

/-- Necessity control: the Gram kernel of `V_Q = exp (4 i ·)` is `exp (4i(y - x))`. -/
theorem gram_expFour (x y : ℝ) :
    inner ℂ (exp (4 * I * x)) (exp (4 * I * y)) = exp (4 * I * ((y - x : ℝ) : ℂ)) := by
  rw [RCLike.inner_apply, ← exp_conj, ← exp_add]
  congr 1
  simp only [map_mul, conj_I, map_ofNat, conj_ofReal, ofReal_sub]
  ring

/-- Necessity control: so it is not a function of `x + y` (both pairs below have `x + y = 0`). -/
example : inner ℂ (exp (4 * I * (0 : ℝ))) (exp (4 * I * (0 : ℝ))) ≠
    inner ℂ (exp (4 * I * ((Real.pi / 8 : ℝ)))) (exp (4 * I * ((-(Real.pi / 8) : ℝ)))) := by
  rw [gram_expFour, gram_expFour]
  have : 4 * I * (((-(Real.pi / 8) - Real.pi / 8 : ℝ)) : ℂ) = -(Real.pi * I) := by
    push_cast; ring
  rw [this, exp_neg, exp_pi_mul_I]
  norm_num

/-- Nontrivial instance of the constant-norm lemma. -/
example (v : ℂ) (Y : ℝ) : ‖exp (Y * I) • v‖ = ‖exp 0 • v‖ :=
  norm_eq_norm_zero_of_gram_add (V := fun z => exp z • v) (r := 1) one_pos
    (by fun_prop)
    ⟨fun t => exp t * (starRingEnd ℂ v * v), fun x y _ _ => by
      simp only [RCLike.inner_apply, smul_eq_mul, map_mul, ← exp_conj, conj_ofReal, ofReal_add,
        exp_add]
      ring⟩ Y

/--
info: 'StatMech.Ising.Scaling.TwoMirrors.two_mirror_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms two_mirror_core

/--
info: 'StatMech.Ising.Scaling.TwoMirrors.norm_eq_norm_zero_of_gram_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms norm_eq_norm_zero_of_gram_add

/--
info: 'StatMech.Ising.Scaling.TwoMirrors.eq_zero_of_bounded_on_imAxis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms eq_zero_of_bounded_on_imAxis

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.TwoMirrors
