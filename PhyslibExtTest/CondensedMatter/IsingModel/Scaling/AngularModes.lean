/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.AngularModes
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Scaling.AngularModes`

* Qiu's exponents `2μ = 12/5 < 4` and `4μ = 24/5 < 8` feed the two corollaries.
* Necessity control: `cos (4z)` is `π/2`-periodic of type `4` and is not constant, so the strict
  inequality `a < 4` cannot be relaxed to `a ≤ 4`.
* Axiom audit of every headline.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.AngularModes

open Complex StatMech.Ising.Scaling.AngularModes
open scoped Real

/-- Odd orders at Qiu's rate `2μ = 12/5`. -/
example {Q : ℂ → ℂ} (hQ : Differentiable ℂ Q) (hper : ∀ z, Q (z + (π / 2 : ℝ)) = Q z) {C : ℝ}
    (hb : ∀ z, ‖Q z‖ ≤ C * Real.exp (12 / 5 * |z.im|)) : ∀ z, Q z = Q 0 :=
  eq_const_of_quarterPeriodic_of_growth_lt_four hQ hper hb (by norm_num)

/-- Even orders at Qiu's rate `4μ = 24/5`. -/
example {Q : ℂ → ℂ} (hQ : Differentiable ℂ Q) (hper : ∀ z, Q (z + (π / 2 : ℝ)) = Q z) {C : ℝ}
    (hb : ∀ z, ‖Q z‖ ≤ C * Real.exp (24 / 5 * |z.im|)) :
    ∃ c0 c4 cm4 : ℂ, ∀ z, Q z = c0 + c4 * exp (4 * I * z) + cm4 * exp (-4 * I * z) :=
  eq_band_of_quarterPeriodic_of_growth_lt_eight hQ hper hb (by norm_num)

/-- Necessity control: `cos (4 z)` is a `π/2`-periodic entire function with
`‖cos (4z)‖ ≤ exp (4 |Im z|)` that is not constant. -/
example : (∀ z : ℂ, cos (4 * (z + (π / 2 : ℝ))) = cos (4 * z)) ∧
    (∀ z : ℂ, ‖cos (4 * z)‖ ≤ 1 * Real.exp (4 * |z.im|)) ∧ cos (4 * (π / 4 : ℝ)) ≠ cos (4 * 0) := by
  refine ⟨fun z => ?_, fun z => ?_, ?_⟩
  · have : 4 * (z + ((π / 2 : ℝ) : ℂ)) = 4 * z + 2 * π := by push_cast; ring
    rw [this, cos_add_two_pi]
  · rw [one_mul]
    set w := 4 * z
    have hw : |w.im| = 4 * |z.im| := by simp [w, abs_mul]
    rw [← hw, cos, norm_div, Complex.norm_two]
    have h1 : ‖exp (w * I)‖ ≤ Real.exp |w.im| := by
      rw [norm_exp]; exact Real.exp_le_exp.mpr (by simp; exact neg_le_abs _)
    have h2 : ‖exp (-w * I)‖ ≤ Real.exp |w.im| := by
      rw [norm_exp]; exact Real.exp_le_exp.mpr (by simp; exact le_abs_self _)
    have := norm_add_le (exp (w * I)) (exp (-w * I))
    rw [div_le_iff₀ (by norm_num)]; linarith
  · have : (4 : ℂ) * ((π / 4 : ℝ) : ℂ) = π := by push_cast; ring
    rw [this, mul_zero, cos_pi, cos_zero]; norm_num

/-! ## Axiom audit -/

/--
info: 'StatMech.Ising.Scaling.AngularModes.eq_trigPoly_of_periodic_of_growth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eq_trigPoly_of_periodic_of_growth

/--
info: 'StatMech.Ising.Scaling.AngularModes.eq_const_of_quarterPeriodic_of_growth_lt_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eq_const_of_quarterPeriodic_of_growth_lt_four

/--
info: 'StatMech.Ising.Scaling.AngularModes.eq_band_of_quarterPeriodic_of_growth_lt_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eq_band_of_quarterPeriodic_of_growth_lt_eight

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.AngularModes
