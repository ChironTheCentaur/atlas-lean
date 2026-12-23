/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.FourierDecay
public import Mathlib

/-!
# Tests for `Scaling.FourierDecay`

* Control for `n ≠ 0` in `norm_fourierCoeffOn_le_of_iteratedDeriv`: the constant `1` on `[0, 1]`
  has derivative `0` but zeroth coefficient `1`, so the `n = 0`, `l = 1`, `M = 0` instance fails.
* Control for the `max 1` in `norm_fourierCoeffOn_le_poly` (same constant, `1 ≤ 2/π` fails).
* Axiom audit of the headlines.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.FourierDecay

open StatMech.Ising.Scaling.FourierDecay Complex

theorem fourierCoeffOn_one_zero :
    fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) (fun _ => (1 : ℂ)) 0 = 1 := by
  rw [fourierCoeffOn_eq_integral]
  simp

/-- Control: the `n = 0` instance of the decay bound is false. -/
example : ¬ ‖fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) (fun _ => (1 : ℂ)) 0‖ ≤
    ((1 - 0) / (2 * Real.pi * |((0 : ℤ) : ℝ)|)) ^ 1 * 0 := by
  rw [fourierCoeffOn_one_zero]; norm_num

/-- ... while its hypotheses hold: the constant is smooth and periodic with zero derivative. -/
example : ContDiff ℝ 1 (fun _ : ℝ => (1 : ℂ)) ∧ Function.Periodic (fun _ : ℝ => (1 : ℂ)) (1 - 0) ∧
    ∀ x, ‖iteratedDeriv 1 (fun _ : ℝ => (1 : ℂ)) x‖ ≤ 0 :=
  ⟨contDiff_const, fun _ => rfl, fun x => by simp⟩

/-- Control: the `max 1` in `norm_fourierCoeffOn_le_poly` is needed; without it the `n = 0`,
`l = 1` instance on `[0, 1]` for the constant `1` reads `1 ≤ 2/π`. -/
example : ¬ ‖fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) (fun _ => (1 : ℂ)) 0‖ ≤
    (2 * (1 - 0) / Real.pi) ^ 1 * max 1 0 / (1 + |((0 : ℤ) : ℝ)|) ^ 1 := by
  rw [fourierCoeffOn_one_zero]
  norm_num
  rw [div_lt_one Real.pi_pos]
  linarith [Real.pi_gt_three]

/--
info: 'StatMech.Ising.Scaling.FourierDecay.norm_fourierCoeffOn_le_of_iteratedDeriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_fourierCoeffOn_le_of_iteratedDeriv

/--
info: 'StatMech.Ising.Scaling.FourierDecay.norm_fourierCoeffOn_le_poly' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_fourierCoeffOn_le_poly

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.FourierDecay
