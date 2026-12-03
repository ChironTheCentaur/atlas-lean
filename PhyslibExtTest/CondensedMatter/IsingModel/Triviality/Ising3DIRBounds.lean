/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.Ising3DIRBounds

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.Ising3DIRBounds`

* Both `η` interfaces are inhabited at `β_c(3)` by the unconditional bounds: the linear lower
  bound gives `BallLowerPowerLaw 3 β_c 1` and the infrared bound gives
  `BallUpperPowerLaw 3 β_c 0`.
  So the `η` theorems are not vacuous.
* The `η ≥ 0` theorem rules out the lower law at `η = -1`.
* Two-sided bounds on the shell of radius `5` and on the dyadic annulus `B_4 \ B_2`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.Ising3DIRBounds

open _root_.StatMech _root_.StatMech.Ising _root_.StatMech.Ising.Triviality

/-- The unconditional linear lower bound is an integrated lower power law with `η = 1`. -/
theorem ballLower_one : BallLowerPowerLaw 3 (Ising.betaC 3) 1 := by
  have ht := tanh_betaC_three_pos
  refine ⟨1 / (6 * Real.tanh (Ising.betaC 3)), by positivity, fun R hR => ?_⟩
  refine le_trans ?_ (ising3d_critical_ball_ge R)
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, div_mul_eq_mul_div, one_mul]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- The unconditional infrared bound is an integrated upper power law with `η = 0`. -/
theorem ballUpper_zero : BallUpperPowerLaw 3 (Ising.betaC 3) 0 := by
  obtain ⟨C, hC, hball⟩ := ising3d_critical_ball_le
  refine ⟨9 * C, by positivity, fun R hR => (hball R).trans ?_⟩
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  rw [sub_zero, Real.rpow_two]
  have hsq : (2 * (R : ℝ) + 1) ^ 2 ≤ 9 * (R : ℝ) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hsq hC.le]

/-- The `η ≥ 0` theorem excludes the lower law at `η = -1`. -/
theorem not_ballLower_neg_one : ¬ BallLowerPowerLaw 3 (Ising.betaC 3) (-1) := fun h => by
  have := ising3d_eta_nonneg_of_ballLowerPowerLaw h
  norm_num at this

/-- The shell of radius `5` carries a critical mass between two explicit bounds. -/
example : ∃ C : ℝ, 0 < C ∧
    1 / (6 * Real.tanh (Ising.betaC 3)) ≤
        ∑ z ∈ boxShell 3 5, freePhysTwoPoint 3 (Ising.betaC 3) z ∧
      ∑ z ∈ boxShell 3 5, freePhysTwoPoint 3 (Ising.betaC 3) z ≤ C * 121 := by
  obtain ⟨C, hC, h⟩ := ising3d_critical_shell_le
  refine ⟨C, hC, ising3d_critical_shell_ge 5, ?_⟩
  have := h 5
  norm_num at this
  exact this

/-- The dyadic annulus `B_4 \ B_2` carries critical mass at least `2 / (6 tanh β_c)`. -/
example : (2 : ℝ) / (6 * Real.tanh (Ising.betaC 3)) ≤
    ∑ z ∈ boxAnnulus 3 2 4, freePhysTwoPoint 3 (Ising.betaC 3) z := by
  obtain ⟨_, _, h⟩ := ising3d_critical_dyadic_annulus_two_sided
  exact_mod_cast (h 2).1

/-- The shell of radius `1` in `ℤ³` has at least `24` sites (in fact `26`). -/
example : (24 : ℝ) ≤ ((boxShell 3 1).card : ℝ) := by
  simpa using boxShell_three_card_ge (le_refl 1)

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.Ising3DIRBounds
