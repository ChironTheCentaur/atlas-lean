/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.Ising3DPointwiseIR

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.Ising3DPointwiseIR`

* Concrete MMS comparisons: `G(6 e₀) ≤ G(1, 2, 3)` and the swap symmetry `G(2, 1, 3) = G(1, 2, 3)`.
* The pointwise axis bound at `n = 10` and the shell upper power law with `η = 0`.
* The axis `η` interface rules out `η = -1`, and a shell lower power law feeds it.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.Ising3DPointwiseIR

open _root_.StatMech _root_.StatMech.Ising _root_.StatMech.Ising.Triviality

/-- Orthant comparison at a concrete point: `G(6 e₀) ≤ G(1, 2, 3)` for every `β ≥ 0`. -/
theorem orthant_123 {β : ℝ} (hβ : 0 ≤ β) :
    freePhysTwoPoint 3 β ![6, 0, 0] ≤ freePhysTwoPoint 3 β ![1, 2, 3] := by
  have h := freePhysTwoPoint_axis_le_orthant hβ 1 2 3 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-- Swap symmetry from the diagonal reflection through the origin. -/
theorem swap_213 {β : ℝ} (hβ : 0 ≤ β) :
    freePhysTwoPoint 3 β ![2, 1, 3] = freePhysTwoPoint 3 β ![1, 2, 3] :=
  freePhysTwoPoint_swap01 hβ 1 2 3

/-- The pointwise axis bound at distance `10`. -/
theorem axis_ten : ∃ C : ℝ, 0 < C ∧ freePhysTwoPoint 3 (Ising.betaC 3) ![10, 0, 0] ≤ C / 10 := by
  obtain ⟨C, hC, h⟩ := ising3d_critical_axis_le
  exact ⟨C, hC, by simpa using h 10 (by norm_num)⟩

/-- The pointwise upper law holds with the mean-field exponent `η = 0`. -/
theorem shellUpper_zero : ShellUpperPowerLaw 3 (Ising.betaC 3) 0 :=
  ising3d_shellUpperPowerLaw_zero

/-- An axis lower power law with `η = -1` (`G(n e₀) ≥ c`) is impossible at `β_c(3)`. -/
theorem not_axisLower_neg_one : ¬ AxisLowerPowerLaw (Ising.betaC 3) (-1) := by
  intro h
  have := ising3d_eta_nonneg_of_axisLowerPowerLaw h
  norm_num at this

/-- A pointwise shell lower power law forces `η ≥ 0` through the axis route. -/
theorem eta_nonneg_of_shell_via_axis {η : ℝ}
    (h : ShellLowerPowerLaw 3 (Ising.betaC 3) η) : 0 ≤ η :=
  ising3d_eta_nonneg_of_axisLowerPowerLaw (AxisLowerPowerLaw.of_shell h)

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.Ising3DPointwiseIR
