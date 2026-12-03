/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.Ising4DPointwiseIR

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.Ising4DPointwiseIR`

* A concrete orthant comparison `G(10 e₀) ≤ G(1, 2, 3, 4)` and a swap symmetry.
* The pointwise axis bound at `n = 10` and the shell upper power law with `η = 0`.
* The finite-box bound at a concrete pair of sites in `B_2`.
* A shell lower power law with `η = -1` is impossible at `β_c(4)`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.Ising4DPointwiseIR

open _root_.StatMech _root_.StatMech.Ising _root_.StatMech.Ising.Triviality
open _root_.StatMech.Lattice _root_.StatMech.Sharpness _root_.StatMech.Ising.Infrared

/-- Orthant comparison at a concrete point: `G(10 e₀) ≤ G(1, 2, 3, 4)` for every `β ≥ 0`. -/
theorem orthant_1234 {β : ℝ} (hβ : 0 ≤ β) :
    freePhysTwoPoint 4 β ![10, 0, 0, 0] ≤ freePhysTwoPoint 4 β ![1, 2, 3, 4] := by
  have h := freePhysTwoPoint4_axis_le_orthant hβ 1 2 3 4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-- Swap symmetry from the diagonal reflection through the origin. -/
theorem swap_4231 {β : ℝ} (hβ : 0 ≤ β) :
    freePhysTwoPoint 4 β ![4, 2, 3, 1] = freePhysTwoPoint 4 β ![1, 2, 3, 4] :=
  freePhysTwoPoint4_swap03 hβ 1 2 3 4

/-- The pointwise axis bound at distance `10`. -/
theorem axis_ten :
    ∃ C : ℝ, 0 < C ∧ freePhysTwoPoint 4 (Ising.betaC 4) ![10, 0, 0, 0] ≤ C / 100 := by
  obtain ⟨C, hC, h⟩ := ising4d_critical_axis_le
  exact ⟨C, hC, by simpa using (h 10 (by norm_num)).trans_eq (by norm_num)⟩

/-- The pointwise upper law holds with the mean-field exponent `η = 0`. -/
theorem shellUpper_zero : ShellUpperPowerLaw 4 (Ising.betaC 4) 0 :=
  ising4d_shellUpperPowerLaw_zero

/-- A shell lower power law with `η = -1` (`G ≥ c / r`) is impossible at `β_c(4)`. -/
theorem not_shellLower_neg_one : ¬ ShellLowerPowerLaw 4 (Ising.betaC 4) (-1) := by
  intro h
  have := ising4d_eta_nonneg_of_shellLowerPowerLaw h
  norm_num at this

/-- The finite-box pointwise bound, specialised to `S = B_2`. -/
theorem box_two (x u : {v // v ∈ boxFinset 4 2}) (hux : u ≠ x) :
    ∃ C : ℝ, 0 < C ∧
      twoPt (graphS 4 (boxFinset 4 2)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 2))) x u ≤
        C / ((Finset.univ.sup fun i => (u.1 i - x.1 i).natAbs : ℕ) : ℝ) ^ 2 := by
  obtain ⟨C, hC, h⟩ := ising4d_critical_box_pointwise_ir
  exact ⟨C, hC, h _ x u hux⟩

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.Ising4DPointwiseIR
