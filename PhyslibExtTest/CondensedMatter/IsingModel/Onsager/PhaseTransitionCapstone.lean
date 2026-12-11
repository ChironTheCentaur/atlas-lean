/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.PhaseTransitionCapstone

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Onsager.PhaseTransitionCapstone`

* The checkerboard seam bound at `β = 2`: `|p_L(-2) - p_L(2)| ≤ 8 / L`.
* The all-`β` limit at a negative inverse temperature agrees with the ferromagnetic limit at `|β|`.
* The capstone's witness can be taken to be `β ↦ ons_pressure |β|` at `ons_betaC`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Onsager.PhaseTransitionCapstone

open Filter Topology _root_.StatMech _root_.StatMech.Onsager

-- The seam bound at `β = 2` on the `L × L` torus.
example (L : ℕ) [NeZero L] : |torusFreeEnergy L (-2) - torusFreeEnergy L 2| ≤ 8 / (L : ℝ) :=
  (torusFreeEnergy_neg_dist_le L 2).trans_eq (by norm_num)

-- The antiferromagnetic `β = -1` tori converge to the ferromagnetic pressure at `β = 1`.
example : Tendsto (fun n : ℕ => torusFreeEnergySeq n (-1)) atTop (𝓝 (ons_pressure 1)) := by
  simpa using onsager_free_energy_all_beta (-1)

-- The explicit witness of the capstone.
example : 0 < ons_betaC ∧ ¬ AnalyticAt ℝ (fun β : ℝ => ons_pressure |β|) ons_betaC :=
  ⟨ons_betaC_pos, onsager_free_energy_not_analyticAt_betaC⟩

example : ∃ (F : ℝ → ℝ) (βc : ℝ), 0 < βc ∧
    (∀ β : ℝ, Tendsto (fun n : ℕ => torusFreeEnergySeq n β) atTop (𝓝 (F β))) ∧
      ¬ AnalyticAt ℝ F βc :=
  onsager_2d_phase_transition

end PhyslibExtTest.CondensedMatter.IsingModel.Onsager.PhaseTransitionCapstone
