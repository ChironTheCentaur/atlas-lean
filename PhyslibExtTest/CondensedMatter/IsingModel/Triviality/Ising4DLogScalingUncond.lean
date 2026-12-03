/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.Ising4DLogScalingUncond

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.Ising4DLogScalingUncond`

* `log χ / log (1 / (β_c - β)) → 1` in `d = 4`, with no hypothesis.
* The packed two-sided logarithmic window in `d = 4`, with no hypothesis.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.Ising4DLogScalingUncond

open _root_.StatMech.Ising _root_.StatMech.Ising.Triviality Set Filter Topology

/-- The log ratio tends to `1`, with no hypothesis. -/
example :
    Tendsto (fun β => Real.log (isingSusc 4 β) /
        Real.log (1 / (_root_.StatMech.Ising.betaC 4 - β)))
      (𝓝[<] _root_.StatMech.Ising.betaC 4) (𝓝 1) :=
  ising4dSusc_log_ratio_tendsto_one_uncond

/-- The two-sided window, with no hypothesis: its lower bound at a point of the window. -/
example : ∃ β₁ : ℝ, β₁ < _root_.StatMech.Ising.betaC 4 ∧
    ∀ β ∈ Ico β₁ (_root_.StatMech.Ising.betaC 4),
      1 / (8 * (_root_.StatMech.Ising.betaC 4 - β)) ≤ isingSusc 4 β := by
  obtain ⟨β₁, c, A, K, _, h1lt, _, _, _, hwin⟩ := ising4dSusc_log_window_uncond
  exact ⟨β₁, h1lt, fun β hβ => (hwin β hβ).1⟩

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.Ising4DLogScalingUncond
