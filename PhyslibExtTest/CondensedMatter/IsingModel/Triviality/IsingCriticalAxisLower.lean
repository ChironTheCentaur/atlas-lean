/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.IsingCriticalAxisLower
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.IsingCriticalAxisLower`

* The shell `‖x‖_∞ = r` has at most `2 d (2 r + 1)^(d - 1)` sites.
* Shell values are dominated by the axis value.
* Critical axis lower bound `c_d / n^(d - 1) ≤ G_{β_c}(n e_i)` in every `d ≥ 2`, with `d = 4`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.IsingCriticalAxisLower

open StatMech StatMech.Ising StatMech.Ising.Triviality StatMech.Lattice

example (r : ℕ) : ((boxShell 4 r).card : ℝ) ≤ 2 * 4 * (2 * (r : ℝ) + 1) ^ 3 := by
  simpa using boxShell_card_le (d := 4) (by norm_num) r

example {β : ℝ} (hβ : 0 ≤ β) (r : ℕ) (x : Site 4) (hx : x ∈ boxShell 4 r) :
    freePhysTwoPoint 4 β x ≤ freePhysTwoPoint 4 β (Pi.single 0 (r : ℤ)) :=
  freePhysTwoPoint_le_axis_of_mem_boxShell hβ r hx 0

example : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∀ i : Fin 4,
    c / (n : ℝ) ^ 3 ≤ freePhysTwoPoint 4 (Ising.betaC 4) (Pi.single i (n : ℤ)) := by
  simpa using critical_ising_axis_lower_exists (d := 4) (by norm_num)

example (n : ℕ) (hn : 1 ≤ n) :
    criticalAxisConst 4 / (n : ℝ) ^ 3 ≤
      freePhysTwoPoint 4 (Ising.betaC 4) (Pi.single 0 (n : ℤ)) := by
  simpa using critical_ising_axis_ge_pow (d := 4) (by norm_num) hn 0

example : 0 < criticalAxisConst 4 := criticalAxisConst_pos (by norm_num)

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.IsingCriticalAxisLower
