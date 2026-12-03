/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.IsingUnconditionalMeanFieldBounds

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Criticality.IsingUnconditionalMeanFieldBounds`

* The integration lemma on `f(t) = 1 / (1 - t)`, which solves `f' = f²` on `(0, 1)` with equality.
* The unconditional lattice facts in `d = 3`: `χ(β_c) = ∞` and blow-up below `β_c`.
* The `d = 3` form of `γ ≥ 1`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Criticality.IsingUnconditionalMeanFieldBounds

open _root_.StatMech.Ising _root_.StatMech.Ising.Criticality _root_.StatMech.Ising.Triviality
open Set

/-- `f(t) = (1 - t)⁻¹` is the extremal case: `1 ≤ 1 · (1 - s) · f(s)` with equality. -/
example {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : 1 ≤ 1 * (1 - s) * (1 - s)⁻¹ := by
  have : (1 - s) * (1 - s)⁻¹ = 1 := mul_inv_cancel₀ (by linarith [hs.2])
  rw [one_mul, this]

/-- `β_c(3)`. -/
local notation "βc3" => _root_.StatMech.Ising.betaC 3

/-- The critical three-dimensional free two-point function is not summable. -/
example : ¬ Summable (freePhysTwoPoint 3 βc3) :=
  imf_freePhys_not_summable_at_betaC (d := 3) (by norm_num)

/-- The three-dimensional free susceptibility exceeds `10⁶` somewhere in `(β_c/2, β_c)`. -/
example : ∃ t ∈ Ioo (βc3 / 2) βc3, (10 : ℝ) ^ 6 ≤ isingFreeSusc 3 t := by
  have h := ising_betaC_pos_of_two_le (d := 3) (by norm_num)
  exact imf_freeSusc_unbounded (d := 3) (by norm_num) (by positivity) (by linarith) _

/-- `γ ≥ 1` in `d = 3`, from the Lebowitz Prop. -/
example (hL : IsingFreeSuscLebowitzODE 3) {β : ℝ} (h0 : 0 < β) (h : β < βc3) :
    1 / (6 * (βc3 - β)) ≤ isingFreeSusc 3 β :=
  ising_gamma_ge_one_three hL h0 h

/-- The plus-state version in `d = 3`. -/
example (hL : IsingFreeSuscLebowitzODE 3) {β : ℝ} (h0 : 0 < β) (h : β < βc3) :
    1 / ((2 * ((3 : ℕ) : ℝ)) * (βc3 - β)) ≤ isingPlusSusc 3 β :=
  ising_gamma_ge_one_plus (by norm_num) hL h0 h

end PhyslibExtTest.CondensedMatter.IsingModel.Criticality.IsingUnconditionalMeanFieldBounds
