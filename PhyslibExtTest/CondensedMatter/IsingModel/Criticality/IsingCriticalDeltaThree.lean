/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.IsingCriticalDeltaThree

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Criticality.IsingCriticalDeltaThree`

* `δ ≥ 3` in `d = 3`: `h ≤ 12 M(β_c(3), h)³` for `0 < h ≤ 1`, no hypotheses.
* The `(0, h₀)` form, matching `ising_delta_ge_three_of_fieldInequality` without its named Prop.
* The integrated field inequality in `d = 4` at `h = 1/2`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Criticality.IsingCriticalDeltaThree

open _root_.StatMech.Ising _root_.StatMech.Ising.Criticality
open _root_.StatMech.Sharpness
open Set

/-- `β_c(3)`. -/
local notation "βc3" => _root_.StatMech.Ising.betaC 3

/-- `δ ≥ 3` in `d = 3`, unconditional. -/
example {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) : h ≤ 4 * 3 * sctInfiniteFieldMag 3 βc3 h ^ 3 := by
  exact_mod_cast ising_delta_ge_three (d := 3) (by norm_num) hh hh1

/-- The `(0, h₀)` form with `h₀ = 1`, no named Prop. -/
example : ∃ c : ℝ, 0 < c ∧ ∀ h ∈ Ioo (0 : ℝ) 1, c * h ≤ sctInfiniteFieldMag 3 βc3 h ^ 3 :=
  ising_delta_ge_three_Ioo (by norm_num) one_pos

/-- The integrated field inequality in `d = 4` at `h = 1/2`. -/
example : (1 / 2 : ℝ) * (1 - sctInfiniteFieldMag 4 (betaC 4) (1 / 2) ^ 2) ≤
    2 * (4 : ℕ) * sctInfiniteFieldMag 4 (betaC 4) (1 / 2) ^ 3 +
      1 / 2 * sctInfiniteFieldMag 4 (betaC 4) (1 / 2) ^ 2 :=
  ising_critical_field_inequality_integrated (by norm_num) (by norm_num)

end PhyslibExtTest.CondensedMatter.IsingModel.Criticality.IsingCriticalDeltaThree
