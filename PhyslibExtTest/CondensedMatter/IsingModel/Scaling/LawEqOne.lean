/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawEqOne
public import Mathlib

/-!
# Tests for `Scaling.LawEqOne`

Necessity controls (each backs a FALSE plant of the gate):
* at `N = 0` the rate is identically `1` (`1/(2·0) = 0`), so `tendsto_truncRate` needs `1 ≤ N`;
* the truncation difference at level `(2, 3)` is nonzero at `z = 5/2`, where the tail above the
  LARGER level `3` vanishes: the difference is dominated by the tail above the smaller level only.

Axiom audit of 12 declarations.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawEqOne

open StatMech.Ising.Scaling.Law StatMech.Ising.Scaling.SlabInsertion

/-- Control: the rate at `N = 0` is `1`, not tending to `0`. -/
example (d A₀ : ℕ) (Bd : ℝ) (L : ℕ) : truncRate d A₀ Bd 0 L = 1 := by
  simp [truncRate]

/-- Control: `truncC 3 (5/2) - truncC 2 (5/2) ≠ 0` while `‖5/2‖ ≤ 3`. -/
example : truncC 3 (5 / 2 : ℂ) - truncC 2 (5 / 2 : ℂ) ≠ 0 ∧ ‖(5 / 2 : ℂ)‖ ≤ 3 := by
  have h3 : truncC 3 (5 / 2 : ℂ) = 5 / 2 := truncC_of_le (by norm_num) (by
    rw [show (5 / 2 : ℂ) = ((5 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]; norm_num)
  have hn : ‖(5 / 2 : ℂ)‖ = 5 / 2 := by
    rw [show (5 / 2 : ℂ) = ((5 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]; norm_num
  refine ⟨?_, by rw [hn]; norm_num⟩
  rw [h3, truncC, hn, max_eq_right (by norm_num)]
  norm_num

/--
info: 'StatMech.Ising.Scaling.Law.truncRate_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.truncRate_pos

/--
info: 'StatMech.Ising.Scaling.Law.tendsto_truncRate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.tendsto_truncRate

/--
info: 'StatMech.Ising.Scaling.Law.SlabBlockData.β_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SlabBlockData.β_apply

/--
info: 'StatMech.Ising.Scaling.Law.SlabBlockData.continuous_β' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SlabBlockData.continuous_β

/--
info: 'StatMech.Ising.Scaling.Law.SlabBlockData.eLpNorm_β_le_r' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SlabBlockData.eLpNorm_β_le_r

/--
info: 'StatMech.Ising.Scaling.Law.SlabBlockData.norm_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SlabBlockData.norm_tail

/--
info: 'StatMech.Ising.Scaling.Law.SlabBlockData.aestronglyMeasurable_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SlabBlockData.aestronglyMeasurable_tail

/--
info: 'StatMech.Ising.Scaling.Law.SlabBlockData.polar_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SlabBlockData.polar_tail

/--
info: 'StatMech.Ising.Scaling.Law.SlabBlockData.lawCost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SlabBlockData.lawCost

/--
info: 'StatMech.Ising.Scaling.Law.SlabBlockData.lawCostSub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SlabBlockData.lawCostSub

/--
info: 'StatMech.Ising.Scaling.Law.SlabBlockData.lawCharts_cauchy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SlabBlockData.lawCharts_cauchy

/--
info: 'StatMech.Ising.Scaling.Law.eq_one_law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.eq_one_law

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawEqOne
