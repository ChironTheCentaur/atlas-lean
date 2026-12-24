/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawQiuTower
public import Mathlib

/-!
# Tests for `Scaling.LawQiuTower`

Necessity controls (each backs a FALSE plant of the gate):
* the box enters the polar constant: `boxConst 3 1 < boxConst 3 2`, so the chain box must stay
  bounded (`N_k h_k ≤ H`);
* `cs ≤ 1/8` is needed for `h ≤ 1/4`: at `cs = 1`, `Y = 0` every `h > cs e^0 = 1`;
* `N h ≤ c_s (K₀ + 1)` (without the factor 2) fails at `K₀ = 1/2`, `Y = 0`, `h = 2 c_s`
  (`N = 1`);
* `hK` forces `K₀ > 0` only through `1 ≤ …`: with `0 ≤ …` instead, `K₀ = 0` satisfies it.

Axiom audit of 25 declarations.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawQiuTower

open StatMech.Ising.Scaling.Law StatMech.Ising.Scaling.Law.Polar

/-- Control: the polar constant grows with the box. -/
example : boxConst 3 1 < boxConst 3 2 := by unfold boxConst; norm_num

/-- Control: at `cs = 1`, `Y = 0` a height above `cs e^0` exceeds `1/4`. -/
example (h : ℝ) (hh : 1 * Real.exp (-(1 * 0)) < h) : ¬ h ≤ 1 / 4 := by
  simp at hh; intro h'; linarith

/-- Control: without the factor `2`, `N h ≤ c_s (K₀+1)` fails (`K₀ = 1/2`, `Y = 0`, `h = 2`,
`c_s = 1`). -/
example : ¬ ((⌈(1 / 2 : ℝ) * Real.exp (1 * 0)⌉₊ : ℝ) * 2 ≤ 1 * (1 / 2 + 1)) := by
  have : ⌈(1 / 2 : ℝ) * Real.exp (1 * 0)⌉₊ = 1 := by
    simp only [mul_zero, Real.exp_zero, mul_one]; rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
  rw [this]; norm_num

/-- Control: `0 ≤ K₀ cos(μ a₀)(1 - e^{-2μ})` holds at `K₀ = 0`. -/
example (μ a₀ : ℝ) : (0 : ℝ) ≤ 0 * Real.cos (μ * a₀) * (1 - Real.exp (-(2 * μ))) := by simp

/--
info: 'StatMech.Ising.Scaling.Law.boxConst_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.boxConst_mono

/--
info: 'StatMech.Ising.Scaling.Law.polarConst_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.polarConst_mono

/--
info: 'StatMech.Ising.Scaling.Law.polarConst_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.polarConst_mul

/--
info: 'StatMech.Ising.Scaling.Law.abs_qiuTower_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.abs_qiuTower_le

/--
info: 'StatMech.Ising.Scaling.Law.tests_subset_qiuTower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.tests_subset_qiuTower

/--
info: 'StatMech.Ising.Scaling.Law.exists_qiuHeights' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.exists_qiuHeights

/--
info: 'StatMech.Ising.Scaling.Law.natCeil_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.natCeil_mul_le

/--
info: 'StatMech.Ising.Scaling.Law.exists_qiuHeights_N' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.exists_qiuHeights_N

/--
info: 'StatMech.Ising.Scaling.Law.realVec_qiuShift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.realVec_qiuShift

/--
info: 'StatMech.Ising.Scaling.Law.chainBox_qiuTower_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.chainBox_qiuTower_le

/--
info: 'StatMech.Ising.Scaling.Law.polarConst_qiuTower_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.polarConst_qiuTower_le

/--
info: 'StatMech.Ising.Scaling.Law.eq_one_qiu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.eq_one_qiu

/--
info: 'StatMech.Ising.Scaling.Law.qiuH_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.qiuH_spec

/--
info: 'StatMech.Ising.Scaling.Law.qiuH_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.qiuH_pos

/--
info: 'StatMech.Ising.Scaling.Law.qiuH_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.qiuH_le

/--
info: 'StatMech.Ising.Scaling.Law.K₀_pos_of_hK' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.K₀_pos_of_hK

/--
info: 'StatMech.Ising.Scaling.Law.eq_one_qiuAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.eq_one_qiuAt

/--
info: 'StatMech.Ising.Scaling.Law.abs_qiuFam_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.abs_qiuFam_le

/--
info: 'StatMech.Ising.Scaling.Law.tests_subset_qiuFam' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.tests_subset_qiuFam

/--
info: 'StatMech.Ising.Scaling.Law.chainBox_qiuFam_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.chainBox_qiuFam_le

/--
info: 'StatMech.Ising.Scaling.Law.polarConst_qiuFam_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.polarConst_qiuFam_le

/--
info: 'StatMech.Ising.Scaling.Law.qiuHw_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.qiuHw_spec

/--
info: 'StatMech.Ising.Scaling.Law.qiuHw_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.qiuHw_pos

/--
info: 'StatMech.Ising.Scaling.Law.qiuHw_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.qiuHw_le

/--
info: 'StatMech.Ising.Scaling.Law.natCeil_mul_le_of_window' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.natCeil_mul_le_of_window

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawQiuTower
