/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepProfile
public import Mathlib

/-!
# Tests for `Scaling.LawSepProfile`

Axiom audit of 21 declarations (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSepProfile

open StatMech.Ising.Scaling.Law.SepBlock

/-- Control (backs the FALSE plant "χ supported in [-1,1]²"): `cχ` is nonzero at `(9/8, 0)`. -/
example : cχ (9 / 8, 0) ≠ 0 := by
  have : ((9 / 8 : ℝ), (0 : ℝ)) ∈ Function.support cχ := by
    unfold cχ sqBump; rw [ContDiffBump.support_eq, Metric.mem_ball, dist_zero_right,
      Prod.norm_def]; norm_num
  exact this

/-- Control (backs the FALSE plant "ρ supported in (-1/4,1/4)²"): `cρ (3/8, 0) ≠ 0`. -/
example : cρ (3 / 8, 0) ≠ 0 := by
  have : ((3 / 8 : ℝ), (0 : ℝ)) ∈ Function.support cρ := by
    unfold cρ sqBump; rw [ContDiffBump.support_eq, Metric.mem_ball, dist_zero_right,
      Prod.norm_def]; norm_num
  exact this

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.chartL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.chartL

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.qiuFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.qiuFrame

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.blockPos_eq_qiu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.blockPos_eq_qiu

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.blockAmp_eq_qiuAmp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.blockAmp_eq_qiuAmp

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.qiuShifted_add_I' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.qiuShifted_add_I

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.qiuMu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.qiuMu

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.continuous_blockAmp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.continuous_blockAmp

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.blockAmp_supp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.blockAmp_supp

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.integrable_blockAmp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.integrable_blockAmp

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.sqBump_supp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.sqBump_supp

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.sqBump_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.sqBump_one

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.cf_supp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.cf_supp

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.abs_cf_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.abs_cf_le

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.continuous_cf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.continuous_cf

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.perp_perp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.perp_perp

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.concrete_planar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.concrete_planar

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.concreteProfile' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.concreteProfile

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.coordQiuFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.coordQiuFrame

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.diagQiuFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.diagQiuFrame

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.concrete_coord_mu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.concrete_coord_mu

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.concrete_coord_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.concrete_coord_integrable

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSepProfile
