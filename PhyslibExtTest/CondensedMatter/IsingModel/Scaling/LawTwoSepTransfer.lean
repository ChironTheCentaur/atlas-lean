/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawTwoSepTransfer
public import Mathlib

/-!
# Tests for `Scaling.LawTwoSepTransfer`

Axiom audit of every declaration (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawTwoSepTransfer

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.carry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.carry

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.adjoint_isometry_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.adjoint_isometry_apply

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.carry_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.carry_apply

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.carry_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.carry_comp

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.inner_carry_carry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.inner_carry_carry

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.norm_carry_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.norm_carry_le

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.differentiableOn_carry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.differentiableOn_carry

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.continuous_carry_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.continuous_carry_apply

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.chartJ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.chartJ

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.isingSemi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.isingSemi

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.lawP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.lawP

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.lawU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.lawU

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.differentiableOn_lawP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.differentiableOn_lawP

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.norm_lawP_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.norm_lawP_le

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.norm_lawU_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.norm_lawU_le

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.continuous_lawU_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.continuous_lawU_apply

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.goodTests_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.goodTests_mono

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.halfCls_monoHalf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.halfCls_monoHalf

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.lawPairRS_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.lawPairRS_mono

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.timeShift_kvec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.timeShift_kvec

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.Qc_isingU_hvec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.Qc_isingU_hvec

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.lawPairRS_lawP_lawU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.lawPairRS_lawP_lawU

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.cKernel_shift_eq_pairTests' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.cKernel_shift_eq_pairTests

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.momentAct_lawP_lawU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.momentAct_lawP_lawU

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.gap

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.kerScal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.kerScal

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.qiuKernelFn_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.qiuKernelFn_real

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.MomentAct.smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.MomentAct.smul

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.momentAct_qiuKernelFn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.momentAct_qiuKernelFn

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawTwoSepTransfer
