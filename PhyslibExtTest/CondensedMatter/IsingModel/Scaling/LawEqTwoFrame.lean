/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawEqTwoFrame
public import Mathlib

/-!
# Tests for `Scaling.LawEqTwoFrame`

Axiom audit of every theorem of the file (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawEqTwoFrame

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.EvenScales.x_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.EvenScales.x_pos

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.EvenScales.x_le_exp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.EvenScales.x_le_exp

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.EvenScales.x_le_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.EvenScales.x_le_scale

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.EvenScales.x_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.EvenScales.x_le

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.EvenScales.t_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.EvenScales.t_pos

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.EvenScales.x_le_t' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.EvenScales.x_le_t

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.EvenScales.t_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.EvenScales.t_le

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.EvenScales.κ_mul_h' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.EvenScales.κ_mul_h

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.EvenScales.h_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.EvenScales.h_pos

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.EvenScales.κh_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.EvenScales.κh_pos

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.EvenScales.κh_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.EvenScales.κh_le

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.EvenScales.h_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.EvenScales.h_le

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.EvenScales.h_le_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.EvenScales.h_le_scale

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.realVec_evenShift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.realVec_evenShift

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.isSuppDense_evenBase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.isSuppDense_evenBase

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.isQiuBlock_evenL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.isQiuBlock_evenL

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.isQiuBlock_evenR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.isQiuBlock_evenR

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.evenBd_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.evenBd_nonneg

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.evenProfile_A_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.evenProfile_A_le

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.evenProfile_B_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.evenProfile_B_le

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.evenSup_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.evenSup_nonneg

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.abs_evenBase_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.abs_evenBase_le

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.evenC_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.evenC_pos

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.polarConst_evenRaw_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.polarConst_evenRaw_le

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.evenK₄_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.evenK₄_pos

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.evenK₄_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.evenK₄_le

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.lawPolarData_signed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.lawPolarData_signed

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.eLpNorm_signed_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.eLpNorm_signed_le

/--
info: 'StatMech.Ising.Scaling.BlockInputs.CoeffDecay.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.BlockInputs.CoeffDecay.mono

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.realL4_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.realL4_mono

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.hasEvenChart_of_strip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.hasEvenChart_of_strip

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.eqTwo_of_strip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.eqTwo_of_strip

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.eqTwo_of_strip_pinned' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.eqTwo_of_strip_pinned

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.eqTwo_all_of_strip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Law.TwoSep.eqTwo_all_of_strip

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawEqTwoFrame
