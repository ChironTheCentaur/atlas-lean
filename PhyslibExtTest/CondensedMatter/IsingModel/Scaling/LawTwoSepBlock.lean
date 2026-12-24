/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawTwoSepBlock
public import Mathlib

/-!
# Tests for `Scaling.LawTwoSepBlock`

Axiom audit of every declaration (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawTwoSepBlock

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.signIdx' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.signIdx

/--
info: 'StatMech.Ising.Scaling.Law.SlabBlockData.signed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SlabBlockData.signed

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.unit_mul_self_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.unit_mul_self_real

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.qiuPos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.qiuPos

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.qiuPos_D' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.qiuPos_D

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.qiuPos_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.qiuPos_pos

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.offsetTranslate_slab' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.offsetTranslate_slab

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.qiuPlanar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.qiuPlanar

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.qiuTrans' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.qiuTrans

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.qiuShifted_phase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.qiuShifted_phase

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.gapShift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.gapShift

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.pairFn_qiu_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.pairFn_qiu_eq_integral

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.blockFn_qiu_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.blockFn_qiu_eq_integral

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.EdgeTests.ofQiu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.EdgeTests.ofQiu

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.blkTest_qiuBlockData_signed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.blkTest_qiuBlockData_signed

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawTwoSepBlock
