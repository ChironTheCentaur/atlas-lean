/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawTwoSepSide
public import Mathlib

/-!
# Tests for `Scaling.LawTwoSepSide`

Axiom audit of every declaration (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawTwoSepSide

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.integral_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.integral_sign

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.planarPt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.planarPt

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.continuous_planarPt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.continuous_planarPt

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.planarPt_L' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.planarPt_L

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.planarPt_Y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.planarPt_Y

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.perp_planarPt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.perp_planarPt

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.perp_add'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.perp_add'

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.perp_perp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.perp_perp

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.planarWt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.planarWt

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.planarMass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.planarMass

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.continuous_planarWt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.continuous_planarWt

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.hasCompactSupport_planarWt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.hasCompactSupport_planarWt

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.integrable_planarWt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.integrable_planarWt

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.continuous_perp'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.continuous_perp'

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.continuous_planarMass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.continuous_planarMass

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.abs_planarMass_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.abs_planarMass_le

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.planarMass_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.planarMass_ne

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.planarMass_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.planarMass_add

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.qiuPos_move_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.qiuPos_move_zero

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.fibreMass_qiuPos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.fibreMass_qiuPos

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.plateau' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.plateau

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.continuous_plateau' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.continuous_plateau

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.plateau_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.plateau_eq_one

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.abs_lt_of_plateau_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.abs_lt_of_plateau_ne

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.abs_plateau_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.abs_plateau_le

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.SideData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.SideData

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.SideData.F' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.SideData.F

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.SideData.exists_f_bdd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.SideData.exists_f_bdd

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.SideData.continuous_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.SideData.continuous_mass

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.SideData.continuous_F' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.SideData.continuous_F

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.SideData.exists_F_bdd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.SideData.exists_F_bdd

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.SideData.exists_F_box' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.SideData.exists_F_box

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.SideData.exists_ρ₀_bdd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.SideData.exists_ρ₀_bdd

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.SideData.profile' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.SideData.profile

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.SideData.qiuTrans_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.SideData.qiuTrans_eq

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.qiuSide' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.qiuSide

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.isQiuSide_qiuSide' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.isQiuSide_qiuSide

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.abs_le_of_qiuSide_amp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.abs_le_of_qiuSide_amp

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawTwoSepSide
