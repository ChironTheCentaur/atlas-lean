/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawTwoSepMirror
public import Mathlib

/-!
# Tests for `Scaling.LawTwoSepMirror`

Axiom audit of every declaration (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawTwoSepMirror

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.MirrorFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.MirrorFrame

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.MirrorFrame.scale_n' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.MirrorFrame.scale_n

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.MirrorFrame.scale_m' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.MirrorFrame.scale_m

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.MirrorFrame.L_n' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.MirrorFrame.L_n

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.MirrorFrame.τ_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.MirrorFrame.τ_eq

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.MirrorFrame.L_τ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.MirrorFrame.L_τ

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.MirrorFrame.contDiff_τ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.MirrorFrame.contDiff_τ

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.MirrorFrame.τ_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.MirrorFrame.τ_frame

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.MirrorFrame.L_planeRot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.MirrorFrame.L_planeRot

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.planeRot_e' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.planeRot_e

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.norm_single_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.norm_single_le

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.MirrorFrame.ofCoord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.MirrorFrame.ofCoord

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.swapPlane' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.swapPlane

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.MirrorFrame.ofCoordSwap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.MirrorFrame.ofCoordSwap

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.diagPlane' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.diagPlane

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.MirrorFrame.ofDiag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.MirrorFrame.ofDiag

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.sector_height' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.sector_height

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.sector_const_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.sector_const_pos

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.mem_tsupport_rotTests' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.mem_tsupport_rotTests

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.exists_offsetBox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.exists_offsetBox

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.contDiff_rotTests' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.contDiff_rotTests

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.hasCompactSupport_rotTests' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.hasCompactSupport_rotTests

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.abs_le_of_τ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.abs_le_of_τ

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawTwoSepMirror
