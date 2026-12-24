/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.CutDecay

/-! Tests for `CutSuffix`, `CutMesh`, `CutAssembly` and `CutDecay` (Qiu `sec:raw`, pieces 3e-4a..d):
the statements in the shapes the consumers use, and an axiom audit of the headlines. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.CutDecay

open StatMech.Ising.Scaling StatMech.Ising.Scaling.RawDiffInversion
open StatMech.Ising.Scaling.CutDecay StatMech.Ising.Scaling.Transfer

/-- `eq:rawdiff` for two points (`k = 2`), unconditionally. -/
example : RawDiffBound 3 2 := rawDiffBound_holds 2

/-- The frequency decay at order `5` for three points. -/
example : RawDiffOrder.HcutDecayOrd 5 3 := hcutDecayOrd_holds 5 3

/--
info: 'StatMech.Ising.Scaling.CutSuffix.norm_Hcut_le_of_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.CutSuffix.norm_Hcut_le_of_margin

/--
info: 'StatMech.Ising.Scaling.CutMesh.norm_Hcut_le_exp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.CutMesh.norm_Hcut_le_exp

/--
info: 'StatMech.Ising.Scaling.CutMesh.suffB_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.CutMesh.suffB_le

/--
info: 'StatMech.Ising.Scaling.CutAssembly.mesh_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.CutAssembly.mesh_bound

/--
info: 'StatMech.Ising.Scaling.CutDecay.hcutDecayOrd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.CutDecay.hcutDecayOrd

/--
info: 'StatMech.Ising.Scaling.CutDecay.hcutDecay_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.CutDecay.hcutDecay_holds

/--
info: 'StatMech.Ising.Scaling.CutDecay.rawDiffBound_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.CutDecay.rawDiffBound_holds

/--
info: 'StatMech.Ising.Scaling.CutDecay.rawDiffBoundOrd_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.CutDecay.rawDiffBoundOrd_holds

/--
info: 'StatMech.Ising.Scaling.CutDecay.eq_defect_of_rot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.CutDecay.eq_defect_of_rot

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.CutDecay
