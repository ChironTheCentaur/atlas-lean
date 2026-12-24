/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawStripMove
public import Mathlib

/-!
# Tests for `Scaling.LawStripMove`

Axiom audit of the headlines (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawStripMove

open StatMech.Ising.Scaling.LawStripRep

/--
info: 'StatMech.Ising.Scaling.LawStripRep.cutDecay_hol' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cutDecay_hol

/--
info: 'StatMech.Ising.Scaling.LawStripRep.invSemi_tanU_hvec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms invSemi_tanU_hvec

/--
info: 'StatMech.Ising.Scaling.LawStripRep.offsetPt_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms offsetPt_frame

/--
info: 'StatMech.Ising.Scaling.LawStripRep.offsetBox_rot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms offsetBox_rot

/--
info: 'StatMech.Ising.Scaling.LawStripRep.norm_planeRotL_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_planeRotL_le

/--
info: 'StatMech.Ising.Scaling.LawStripRep.exists_bound_iteratedFDeriv_rot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_bound_iteratedFDeriv_rot

/--
info: 'StatMech.Ising.Scaling.LawStripRep.chartToLaw_invSemi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms chartToLaw_invSemi

/--
info: 'StatMech.Ising.Scaling.LawStripRep.chartToLaw_moveR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms chartToLaw_moveR

/--
info: 'StatMech.Ising.Scaling.LawStripRep.chartToLaw_moveL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms chartToLaw_moveL

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawStripMove
