/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumOSRotDeriv
public import Mathlib

/-!
# Tests for `Scaling.ContinuumOSRotDeriv`

Axiom audit of the tangential derivatives `V₁`, `V₂` of the rotated chart vectors (R5).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContinuumOSRotDeriv

open StatMech.Ising.Scaling.Transfer

/--
info: 'StatMech.Ising.Scaling.Transfer.planeRot_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms planeRot_add_smul

/--
info: 'StatMech.Ising.Scaling.Transfer.planeRot_single_j' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms planeRot_single_j

/--
info: 'StatMech.Ising.Scaling.Transfer.dirD_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms dirD_add_smul

/--
info: 'StatMech.Ising.Scaling.Transfer.hasDerivAt_rot_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms hasDerivAt_rot_shift

/--
info: 'StatMech.Ising.Scaling.Transfer.mem_cube_of_mem_tsupport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms mem_cube_of_mem_tsupport

/--
info: 'StatMech.Ising.Scaling.Transfer.RotAdm.goodT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms RotAdm.goodT

/--
info: 'StatMech.Ising.Scaling.Transfer.RotAdm.supportedIn_dirD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms RotAdm.supportedIn_dirD

/--
info: 'StatMech.Ising.Scaling.Transfer.RotAdm.dir' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms RotAdm.dir

/--
info: 'StatMech.Ising.Scaling.Transfer.rotVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms rotVec

/--
info: 'StatMech.Ising.Scaling.Transfer.rotVec1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms rotVec1

/--
info: 'StatMech.Ising.Scaling.Transfer.rotVec2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms rotVec2

/--
info: 'StatMech.Ising.Scaling.Transfer.update_comp_rot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms update_comp_rot

/--
info: 'StatMech.Ising.Scaling.Transfer.derivPair_rotVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms derivPair_rotVec

/--
info: 'StatMech.Ising.Scaling.Transfer.derivPair_rotVec1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms derivPair_rotVec1

/--
info: 'StatMech.Ising.Scaling.Transfer.derivPair_rotVecs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms derivPair_rotVecs

/--
info: 'StatMech.Ising.Scaling.Transfer.rotVec_dir_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms rotVec_dir_split

/--
info: 'StatMech.Ising.Scaling.Transfer.norm_rotVec_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_rotVec_le

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContinuumOSRotDeriv
