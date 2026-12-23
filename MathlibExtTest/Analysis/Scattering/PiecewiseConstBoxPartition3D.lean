/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.PiecewiseConstBoxPartition3D

open MathlibExt.Analysis.Scattering.PiecewiseConstBoxPartition3D

/--
info: 'MathlibExt.Analysis.Scattering.PiecewiseConstBoxPartition3D.reach_dir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms reach_dir

/--
info: 'MathlibExt.Analysis.Scattering.PiecewiseConstBoxPartition3D.reach_shell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms reach_shell

/--
info: 'MathlibExt.Analysis.Scattering.PiecewiseConstBoxPartition3D.hasFacePatch_of_box' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFacePatch_of_box

/--
info: 'MathlibExt.Analysis.Scattering.PiecewiseConstBoxPartition3D.hasExtent_of_boxCover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasExtent_of_boxCover

/--
info: 'MathlibExt.Analysis.Scattering.PiecewiseConstBoxPartition3D.harrachDefinite_of_boxCover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms harrachDefinite_of_boxCover

/--
info: 'MathlibExt.Analysis.Scattering.PiecewiseConstBoxPartition3D.pc_lipschitz_stability_boxCover_3D_H1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pc_lipschitz_stability_boxCover_3D_H1

/--
info: 'MathlibExt.Analysis.Scattering.PiecewiseConstBoxPartition3D.isBoxCover_single' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isBoxCover_single
