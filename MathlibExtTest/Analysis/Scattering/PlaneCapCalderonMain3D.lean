/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D

open MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D.mem_closedBox3_iff'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_closedBox3_iff'

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D.mem_boxSetND_iff'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_boxSetND_iff'

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D.norm_capPole_sub_capShift_gt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_capPole_sub_capShift_gt

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D.contDiff_capCutoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_capCutoff

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D.capCutoff_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capCutoff_eq_one

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D.capCutoff_eq_one_of_mem_closedBox3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capCutoff_eq_one_of_mem_closedBox3

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D.norm_lt_of_capCutoff_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_lt_of_capCutoff_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D.capCutoff_mem_Icc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capCutoff_mem_Icc

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D.fderiv_apply_eq_zero_of_line_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_apply_eq_zero_of_line_const

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D.fderiv_capCutoff_face' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_capCutoff_face

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D.contDiffAt_planeCapCond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiffAt_planeCapCond

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D.capHatCond_eq_of_mem_closedBox3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capHatCond_eq_of_mem_closedBox3

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D.capHatCond_eq_one_of_cutoff_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capHatCond_eq_one_of_cutoff_zero

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D.contDiff_capHatCond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_capHatCond

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D.exists_bounds_planeCapCond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_bounds_planeCapCond

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D.capHatCond_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capHatCond_bounds

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D.fderiv_capHatCond_face' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_capHatCond_face

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D.hasWedgeCollar_capHatCond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasWedgeCollar_capHatCond

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D.poleRadius_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms poleRadius_pos

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D.poleRadius_le_dist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms poleRadius_le_dist

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D.contDiff_capPull' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_capPull

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D.capPull_planeCapMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capPull_planeCapMap

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D.capPull_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capPull_add

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D.capPull_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capPull_sub

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D.vanishesFive_of_forall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vanishesFive_of_forall

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D.forall_of_vanishesFive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms forall_of_vanishesFive

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D.cubeVarQuad_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cubeVarQuad_congr

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D.hasEqualWeakH1SingleFaceDtN_capHatCond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasEqualWeakH1SingleFaceDtN_capHatCond

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D.planeCapCond_face_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeCapCond_face_one

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D.planeCapCond_face_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeCapCond_face_two

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D.planeCapCond_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeCapCond_eq_one

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D.plane_cap_calderon_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms plane_cap_calderon_3D

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D.contDiff_capLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_capLift

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D.capLift_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capLift_pos

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D.capLift_capMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capLift_capMap

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D.capLift_plane' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capLift_plane

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D.capLift_robin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capLift_robin

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D.capLift_collar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capLift_collar

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D.plane_cap_calderon_3D_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms plane_cap_calderon_3D_witness
