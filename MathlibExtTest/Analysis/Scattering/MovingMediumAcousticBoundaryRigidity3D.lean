/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.MovingMediumAcousticBoundaryRigidity3D

open MathlibExt.Analysis.Scattering.MovingMediumAcousticBoundaryRigidity3D

/--
info: 'MathlibExt.Analysis.Scattering.MovingMediumAcousticBoundaryRigidity3D.ibp_single_dR3_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ibp_single_dR3_3D

/--
info: 'MathlibExt.Analysis.Scattering.MovingMediumAcousticBoundaryRigidity3D.ibp_mixed_partial_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ibp_mixed_partial_3D

/--
info: 'MathlibExt.Analysis.Scattering.MovingMediumAcousticBoundaryRigidity3D.curl3D_L2_eq_two_grad_L2_sub_two_divVec3D_L2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curl3D_L2_eq_two_grad_L2_sub_two_divVec3D_L2

/--
info: 'MathlibExt.Analysis.Scattering.MovingMediumAcousticBoundaryRigidity3D.solenoidal_vec_L2_and_H1_le_curl3D_L2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms solenoidal_vec_L2_and_H1_le_curl3D_L2

/--
info: 'MathlibExt.Analysis.Scattering.MovingMediumAcousticBoundaryRigidity3D.moving_medium_disjoint_patch_simultaneous_log_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms moving_medium_disjoint_patch_simultaneous_log_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.MovingMediumAcousticBoundaryRigidity3D.moving_medium_disjoint_patch_exact_uniqueness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms moving_medium_disjoint_patch_exact_uniqueness_3D

/--
info: 'MathlibExt.Analysis.Scattering.MovingMediumAcousticBoundaryRigidity3D.divVec3D_solenoidalVortexRaw3D_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms divVec3D_solenoidalVortexRaw3D_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.MovingMediumAcousticBoundaryRigidity3D.concrete_moving_medium_vortex_witness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms concrete_moving_medium_vortex_witness_3D
