/-
Copyright (c) 2026 Skyler Niedzielski (GitHub: ChironTheCentaur). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skyler Niedzielski
-/
module

import MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D`

Axiom hygiene checks: every public theorem depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D

open MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.rigidImage_eq_preimage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rigidImage_eq_preimage

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.measurableSet_rigidImage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurableSet_rigidImage

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.rigidImage_subset_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rigidImage_subset_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.measurableSet_boundaryLayer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurableSet_boundaryLayer

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.norm_rigid_displacement_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_rigid_displacement_le

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.symmDiff_rigidImage_subset_boundaryLayer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms symmDiff_rigidImage_subset_boundaryLayer

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.volume_symmDiff_rigidImage_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_symmDiff_rigidImage_le

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.toReal_volume_symmDiff_rigidImage_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms toReal_volume_symmDiff_rigidImage_le

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.boundaryLayer_closedBall_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boundaryLayer_closedBall_subset

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.hasBoundaryLayerBound_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasBoundaryLayerBound_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.se3_term_le_of_tolerances' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms se3_term_le_of_tolerances

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.ball_se3_term_le_fraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ball_se3_term_le_fraction

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.misaligned_helmholtz_log_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms misaligned_helmholtz_log_stability

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.misaligned_helmholtz_increasing_stability_KU' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms misaligned_helmholtz_increasing_stability_KU

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.fiber_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fiber_subset

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.volume_fiber_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_fiber_le

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.volume_disk_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_disk_le

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.volume_coord_shell_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_coord_shell_le

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.volume_closedBall_diff_single_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_closedBall_diff_single_le

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.volume_closedBall_diff_closedBall_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_closedBall_diff_closedBall_le

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.volume_symmDiff_closedBall_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_symmDiff_closedBall_le

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.rigidImage_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rigidImage_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.toReal_volume_symmDiff_rigidImage_closedBall_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms toReal_volume_symmDiff_rigidImage_closedBall_le

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.norm_map_center_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_map_center_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.ball_sharp_term_le_fraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ball_sharp_term_le_fraction

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.misaligned_ball_helmholtz_log_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms misaligned_ball_helmholtz_log_stability

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.misaligned_ball_helmholtz_increasing_stability_KU' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms misaligned_ball_helmholtz_increasing_stability_KU

/--
info: 'MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D.misalignment_hyps_consistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms misalignment_hyps_consistent

end MathlibExtTest.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D
