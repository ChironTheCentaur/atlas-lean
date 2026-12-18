/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D`

Axiom hygiene checks: every theorem of the module depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.SpatialL2ContrastInversion3D

/--
info: 'MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D.measurable_cubeCell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D.measurable_cubeCell

/--
info: 'MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D.dist_cubePt_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D.dist_cubePt_le

/--
info: 'MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D.measurable_freqApprox' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D.measurable_freqApprox

/--
info: 'MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D.norm_freqApprox_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D.norm_freqApprox_le

/--
info: 'MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D.memLp_freqApprox' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D.memLp_freqApprox

/--
info: 'MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D.fourierLip_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D.fourierLip_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D.contrastExt_eq_zero_of_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D.contrastExt_eq_zero_of_lt

/--
info: 'MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D.norm_fourier_contrastExt_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D.norm_fourier_contrastExt_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D.integral_norm_contrastExt_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D.integral_norm_contrastExt_le

/--
info: 'MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D.fourierLip_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D.fourierLip_le

/--
info: 'MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D.norm_freqRecon_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D.norm_freqRecon_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D.integral_norm_sub_sq_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D.integral_norm_sub_sq_eq

/--
info: 'MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D.eLpNorm_sub_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D.eLpNorm_sub_eq

/--
info: 'MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D.inv_smul_two_pi_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D.inv_smul_two_pi_smul

/--
info: 'MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D.exists_norm_spatialReconChoiceFree_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D.exists_norm_spatialReconChoiceFree_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D.eventually_norm_spatialReconChoiceFree_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D.eventually_norm_spatialReconChoiceFree_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D.cutF_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D.cutF_pos

/--
info: 'MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D.le_cutF_rpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D.le_cutF_rpow

/--
info: 'MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D.mesh_cutM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D.mesh_cutM

/--
info: 'MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D.tendsto_spatialReconChoiceFree_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D.tendsto_spatialReconChoiceFree_sub

/--
info: 'MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D.tendsto_eLpNorm_spatialReconChoiceFree_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D.tendsto_eLpNorm_spatialReconChoiceFree_sub

end MathlibExtTest.Analysis.Scattering.SpatialL2ContrastInversion3D
