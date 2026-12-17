/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.EwaldFarFieldStability

/-!
# Born-branch stability from real far-field data on `S² × S²`: API Checks

Verifies that every theorem of
`MathlibExt.Analysis.Scattering.EwaldFarFieldStability` depends only on the standard
Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.EwaldFarFieldStability

open MathlibExt.Analysis.Scattering.EwaldFarFieldStability

/--
info: 'MathlibExt.Analysis.Scattering.EwaldFarFieldStability.integrable_of_mem_supportedL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_of_mem_supportedL2

/--
info: 'MathlibExt.Analysis.Scattering.EwaldFarFieldStability.fourier_congr_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_congr_ae

/--
info: 'MathlibExt.Analysis.Scattering.EwaldFarFieldStability.spectralProj_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spectralProj_congr

/--
info: 'MathlibExt.Analysis.Scattering.EwaldFarFieldStability.norm_spectralProj_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_spectralProj_mono

/--
info: 'MathlibExt.Analysis.Scattering.EwaldFarFieldStability.norm_spectralProj_le_of_fourier_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_spectralProj_le_of_fourier_le

/--
info: 'MathlibExt.Analysis.Scattering.EwaldFarFieldStability.measurableSet_ewaldBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurableSet_ewaldBall

/--
info: 'MathlibExt.Analysis.Scattering.EwaldFarFieldStability.volume_ewaldBall_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_ewaldBall_ne_top

/--
info: 'MathlibExt.Analysis.Scattering.EwaldFarFieldStability.ewaldConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ewaldConst_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.EwaldFarFieldStability.scatteredSourceFun_incidentPlaneWave_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scatteredSourceFun_incidentPlaneWave_ae

/--
info: 'MathlibExt.Analysis.Scattering.EwaldFarFieldStability.bornFarField_eq_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornFarField_eq_fourier

/--
info: 'MathlibExt.Analysis.Scattering.EwaldFarFieldStability.exists_unit_dirs_of_mem_ewaldBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_unit_dirs_of_mem_ewaldBall

/--
info: 'MathlibExt.Analysis.Scattering.EwaldFarFieldStability.norm_fourier_le_of_bornFarField_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fourier_le_of_bornFarField_le

/--
info: 'MathlibExt.Analysis.Scattering.EwaldFarFieldStability.norm_spectralProj_ewaldBall_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_spectralProj_ewaldBall_le

/--
info: 'MathlibExt.Analysis.Scattering.EwaldFarFieldStability.norm_farFieldKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_farFieldKernel

/--
info: 'MathlibExt.Analysis.Scattering.EwaldFarFieldStability.continuous_farFieldKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_farFieldKernel

/--
info: 'MathlibExt.Analysis.Scattering.EwaldFarFieldStability.farFieldAmplitude3D_eq_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldAmplitude3D_eq_kernel

/--
info: 'MathlibExt.Analysis.Scattering.EwaldFarFieldStability.integrable_farFieldKernel_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_farFieldKernel_mul

/--
info: 'MathlibExt.Analysis.Scattering.EwaldFarFieldStability.norm_farFieldAmplitude3D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_farFieldAmplitude3D_le

/--
info: 'MathlibExt.Analysis.Scattering.EwaldFarFieldStability.farFieldBilin_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldBilin_apply

/--
info: 'MathlibExt.Analysis.Scattering.EwaldFarFieldStability.norm_farFieldBilin_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_farFieldBilin_le

/--
info: 'MathlibExt.Analysis.Scattering.EwaldFarFieldStability.bornFarField_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornFarField_sub

/--
info: 'MathlibExt.Analysis.Scattering.EwaldFarFieldStability.farFieldSystem_totalField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldSystem_totalField

/--
info: 'MathlibExt.Analysis.Scattering.EwaldFarFieldStability.farField_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farField_eq

/--
info: 'MathlibExt.Analysis.Scattering.EwaldFarFieldStability.farFieldSystem_firstBorn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldSystem_firstBorn

/--
info: 'MathlibExt.Analysis.Scattering.EwaldFarFieldStability.greenBound_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms greenBound_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.EwaldFarFieldStability.measBound_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measBound_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.EwaldFarFieldStability.lipFactor_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lipFactor_le

/--
info: 'MathlibExt.Analysis.Scattering.EwaldFarFieldStability.norm_farField_sub_born_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_farField_sub_born_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.EwaldFarFieldStability.norm_sub_le_of_bornFarField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_le_of_bornFarField

/--
info: 'MathlibExt.Analysis.Scattering.EwaldFarFieldStability.eq_of_bornFarField_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_bornFarField_eq

/--
info: 'MathlibExt.Analysis.Scattering.EwaldFarFieldStability.norm_sub_le_of_farField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_le_of_farField

/--
info: 'MathlibExt.Analysis.Scattering.EwaldFarFieldStability.eq_of_farField_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_farField_eq

/--
info: 'MathlibExt.Analysis.Scattering.EwaldFarFieldStability.exists_small_radius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_small_radius

/--
info: 'MathlibExt.Analysis.Scattering.EwaldFarFieldStability.jointMask_ewald_compl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jointMask_ewald_compl

/--
info: 'MathlibExt.Analysis.Scattering.EwaldFarFieldStability.visible_ewald_of_visibleOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms visible_ewald_of_visibleOn

/--
info: 'MathlibExt.Analysis.Scattering.EwaldFarFieldStability.ewald_compl_compl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ewald_compl_compl

/--
info: 'MathlibExt.Analysis.Scattering.EwaldFarFieldStability.voxel_visible_ewald' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms voxel_visible_ewald

/--
info: 'MathlibExt.Analysis.Scattering.EwaldFarFieldStability.hat_visible_ewald' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hat_visible_ewald

/--
info: 'MathlibExt.Analysis.Scattering.EwaldFarFieldStability.coe_sub_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coe_sub_mem

/--
info: 'MathlibExt.Analysis.Scattering.EwaldFarFieldStability.voxel_norm_sub_le_of_bornFarField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms voxel_norm_sub_le_of_bornFarField

/--
info: 'MathlibExt.Analysis.Scattering.EwaldFarFieldStability.voxel_norm_sub_le_of_farField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms voxel_norm_sub_le_of_farField

/--
info: 'MathlibExt.Analysis.Scattering.EwaldFarFieldStability.voxel_eq_of_farField_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms voxel_eq_of_farField_eq

/--
info: 'MathlibExt.Analysis.Scattering.EwaldFarFieldStability.hat_norm_sub_le_of_farField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hat_norm_sub_le_of_farField

/--
info: 'MathlibExt.Analysis.Scattering.EwaldFarFieldStability.voxel_exists_stability_radius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms voxel_exists_stability_radius

/--
info: 'MathlibExt.Analysis.Scattering.EwaldFarFieldStability.hat_exists_stability_radius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hat_exists_stability_radius

end MathlibExtTest.Analysis.Scattering.EwaldFarFieldStability
