/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D

/-!
# MHD Alfvén-wave scattering tomography in `ℝ³`: API checks

Confirms that every theorem of
`MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D` depends only on
the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D

open MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.magnetic_symbol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms magnetic_symbol

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.dot_waveOp_k' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dot_waveOp_k

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.dot_waveOp_v' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dot_waveOp_v

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.exists_perp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_perp

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.eigen_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eigen_iff

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.dot_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dot_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.dot_self_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dot_self_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.disc_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms disc_eq

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.disc_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms disc_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.msPoly_eq_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms msPoly_eq_mul

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.msPoly_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms msPoly_eq_zero_iff

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.zSlow_le_zFast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zSlow_le_zFast

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.zFast_add_zSlow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zFast_add_zSlow

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.zFast_mul_zSlow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zFast_mul_zSlow

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.mem_Icc_of_msPoly_nonpos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_Icc_of_msPoly_nonpos

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.msPoly_alfven' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms msPoly_alfven

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.zSlow_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zSlow_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.zSlow_le_alfven_le_zFast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zSlow_le_alfven_le_zFast

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.sound_mem_Icc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sound_mem_Icc

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.alfvenIso_mem_Icc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms alfvenIso_mem_Icc

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.zFast_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zFast_le

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.perpendicular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms perpendicular

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.parallel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms parallel

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.waveOp_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms waveOp_neg

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.sq_dot_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_dot_eq_iff

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.MHDMedium.cs2_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MHDMedium.cs2_pos

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.MHDMedium.vA_dot_vA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MHDMedium.vA_dot_vA

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.MHDMedium.alfvenSq_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MHDMedium.alfvenSq_eq

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.disc_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms disc_smul

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.zFast_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zFast_smul

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.zSlow_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zSlow_smul

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.zFast_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zFast_neg

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.zSlow_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zSlow_neg

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.MHDMedium.data_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MHDMedium.data_eq_iff

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.MHDMedium.scale_isPhysical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MHDMedium.scale_isPhysical

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.MHDMedium.data_scale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MHDMedium.data_scale

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.MHDMedium.rho_not_identifiable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MHDMedium.rho_not_identifiable

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.MHDMedium.cs2_withRho' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MHDMedium.cs2_withRho

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.MHDMedium.vA_withRho' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MHDMedium.vA_withRho

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.MHDMedium.data_withRho' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MHDMedium.data_withRho

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.MHDMedium.density_contrast_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MHDMedium.density_contrast_eq

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.MHDMedium.field_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MHDMedium.field_recovery

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.MHDMedium.density_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MHDMedium.density_recovery

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.MHDMedium.pressure_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MHDMedium.pressure_recovery

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.waveOp_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms waveOp_smul

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.pd_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_exp

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.planeWave_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeWave_apply

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.pd_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.curl_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curl_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.div_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms div_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.grad_div_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms grad_div_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.cross_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cross_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.force_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms force_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.ofR_dot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ofR_dot

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.msPoly_ofR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms msPoly_ofR

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.rho_smul_waveOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rho_smul_waveOp

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.planeWave_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeWave_zero

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.solves_planeWave_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms solves_planeWave_iff

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.mhd_dispersion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mhd_dispersion

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.alfven_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms alfven_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.deriv_deriv_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms deriv_deriv_exp

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.force_smul_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms force_smul_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.timeHarmonic_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms timeHarmonic_iff

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.MHDMedium.vA_eq_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MHDMedium.vA_eq_smul

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.MHDMedium.slowSq_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MHDMedium.slowSq_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.MHDMedium.slowSq_le_alfvenSq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MHDMedium.slowSq_le_alfvenSq

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.MHDMedium.alfvenSq_le_fastSq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MHDMedium.alfvenSq_le_fastSq

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.MHDMedium.perpendicular_modes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MHDMedium.perpendicular_modes

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.MHDMedium.alfvenSq_withB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MHDMedium.alfvenSq_withB

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.MHDMedium.field_contrast_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MHDMedium.field_contrast_eq

/--
info: 'MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D.mhd_alfven_wave_tomography' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mhd_alfven_wave_tomography

end MathlibExtTest.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D
