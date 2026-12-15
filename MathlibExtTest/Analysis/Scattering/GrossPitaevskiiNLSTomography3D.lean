/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D

/-!
# Gross–Pitaevskii NLS Tomography in `ℝ³`: API Checks

Verifies the theorems of `MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D` and confirms
they depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.GrossPitaevskiiNLSTomography3D

open MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.gpNonlin_add_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gpNonlin_add_smul

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.gpNonlin_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gpNonlin_phase

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.bogLin_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bogLin_add

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.bogLin_real_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bogLin_real_smul

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.bogLin_I_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bogLin_I_sub

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.bogLin_I_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bogLin_I_ne

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.norm_bogLin_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_bogLin_le

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.norm_gpNonlin_add_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_gpNonlin_add_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.pw_eq_cgoPlaneWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pw_eq_cgoPlaneWave

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.norm_pw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_pw

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.pw_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pw_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.conj_pw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conj_pw

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.pw_mul_pw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pw_mul_pw

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.contDiff_pw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_pw

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.laplacian_pw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_pw

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.normSq_gpPlaneWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normSq_gpPlaneWave

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.laplacian_const_mul_pw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_const_mul_pw

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.gp_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gp_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.chemPot_ambiguous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chemPot_ambiguous

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.chemPot_ambiguous_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chemPot_ambiguous_ne

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.chemPot_recover_g' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chemPot_recover_g

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.chemPot_recover_V' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chemPot_recover_V

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.abs_g_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_g_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.laplacian_sideband' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_sideband

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.linGP_sideband' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linGP_sideband

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.pw_indep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pw_indep

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.linGP_sideband_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linGP_sideband_eq_zero_iff

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.exists_sideband_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_sideband_iff

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.detuning_transverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms detuning_transverse

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.exists_transverse_sideband_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_transverse_sideband_iff

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.no_transverse_sideband_of_repulsive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms no_transverse_sideband_of_repulsive

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.recover_g_of_sideband' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms recover_g_of_sideband

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.norm_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_phase

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.continuous_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_phase

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.integrableOn_phase_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrableOn_phase_mul

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.integral_phase_eq_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_phase_eq_fourier

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.born_integrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms born_integrand

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.gpBorn_eq_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gpBorn_eq_fourier

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.gpBorn_ambiguous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gpBorn_ambiguous

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.normData_gpBorn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normData_gpBorn

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.twoAmp_fourier_g' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twoAmp_fourier_g

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.twoAmp_fourier_V' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twoAmp_fourier_V

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.norm_twoAmpG_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_twoAmpG_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.norm_gpFar_sub_born_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_gpFar_sub_born_le

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.exists_transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_transfer

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.ae_eq_of_fourier_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_eq_of_fourier_eq

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.twoAmp_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twoAmp_unique

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.gpBorn_forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gpBorn_forward

/--
info: 'MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D.twoAmp_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twoAmp_witness

end MathlibExtTest.Analysis.Scattering.GrossPitaevskiiNLSTomography3D
