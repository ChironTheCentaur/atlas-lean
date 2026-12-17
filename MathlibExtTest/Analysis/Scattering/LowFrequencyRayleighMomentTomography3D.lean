/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D

/-!
# Low-frequency Rayleigh moment tomography in `ℝ³`: API checks

Verifies every theorem of `MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D`
depends only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D

open MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D.norm_born_phase_sub_taylor_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_born_phase_sub_taylor_le

/--
info: 'MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D.abs_inner_le_of_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_inner_le_of_mem

/--
info: 'MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D.integrableOn_mul_inner_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrableOn_mul_inner_pow

/--
info: 'MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D.integrableOn_born_integrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrableOn_born_integrand

/--
info: 'MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D.norm_bornAmp_sub_bornTaylor_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_bornAmp_sub_bornTaylor_le

/--
info: 'MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D.rayleigh_born' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rayleigh_born

/--
info: 'MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D.moment_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms moment_zero

/--
info: 'MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D.integrableOn_smul_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrableOn_smul_self

/--
info: 'MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D.moment_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms moment_one

/--
info: 'MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D.inner_eq_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_eq_sum

/--
info: 'MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D.integrableOn_mul_coord_mul_coord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrableOn_mul_coord_mul_coord

/--
info: 'MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D.moment_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms moment_two

/--
info: 'MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D.eventually_small_freq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eventually_small_freq

/--
info: 'MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D.tendsto_moment_of_bornAmp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_moment_of_bornAmp

/--
info: 'MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D.tendsto_bornAmp_monopole' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_bornAmp_monopole

/--
info: 'MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D.tendsto_bornAmp_dipole' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_bornAmp_dipole

/--
info: 'MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D.tendsto_bornAmp_quadrupole' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_bornAmp_quadrupole

/--
info: 'MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D.moment_eq_of_bornAmp_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms moment_eq_of_bornAmp_eq

/--
info: 'MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D.bornAmp_eq_of_moment_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornAmp_eq_of_moment_eq

/--
info: 'MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D.bornAmp_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornAmp_smul

/--
info: 'MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D.bornAmp_eq_of_lowFrequency_backscatter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornAmp_eq_of_lowFrequency_backscatter

/--
info: 'MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D.fourier_contrastExt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_contrastExt

/--
info: 'MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D.integrable_contrastExt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_contrastExt

/--
info: 'MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D.memLp_two_contrastExt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_two_contrastExt

/--
info: 'MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D.contrast_ae_eq_of_lowFrequency_backscatter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contrast_ae_eq_of_lowFrequency_backscatter

/--
info: 'MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D.measureReal_closedBall_R3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measureReal_closedBall_R3

/--
info: 'MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D.setIntegral_closedBall_translate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setIntegral_closedBall_translate

/--
info: 'MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D.setIntegral_closedBall_zero_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setIntegral_closedBall_zero_id

/--
info: 'MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D.setIntegral_closedBall_norm_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setIntegral_closedBall_norm_sq

/--
info: 'MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D.ball_monopole' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ball_monopole

/--
info: 'MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D.ball_dipole' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ball_dipole

/--
info: 'MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D.ball_trace_quadrupole' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ball_trace_quadrupole

/--
info: 'MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D.ball_parameters_recovered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ball_parameters_recovered

/--
info: 'MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D.ball_witness_hyps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ball_witness_hyps

/--
info: 'MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D.green_integrableOn_and_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms green_integrableOn_and_le

/--
info: 'MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D.volPot_integrable_and_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volPot_integrable_and_le

/--
info: 'MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D.norm_green_sub_green_zero_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_green_sub_green_zero_le

/--
info: 'MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D.norm_cexp_neg_I_sub_one_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cexp_neg_I_sub_one_le

/--
info: 'MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D.norm_planeWaveFun_sub_one_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_planeWaveFun_sub_one_le

/--
info: 'MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D.norm_nlAmp_sub_born_sub_selfEnergy_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_nlAmp_sub_born_sub_selfEnergy_le

/--
info: 'MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D.integrableOn_of_bdd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrableOn_of_bdd

/--
info: 'MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D.nlDefect_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nlDefect_le

/--
info: 'MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D.norm_nlAmp_sub_rayleigh_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_nlAmp_sub_rayleigh_le

/--
info: 'MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D.tendsto_coeffs_of_cubic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_coeffs_of_cubic

/--
info: 'MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D.nlAmp_lowFrequency_coefficients' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nlAmp_lowFrequency_coefficients

/--
info: 'MathlibExt.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D.lippmannSchwinger_zero_freq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lippmannSchwinger_zero_freq

end MathlibExtTest.Analysis.Scattering.LowFrequencyRayleighMomentTomography3D
