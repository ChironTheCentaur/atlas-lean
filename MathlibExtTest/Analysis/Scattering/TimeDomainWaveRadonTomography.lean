/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography

/-!
# Time-Domain Pulse Wave Tomography: API and soundness checks

Verifies every theorem of `MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography` and confirms each depends only on the standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.TimeDomainWaveRadonTomography

open MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.pulseSynth_eq_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pulseSynth_eq_fourier

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.tendsto_gaussReg_fourierInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_gaussReg_fourierInv

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.continuous_fourier_of_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_fourier_of_integrable

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.gaussRecover_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gaussRecover_fourier

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.tendsto_gaussRecover_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_gaussRecover_fourier

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.norm_cexp_gauss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cexp_gauss

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.integrable_gauss_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_gauss_smul

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.norm_gaussRecover_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_gaussRecover_le

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.gaussRecover_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gaussRecover_sub

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.norm_pulseSynth_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_pulseSynth_le

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.continuous_pulseSynth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_pulseSynth

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.pulse_noise_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pulse_noise_stability

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.tendsto_gaussRecover_noisy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_gaussRecover_noisy

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.weightedSchwartz_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weightedSchwartz_apply

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.pulseInvert_pulseSynth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pulseInvert_pulseSynth

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.pulseSynth_energy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pulseSynth_energy

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.pulseSynth_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pulseSynth_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.integrable_contrastFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_contrastFun

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.integrable_moment_contrastFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_moment_contrastFun

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.bornEcho_eq_slice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornEcho_eq_slice

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.contDiff_bornEcho' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_bornEcho

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.pulseSynth_bornEcho_eq_ridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pulseSynth_bornEcho_eq_ridge

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.bornPulse_energy_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornPulse_energy_identity

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.pulseInvert_bornEcho' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pulseInvert_bornEcho

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.bornPulse_slice_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornPulse_slice_recovery

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.pulseSynthesized_nonlinear_inversion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pulseSynthesized_nonlinear_inversion

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.norm_cexp_I_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cexp_I_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.norm_planeWaveFun_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_planeWaveFun_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.norm_LInf_le_of_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_LInf_le_of_ae

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.ae_norm_le_norm_LInf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_norm_le_norm_LInf

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.mem_closedBall_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_closedBall_norm_le

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.norm_incidentPlaneWave_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_incidentPlaneWave_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.norm_scatteredSourceOp_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_scatteredSourceOp_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.norm_helmholtzMaskedMeasBilin_sub_apply_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_helmholtzMaskedMeasBilin_sub_apply_le

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.norm_helmholtzMaskedMeasBilin_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_helmholtzMaskedMeasBilin_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.norm_helmholtzGreen3D_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_helmholtzGreen3D_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.lintegral_green_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_green_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.norm_helmholtzVolumeRaw_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_helmholtzVolumeRaw_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.norm_helmholtzVolumeBilin_sub_apply_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_helmholtzVolumeBilin_sub_apply_le

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.norm_helmholtzVolumeBilin_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_helmholtzVolumeBilin_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.helmholtz3DSystem_G' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz3DSystem_G

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.helmholtz3DSystem_M' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz3DSystem_M

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.continuousAt_of_norm_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuousAt_of_norm_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.continuous_incidentPlaneWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_incidentPlaneWave

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.continuous_helmholtzVolumeBilin_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_helmholtzVolumeBilin_apply

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.continuousAt_totalField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuousAt_totalField

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.continuousAt_helmholtzMaskedMeasBilin_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuousAt_helmholtzMaskedMeasBilin_apply

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.continuousAt_nonlinearData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuousAt_nonlinearData

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.continuous_pulse_nonlinearData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_pulse_nonlinearData

/--
info: 'MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography.timeDomain_nonlinear_pulse_inversion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms timeDomain_nonlinear_pulse_inversion

end MathlibExtTest.Analysis.Scattering.TimeDomainWaveRadonTomography
