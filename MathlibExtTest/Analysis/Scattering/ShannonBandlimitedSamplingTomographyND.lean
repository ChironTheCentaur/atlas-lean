/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ShannonBandlimitedSamplingTomographyND

/-!
# Axiom-Hygiene Tests for `ShannonBandlimitedSamplingTomographyND`

Verifies that every theorem of Track V rung V4 (`d`-dimensional Shannon cardinal sinc series,
Nyquist Parseval and uniqueness, kernel energy, `ℓ²` noise stability, shifted lattices, oversampled
tight frames and noise averaging, Nyquist sharpness, and the Fourier-data tomography capstone)
depends solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.ShannonBandlimitedSamplingTomographyND

open MathlibExt.Analysis.Scattering.ShannonBandlimitedSamplingTomographyND

/--
info: 'MathlibExt.Analysis.Scattering.ShannonBandlimitedSamplingTomographyND.integral_exp_eq_sinc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_exp_eq_sinc

/--
info: 'MathlibExt.Analysis.Scattering.ShannonBandlimitedSamplingTomographyND.sinc_int_mul_pi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sinc_int_mul_pi

/--
info: 'MathlibExt.Analysis.Scattering.ShannonBandlimitedSamplingTomographyND.measurable_planeWaveTorus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_planeWaveTorus

/--
info: 'MathlibExt.Analysis.Scattering.ShannonBandlimitedSamplingTomographyND.norm_planeWaveTorus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_planeWaveTorus

/--
info: 'MathlibExt.Analysis.Scattering.ShannonBandlimitedSamplingTomographyND.planeWaveTorus_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeWaveTorus_add

/--
info: 'MathlibExt.Analysis.Scattering.ShannonBandlimitedSamplingTomographyND.planeWaveTorus_latticeFreqND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeWaveTorus_latticeFreqND

/--
info: 'MathlibExt.Analysis.Scattering.ShannonBandlimitedSamplingTomographyND.memLp_planeWaveTorus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_planeWaveTorus

/--
info: 'MathlibExt.Analysis.Scattering.ShannonBandlimitedSamplingTomographyND.coeFn_planeWaveLp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coeFn_planeWaveLp

/--
info: 'MathlibExt.Analysis.Scattering.ShannonBandlimitedSamplingTomographyND.norm_planeWaveLp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_planeWaveLp

/--
info: 'MathlibExt.Analysis.Scattering.ShannonBandlimitedSamplingTomographyND.planeWaveLp_latticeFreqND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeWaveLp_latticeFreqND

/--
info: 'MathlibExt.Analysis.Scattering.ShannonBandlimitedSamplingTomographyND.pwFun_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pwFun_add

/--
info: 'MathlibExt.Analysis.Scattering.ShannonBandlimitedSamplingTomographyND.norm_pwFun_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_pwFun_le

/--
info: 'MathlibExt.Analysis.Scattering.ShannonBandlimitedSamplingTomographyND.pwFun_latticeFreqND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pwFun_latticeFreqND

/--
info: 'MathlibExt.Analysis.Scattering.ShannonBandlimitedSamplingTomographyND.hasSum_normSq_pwFun_latticeFreqND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasSum_normSq_pwFun_latticeFreqND

/--
info: 'MathlibExt.Analysis.Scattering.ShannonBandlimitedSamplingTomographyND.eq_of_pwFun_latticeFreqND_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_pwFun_latticeFreqND_eq

/--
info: 'MathlibExt.Analysis.Scattering.ShannonBandlimitedSamplingTomographyND.pwFun_eq_of_samples_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pwFun_eq_of_samples_eq

/--
info: 'MathlibExt.Analysis.Scattering.ShannonBandlimitedSamplingTomographyND.conj_sincKernelND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conj_sincKernelND

/--
info: 'MathlibExt.Analysis.Scattering.ShannonBandlimitedSamplingTomographyND.torusToBoxND_coe_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms torusToBoxND_coe_apply

/--
info: 'MathlibExt.Analysis.Scattering.ShannonBandlimitedSamplingTomographyND.inner_mFourierLp_planeWaveLp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_mFourierLp_planeWaveLp

/--
info: 'MathlibExt.Analysis.Scattering.ShannonBandlimitedSamplingTomographyND.inner_planeWaveLp_mFourierLp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_planeWaveLp_mFourierLp

/--
info: 'MathlibExt.Analysis.Scattering.ShannonBandlimitedSamplingTomographyND.hasSum_normSq_sincKernelND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasSum_normSq_sincKernelND

/--
info: 'MathlibExt.Analysis.Scattering.ShannonBandlimitedSamplingTomographyND.hasSum_pwFun_mul_sincKernelND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasSum_pwFun_mul_sincKernelND

/--
info: 'MathlibExt.Analysis.Scattering.ShannonBandlimitedSamplingTomographyND.pwFun_noisy_reconstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pwFun_noisy_reconstruction

/--
info: 'MathlibExt.Analysis.Scattering.ShannonBandlimitedSamplingTomographyND.memLp_modulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_modulate

/--
info: 'MathlibExt.Analysis.Scattering.ShannonBandlimitedSamplingTomographyND.norm_modulateLp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_modulateLp

/--
info: 'MathlibExt.Analysis.Scattering.ShannonBandlimitedSamplingTomographyND.pwFun_modulateLp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pwFun_modulateLp

/--
info: 'MathlibExt.Analysis.Scattering.ShannonBandlimitedSamplingTomographyND.hasSum_pwFun_shift_mul_sincKernelND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasSum_pwFun_shift_mul_sincKernelND

/--
info: 'MathlibExt.Analysis.Scattering.ShannonBandlimitedSamplingTomographyND.hasSum_normSq_pwFun_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasSum_normSq_pwFun_shift

/--
info: 'MathlibExt.Analysis.Scattering.ShannonBandlimitedSamplingTomographyND.hasSum_prod_of_fintype' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasSum_prod_of_fintype

/--
info: 'MathlibExt.Analysis.Scattering.ShannonBandlimitedSamplingTomographyND.overNode_eq_latticeFreqND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms overNode_eq_latticeFreqND

/--
info: 'MathlibExt.Analysis.Scattering.ShannonBandlimitedSamplingTomographyND.overNode_index_bijective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms overNode_index_bijective

/--
info: 'MathlibExt.Analysis.Scattering.ShannonBandlimitedSamplingTomographyND.hasSum_normSq_pwFun_overNode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasSum_normSq_pwFun_overNode

/--
info: 'MathlibExt.Analysis.Scattering.ShannonBandlimitedSamplingTomographyND.oversampled_average_noise_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms oversampled_average_noise_le

/--
info: 'MathlibExt.Analysis.Scattering.ShannonBandlimitedSamplingTomographyND.sincKernelND_latticeFreqND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sincKernelND_latticeFreqND

/--
info: 'MathlibExt.Analysis.Scattering.ShannonBandlimitedSamplingTomographyND.exists_pwFun_coarse_samples_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_pwFun_coarse_samples_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.ShannonBandlimitedSamplingTomographyND.pwFun_objectSpectrum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pwFun_objectSpectrum

/--
info: 'MathlibExt.Analysis.Scattering.ShannonBandlimitedSamplingTomographyND.shannon_bandlimited_sampling_tomography_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shannon_bandlimited_sampling_tomography_ND

end MathlibExtTest.Analysis.Scattering.ShannonBandlimitedSamplingTomographyND
