/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D

/-!
# Speckle Intensity-Correlation Tomography in 3D: API & Axiom Checks

Verifies every theorem of
`MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D`
and confirms each depends only on the standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D

open MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.integral_fourier_haar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_fourier_haar

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.integral_prod_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_prod_fourier

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.prod_fourier_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prod_fourier_add

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.prod_fourier_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prod_fourier_neg

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.prod_fourier_single' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prod_fourier_single

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.prod_fourier_charVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prod_fourier_charVec

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.charVec_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms charVec_eq_zero_iff

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.integral_four_phasor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_four_phasor

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.integral_two_phasor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_two_phasor

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.continuous_phasor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_phasor

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.integrable_of_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_of_continuous

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.continuous_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_field

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.field_mul_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms field_mul_conj

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.intensity_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms intensity_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.integral_intensity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_intensity

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.intensity_mul_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms intensity_mul_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.integral_intensity_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_intensity_mul

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.normSq_speckleAmp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normSq_speckleAmp

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.fourierChar_mul_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourierChar_mul_conj

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.sum_speckleAmp_mul_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_speckleAmp_mul_conj

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.integral_speckleIntensity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_speckleIntensity

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.hbt_correlation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hbt_correlation

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.hbt_correlation_stationary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hbt_correlation_stationary

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.normSq_objectFT_eq_of_intensity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normSq_objectFT_eq_of_intensity

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.abs_hbt_sub_gaussian_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_hbt_sub_gaussian_le

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.normSq_objectFT_eq_pair_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normSq_objectFT_eq_pair_sum

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.autocorr_eq_convolution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms autocorr_eq_convolution

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.integrable_reflConj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_reflConj

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.fourier_reflConj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_reflConj

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.fourier_autocorr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_autocorr

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.integrable_autocorr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_autocorr

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.autocorr_eq_fourierInv_normSq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms autocorr_eq_fourierInv_normSq

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.fourierChar_mul_conj_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourierChar_mul_conj_self

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.bispec_translateFT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bispec_translateFT

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.objectFT_translate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms objectFT_translate

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.bispec_objectFT_translate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bispec_objectFT_translate

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.bispecRecon_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bispecRecon_eq

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.bispecRecon_gauge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bispecRecon_gauge

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.bispec_eq_imp_character' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bispec_eq_imp_character

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.char_zero_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms char_zero_eq_one

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.character_eq_linearPhase_on_lattice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms character_eq_linearPhase_on_lattice

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.objectFT_reflect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms objectFT_reflect

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.hbt_correlation_reflect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hbt_correlation_reflect

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.bispec_objectFT_reflect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bispec_objectFT_reflect

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.fourierChar_neg_quarter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourierChar_neg_quarter

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.fourierChar_neg_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourierChar_neg_half

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.fourierChar_neg_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourierChar_neg_one

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.twin_objectFT_freq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twin_objectFT_freq

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.twin_objectFT_double' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twin_objectFT_double

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.twin_bispec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twin_bispec

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.twin_image_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twin_image_witness

/--
info: 'MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D.speckle_tomography_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms speckle_tomography_capstone

end MathlibExtTest.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D
