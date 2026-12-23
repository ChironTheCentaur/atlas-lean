/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND

/-!
# Tests for `MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND`

Axiom hygiene for every theorem of the spherical-mean thermoacoustic tomography module: each one
depends only on the standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.SphericalMeanThermoacousticTomographyND

open MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.sphereArea_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sphereArea_eq

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.sphereArea_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sphereArea_pos

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.sphericalMean_zero_radius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sphericalMean_zero_radius

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.sphericalMean_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sphericalMean_const

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.norm_sphericalMean_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sphericalMean_le

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.sphereChar_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sphereChar_zero

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.norm_sphereChar_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sphereChar_le

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.measurePreserving_shear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurePreserving_shear

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.integrable_shear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_shear

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.fourier_sphericalMean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_sphericalMean

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.integral_volumeIoiPow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_volumeIoiPow

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.integral_polar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_polar

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.measurePreserving_sliceEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurePreserving_sliceEquiv

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.sliceEquiv_fst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sliceEquiv_fst

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.norm_sq_eq_slice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sq_eq_slice

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.volume_real_ball_R2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_real_ball_R2

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.integral_R2_radial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_R2_radial

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.image_sqrt_Ioi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms image_sqrt_Ioi

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.integral_Ioi_sqrt_subst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_Ioi_sqrt_subst

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.integral_window_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_window_exp

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.integral_window_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_window_const

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.integral_radial_exp_axis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_radial_exp_axis

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.integral_radial_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_radial_exp

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.integral_sq_sinc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_sq_sinc

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.integral_ball_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_ball_exp

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.continuous_smul_sphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_smul_sphere

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.continuous_exp_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_exp_inner

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.continuous_sphereExp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_sphereExp

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.norm_exp_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_exp_inner

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.integral_ball_exp_polar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_ball_exp_polar

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.sphereExp_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sphereExp_eq

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.sphereExp_zero_vec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sphereExp_zero_vec

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.sphereArea_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sphereArea_three

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.sphereChar_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sphereChar_three

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.fourier_sphericalMean_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_sphericalMean_three

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.hasDerivAt_mul_sinc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_mul_sinc

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.hasDerivAt_kirchhoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_kirchhoff

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.pressureHat_wave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pressureHat_wave

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.integral_cos_sq_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_cos_sq_mul

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.neg_half_le_sinc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms neg_half_le_sinc

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.trDenom_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trDenom_ge

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.trDenom_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trDenom_pos

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.integral_cos_mul_cos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_cos_mul_cos

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.trRecon_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trRecon_exact

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.fourier_eq_trRecon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_eq_trRecon

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.thermoacoustic_inversion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms thermoacoustic_inversion

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.norm_trRecon_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_trRecon_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.integrable_gaussian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_gaussian

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.fourier_sphericalMean_gaussian_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_sphericalMean_gaussian_zero

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.sphericalMean_gaussian_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sphericalMean_gaussian_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.sq_integral_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_integral_norm_le

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.norm_sphericalMean_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sphericalMean_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND.integral_norm_sphericalMean_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_norm_sphericalMean_sq_le

end MathlibExtTest.Analysis.Scattering.SphericalMeanThermoacousticTomographyND
