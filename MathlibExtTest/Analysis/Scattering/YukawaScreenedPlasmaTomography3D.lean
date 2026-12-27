/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.YukawaScreenedPlasmaTomography3D

/-!
# Yukawa Screened-Plasma Tomography in `ℝ³`: API & Axiom Checks

Confirms that every theorem of `MathlibExt.Analysis.Scattering.YukawaScreenedPlasmaTomography3D`
depends only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.YukawaScreenedPlasmaTomography3D

open MathlibExt.Analysis.Scattering.YukawaScreenedPlasmaTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.YukawaScreenedPlasmaTomography3D.yukawaGreen3D_eq_dampedGreen3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms yukawaGreen3D_eq_dampedGreen3D

/--
info: 'MathlibExt.Analysis.Scattering.YukawaScreenedPlasmaTomography3D.helmholtzGreen3D_eq_dampedGreen3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtzGreen3D_eq_dampedGreen3D

/--
info: 'MathlibExt.Analysis.Scattering.YukawaScreenedPlasmaTomography3D.yukawa_fundamental_solution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms yukawa_fundamental_solution

/--
info: 'MathlibExt.Analysis.Scattering.YukawaScreenedPlasmaTomography3D.yukawa_screenedPoisson_delta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms yukawa_screenedPoisson_delta

/--
info: 'MathlibExt.Analysis.Scattering.YukawaScreenedPlasmaTomography3D.integrable_yukawaGreen3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_yukawaGreen3D

/--
info: 'MathlibExt.Analysis.Scattering.YukawaScreenedPlasmaTomography3D.fourier_yukawa' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_yukawa

/--
info: 'MathlibExt.Analysis.Scattering.YukawaScreenedPlasmaTomography3D.integral_yukawaGreen3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_yukawaGreen3D

/--
info: 'MathlibExt.Analysis.Scattering.YukawaScreenedPlasmaTomography3D.yukawaGreen3D_re' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms yukawaGreen3D_re

/--
info: 'MathlibExt.Analysis.Scattering.YukawaScreenedPlasmaTomography3D.yukawaGreen3D_im' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms yukawaGreen3D_im

/--
info: 'MathlibExt.Analysis.Scattering.YukawaScreenedPlasmaTomography3D.norm_yukawaGreen3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_yukawaGreen3D

/--
info: 'MathlibExt.Analysis.Scattering.YukawaScreenedPlasmaTomography3D.yukawaGreen3D_re_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms yukawaGreen3D_re_pos

/--
info: 'MathlibExt.Analysis.Scattering.YukawaScreenedPlasmaTomography3D.yukawaGreen3D_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms yukawaGreen3D_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.YukawaScreenedPlasmaTomography3D.tendsto_mul_norm_yukawaGreen3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_mul_norm_yukawaGreen3D

/--
info: 'MathlibExt.Analysis.Scattering.YukawaScreenedPlasmaTomography3D.mul_norm_helmholtzGreen3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mul_norm_helmholtzGreen3D

/--
info: 'MathlibExt.Analysis.Scattering.YukawaScreenedPlasmaTomography3D.kleinGordonGreen3D_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kleinGordonGreen3D_of_le

/--
info: 'MathlibExt.Analysis.Scattering.YukawaScreenedPlasmaTomography3D.kleinGordonGreen3D_of_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kleinGordonGreen3D_of_lt

/--
info: 'MathlibExt.Analysis.Scattering.YukawaScreenedPlasmaTomography3D.kleinGordonGreen3D_threshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kleinGordonGreen3D_threshold

/--
info: 'MathlibExt.Analysis.Scattering.YukawaScreenedPlasmaTomography3D.kleinGordon_fundamental_solution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kleinGordon_fundamental_solution

/--
info: 'MathlibExt.Analysis.Scattering.YukawaScreenedPlasmaTomography3D.kleinGordon_planeWave_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kleinGordon_planeWave_iff

/--
info: 'MathlibExt.Analysis.Scattering.YukawaScreenedPlasmaTomography3D.kleinGordon_no_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kleinGordon_no_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.YukawaScreenedPlasmaTomography3D.debyeLength_eq_sqrt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms debyeLength_eq_sqrt

/--
info: 'MathlibExt.Analysis.Scattering.YukawaScreenedPlasmaTomography3D.debyeHuckelSq_contrast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms debyeHuckelSq_contrast

/--
info: 'MathlibExt.Analysis.Scattering.YukawaScreenedPlasmaTomography3D.density_eq_of_debye' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms density_eq_of_debye

/--
info: 'MathlibExt.Analysis.Scattering.YukawaScreenedPlasmaTomography3D.mu_eq_sqrt_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mu_eq_sqrt_fourier

/--
info: 'MathlibExt.Analysis.Scattering.YukawaScreenedPlasmaTomography3D.mu_eq_of_fourier_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mu_eq_of_fourier_eq

/--
info: 'MathlibExt.Analysis.Scattering.YukawaScreenedPlasmaTomography3D.mu_eq_neg_log_sample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mu_eq_neg_log_sample

/--
info: 'MathlibExt.Analysis.Scattering.YukawaScreenedPlasmaTomography3D.abs_inv_re_sub_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_inv_re_sub_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.YukawaScreenedPlasmaTomography3D.density_noisy_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms density_noisy_bound

/--
info: 'MathlibExt.Analysis.Scattering.YukawaScreenedPlasmaTomography3D.translateSchwartz_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms translateSchwartz_apply

/--
info: 'MathlibExt.Analysis.Scattering.YukawaScreenedPlasmaTomography3D.translateSchwartz_laplacian_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms translateSchwartz_laplacian_apply

/--
info: 'MathlibExt.Analysis.Scattering.YukawaScreenedPlasmaTomography3D.yukawa_shifted_delta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms yukawa_shifted_delta

/--
info: 'MathlibExt.Analysis.Scattering.YukawaScreenedPlasmaTomography3D.integrable_screened_kernel_prod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_screened_kernel_prod

/--
info: 'MathlibExt.Analysis.Scattering.YukawaScreenedPlasmaTomography3D.screenedPotential_distributional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms screenedPotential_distributional

/--
info: 'MathlibExt.Analysis.Scattering.YukawaScreenedPlasmaTomography3D.backgroundField_distributional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms backgroundField_distributional

/--
info: 'MathlibExt.Analysis.Scattering.YukawaScreenedPlasmaTomography3D.bornScreenedField_distributional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornScreenedField_distributional

/--
info: 'MathlibExt.Analysis.Scattering.YukawaScreenedPlasmaTomography3D.integrable_contrast_mul_background' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_contrast_mul_background

/--
info: 'MathlibExt.Analysis.Scattering.YukawaScreenedPlasmaTomography3D.ae_eq_zero_of_integral_schwartz_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_eq_zero_of_integral_schwartz_mul

/--
info: 'MathlibExt.Analysis.Scattering.YukawaScreenedPlasmaTomography3D.born_contrast_ae_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms born_contrast_ae_eq

/--
info: 'MathlibExt.Analysis.Scattering.YukawaScreenedPlasmaTomography3D.yukawa_screened_plasma_tomography_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms yukawa_screened_plasma_tomography_capstone

end MathlibExtTest.Analysis.Scattering.YukawaScreenedPlasmaTomography3D
