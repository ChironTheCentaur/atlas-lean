/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

public import MathlibExt.Analysis.Scattering.DampedGreen2D

/-!
# The damped 2D Green's function: API checks

Verifies the theorems of `MathlibExt.Analysis.Scattering.DampedGreen2D` and confirms they depend
only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.DampedGreen2D

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreen2D.aestronglyMeasurable_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreen2D.aestronglyMeasurable_deriv

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreen2D.hasDerivAt_integral_of_holo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreen2D.hasDerivAt_integral_of_holo

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreen2D.continuousAt_hankelKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreen2D.continuousAt_hankelKernel

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreen2D.continuousWithinAt_hankelInt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreen2D.continuousWithinAt_hankelInt

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreen2D.im_I_mul_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreen2D.im_I_mul_mul

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreen2D.norm_cpow_neg_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreen2D.norm_cpow_neg_half

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreen2D.norm_dampedGreen2D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreen2D.norm_dampedGreen2D_le

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreen2D.continuousWithinAt_dampedGreen2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreen2D.continuousWithinAt_dampedGreen2D

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreen2D.cpow_neg_half_mul_neg_I' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreen2D.cpow_neg_half_mul_neg_I

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreen2D.sqrt_two_div_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreen2D.sqrt_two_div_eq

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreen2D.dampedGreen2D_neg_I_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreen2D.dampedGreen2D_neg_I_mul

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreen2D.tendsto_dampedGreen2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreen2D.tendsto_dampedGreen2D

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreen2D.norm_dampedGreen2D_le_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreen2D.norm_dampedGreen2D_le_of_le

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreen2D.hankelInt_I_mul_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreen2D.hankelInt_I_mul_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreen2D.abs_le_cosh' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreen2D.abs_le_cosh

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreen2D.hankel_cosh_subst_pointwise' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreen2D.hankel_cosh_subst_pointwise

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreen2D.integrableOn_exp_neg_mul_cosh_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreen2D.integrableOn_exp_neg_mul_cosh_sub

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreen2D.integral_hankel_real_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreen2D.integral_hankel_real_eq

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreen2D.integral_exp_neg_cosh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreen2D.integral_exp_neg_cosh

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreen2D.integral_inv_mul_exp_scale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreen2D.integral_inv_mul_exp_scale

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreen2D.dampedGreen2D_ofReal_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreen2D.dampedGreen2D_ofReal_eq

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreen2D.finrank_R2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreen2D.finrank_R2

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreen2D.integrable_rexp_neg_mul_sq_norm_R2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreen2D.integrable_rexp_neg_mul_sq_norm_R2

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreen2D.integral_rexp_neg_mul_sq_norm_R2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreen2D.integral_rexp_neg_mul_sq_norm_R2

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreen2D.fourier_gaussian_R2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreen2D.fourier_gaussian_R2

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreen2D.heatIntegrand_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreen2D.heatIntegrand_eq

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreen2D.norm_heatIntegrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreen2D.norm_heatIntegrand

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreen2D.measurable_heatIntegrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreen2D.measurable_heatIntegrand

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreen2D.integral_norm_heatIntegrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreen2D.integral_norm_heatIntegrand

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreen2D.integrable_heatIntegrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreen2D.integrable_heatIntegrand

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreen2D.integral_heatIntegrand_x' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreen2D.integral_heatIntegrand_x

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreen2D.integral_cexp_neg_mul_Ioi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreen2D.integral_cexp_neg_mul_Ioi

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreen2D.fourier_dampedGreen2D_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreen2D.fourier_dampedGreen2D_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreen2D.re_pos_of_mem_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreen2D.re_pos_of_mem_ball

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreen2D.differentiableAt_hankelKernel_I_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreen2D.differentiableAt_hankelKernel_I_mul

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreen2D.differentiableAt_hankelInt_I_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreen2D.differentiableAt_hankelInt_I_mul

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreen2D.differentiableAt_dampedGreen2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreen2D.differentiableAt_dampedGreen2D

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreen2D.measurable_dampedGreen2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreen2D.measurable_dampedGreen2D

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreen2D.integrable_dampedBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreen2D.integrable_dampedBound

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreen2D.norm_dampedGreen2D_le_dampedBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreen2D.norm_dampedGreen2D_le_dampedBound

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreen2D.integrable_dampedGreen2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreen2D.integrable_dampedGreen2D

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreen2D.differentiableAt_fourier_dampedGreen2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreen2D.differentiableAt_fourier_dampedGreen2D

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreen2D.quadric_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreen2D.quadric_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreen2D.fourier_dampedGreen2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreen2D.fourier_dampedGreen2D

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreen2D.norm_sub_I_mul_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreen2D.norm_sub_I_mul_ge

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreen2D.tendsto_damped_volumePotential2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreen2D.tendsto_damped_volumePotential2D

end MathlibExtTest.Analysis.Scattering.DampedGreen2D
