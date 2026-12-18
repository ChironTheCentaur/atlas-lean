/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND

/-!
# Verification Tests for `ComplexWavenumberAnalyticityAndDispersion3DND`

Verifies that all 85 theorems of Track Z1 (entire holomorphy of the complex-wavenumber
Lippmann–Schwinger operator, open non-resonant set and holomorphic resolvent, zero-smallness
non-resonance in the first quadrant and the 90° sector, holomorphic far field with Cauchy formula
and identity-principle non-invisibility, complex reciprocity, Schwarz reflection and real-axis
consistency with Step 50) depend solely on `[propext, Classical.choice, Quot.sound]`.
-/

open MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.integral_norm_yukawa_mul_L2_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_norm_yukawa_mul_L2_le

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.integrable_kernel_mul_L2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_kernel_mul_L2

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.memLp_kernelL2ToLInfRaw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_kernelL2ToLInfRaw

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.integral_norm_kernel_mul_L2_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_norm_kernel_mul_L2_le

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.kernelL2ToLInfOp_coeFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kernelL2ToLInfOp_coeFn

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.norm_kernelL2ToLInfOp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_kernelL2ToLInfOp_le

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.kernelL2ToLInfOp_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kernelL2ToLInfOp_congr

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.kernelL2ToLInfOp_sub_sub_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kernelL2ToLInfOp_sub_sub_smul

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.greenConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms greenConst_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.neg_I_mul_re' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms neg_I_mul_re

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.norm_sub_le_two_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_le_two_mul

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.norm_dampedGreen3D_le_yukawa_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_dampedGreen3D_le_yukawa_one

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.measurable_complexGreenKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_complexGreenKernel

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.measurable_complexGreenDerivKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_complexGreenDerivKernel

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.kernelBound_complexGreenKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kernelBound_complexGreenKernel

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.kernelBound_complexGreenDerivKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kernelBound_complexGreenDerivKernel

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.norm_complexHelmholtzL2ToLInfOp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_complexHelmholtzL2ToLInfOp_le

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.complexGreenKernel_add_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms complexGreenKernel_add_sub

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.kernelBound_complexGreen_remainder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kernelBound_complexGreen_remainder

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.norm_complexHelmholtzL2ToLInfOp_taylor_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_complexHelmholtzL2ToLInfOp_taylor_le

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.hasDerivAt_complexHelmholtzL2ToLInfOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_complexHelmholtzL2ToLInfOp

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.differentiable_complexHelmholtzL2ToLInfOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiable_complexHelmholtzL2ToLInfOp

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.hasDerivAt_lsOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_lsOp

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.differentiable_lsOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiable_lsOp

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.hasDerivAt_ringInverse_one_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_ringInverse_one_sub

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.isOpen_nonResonantSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isOpen_nonResonantSet

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.hasDerivAt_lsResolvent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_lsResolvent

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.differentiableOn_lsResolvent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiableOn_lsResolvent

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.analyticOnNhd_lsResolvent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms analyticOnNhd_lsResolvent

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.lsResolvent_lippmannSchwinger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lsResolvent_lippmannSchwinger

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.neg_I_mul_eq_dampedHelmholtzAlpha' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms neg_I_mul_eq_dampedHelmholtzAlpha

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.complexHelmholtzL2ToLInfOp_eq_damped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms complexHelmholtzL2ToLInfOp_eq_damped

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.complexHelmholtzL2ToLInfOp_I_mul_eq_yukawa' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms complexHelmholtzL2ToLInfOp_I_mul_eq_yukawa

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.scatteredSourceOp_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scatteredSourceOp_smul

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.re_mul_inv_nonneg_of_re_mul_conj_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms re_mul_inv_nonneg_of_re_mul_conj_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.dampedHelmholtzSymbol_eq_inv_sub_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dampedHelmholtzSymbol_eq_inv_sub_sq

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.firstQuadrant_symbol_re_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms firstQuadrant_symbol_re_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.sector_symbol_re_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sector_symbol_re_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.firstQuadrant_subset_nonResonantSet_I_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms firstQuadrant_subset_nonResonantSet_I_smul

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.rightSector_subset_nonResonantSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rightSector_subset_nonResonantSet

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.imagAxis_subset_nonResonantSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms imagAxis_subset_nonResonantSet

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.norm_LInfR3_le_of_ae_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_LInfR3_le_of_ae_bound

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.abs_inner_le_of_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_inner_le_of_mem

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.norm_exp_I_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_exp_I_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.memLp_exp_I_mul_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_exp_I_mul_inner

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.memLp_I_inner_mul_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_I_inner_mul_exp

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.hasDerivAt_complexPlaneWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_complexPlaneWave

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.differentiable_complexPlaneWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiable_complexPlaneWave

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.volume_ne_top_of_subset_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_ne_top_of_subset_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.integrable_mul_eta_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_mul_eta_mul

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.farPairing_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farPairing_apply

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.differentiableOn_complexFarField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiableOn_complexFarField

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.analyticOnNhd_complexFarField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms analyticOnNhd_complexFarField

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.complexFarField_cauchy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms complexFarField_cauchy

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.complexFarField_eqOn_zero_of_frequently' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms complexFarField_eqOn_zero_of_frequently

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.complexFarField_eqOn_zero_of_real_band' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms complexFarField_eqOn_zero_of_real_band

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.complexGreenKernel_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms complexGreenKernel_symm

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.scatteredSourceOp_zero_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scatteredSourceOp_zero_ae

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.lsOp_coeFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lsOp_coeFn

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.farPairing_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farPairing_symm

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.integrable_L2R3_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_L2R3_restrict

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.farPairing_lsOp_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farPairing_lsOp_symm

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.farPairing_lsResolvent_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farPairing_lsResolvent_symm

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.complexFarField_reciprocity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms complexFarField_reciprocity

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.memLp_conj_LInfR3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_conj_LInfR3

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.conjLInf_coeFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conjLInf_coeFn

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.conjLInf_conjLInf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conjLInf_conjLInf

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.conjLInf_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conjLInf_add

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.conjLInf_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conjLInf_sub

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.conjLInf_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conjLInf_smul

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.norm_conjLInf_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_conjLInf_le

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.conj_complexGreenKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conj_complexGreenKernel

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.isRealContrast_lInfToSupportedL2ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isRealContrast_lInfToSupportedL2ND

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.lsOp_neg_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lsOp_neg_conj

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.conjSandwich_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conjSandwich_apply

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.neg_conj_mem_nonResonantSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms neg_conj_mem_nonResonantSet

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.lsResolvent_neg_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lsResolvent_neg_conj

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.conjLInf_complexPlaneWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conjLInf_complexPlaneWave

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.conj_farPairing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conj_farPairing

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.complexFarField_neg_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms complexFarField_neg_conj

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.sector_subset_nonResonantSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sector_subset_nonResonantSet

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.complexGreenKernel_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms complexGreenKernel_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.lsOp_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lsOp_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.complexPlaneWave_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms complexPlaneWave_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND.complexFarField_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms complexFarField_ofReal
