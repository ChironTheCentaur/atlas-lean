/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D`

Axiom hygiene checks: every theorem of the module depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.NovikovKernelConvolution3D

open MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D.fourier_add_pt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_add_pt

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D.mFourier_add_pt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mFourier_add_pt

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D.integrable_conv_prod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_conv_prod

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D.mFourierCoeff_eq_torus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mFourierCoeff_eq_torus

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D.mFourierCoeff_torusConv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mFourierCoeff_torusConv

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D.summable_one_add_sq_rpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms summable_one_add_sq_rpow

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D.summable_one_add_normSq_inv_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms summable_one_add_normSq_inv_sq

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D.shiftedFreq_sq_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftedFreq_sq_ge

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D.faddeevEigG_re_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faddeevEigG_re_ge

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D.kernelDelta_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kernelDelta_pos

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D.norm_faddeevEigG_ge_quadratic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_faddeevEigG_ge_quadratic

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D.memℓp_faddeevKernelSeq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memℓp_faddeevKernelSeq

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D.mFourierCoeff_faddeevKernelTorus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mFourierCoeff_faddeevKernelTorus

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D.torusMeasure3_isNegInvariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms torusMeasure3_isNegInvariant

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D.integrable_of_L2Torus3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_of_L2Torus3

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D.memLp_sub_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_sub_left

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D.integral_norm_sq_sub_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_norm_sq_sub_left

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D.norm_torusConv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_torusConv_le

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D.aestronglyMeasurable_torusConv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aestronglyMeasurable_torusConv

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D.memLp_torusConv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_torusConv

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D.faddeevTorusOpG_ae_eq_torusConv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faddeevTorusOpG_ae_eq_torusConv

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D.boxToTorus_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boxToTorus_sub

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D.halfPhase_mul_conj_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms halfPhase_mul_conj_eq

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D.cgoPlaneWave_mul_negVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoPlaneWave_mul_negVec

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D.faddeevPot_ae_eq_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faddeevPot_ae_eq_kernel

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D.integrable_kernel_prod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_kernel_prod

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D.integral_kernel_swap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_kernel_swap

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D.integrableOn_kernel_pairing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrableOn_kernel_pairing

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D.integrableOn_helmholtzGreen3D_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrableOn_helmholtzGreen3D_ball

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D.integrableOn_faddeevKernelR_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrableOn_faddeevKernelR_ball

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D.integrable_kernel_shift_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_kernel_shift_mul

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D.integrableOn_kernel_pairing_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrableOn_kernel_pairing_mul

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D.continuousAt_kernel_pairing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuousAt_kernel_pairing

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D.eq_zero_of_continuousAt_of_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_continuousAt_of_ae

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D.faddeevKernelR_sub_green_helmholtz_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faddeevKernelR_sub_green_helmholtz_free

end MathlibExtTest.Analysis.Scattering.NovikovKernelConvolution3D
