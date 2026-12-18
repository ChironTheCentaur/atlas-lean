/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.HatVisibilityMargin

/-!
# Explicit visibility margin for hat-function model classes: API Checks

Verifies that every theorem of
`MathlibExt.Analysis.Scattering.HatVisibilityMargin` depends only on the standard
Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.HatVisibilityMargin

open MathlibExt.Analysis.Scattering.HatVisibilityMargin

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.volume_setOf_forall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_setOf_forall

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.volume_Ico_inter_Ioc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_Ico_inter_Ioc

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.mul_hat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms mul_hat

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.mem_voxel_zero_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_voxel_zero_sub

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.measurableSet_overlap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurableSet_overlap

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.volume_overlap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_overlap

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.indicator_mul_cubeFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms indicator_mul_cubeFun

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.integrable_overlap_indicator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_overlap_indicator

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.hatFun_eq_convolution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hatFun_eq_convolution

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.integrable_cubeFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_cubeFun

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.integrable_hatFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_hatFun

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.fourier_cubeFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_cubeFun

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.latticeSum_scaleCoeff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms latticeSum_scaleCoeff

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.fourier_hatFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_hatFun

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.measurableSet_shiftCell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurableSet_shiftCell

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.volume_shiftCell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_shiftCell

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.cubeFun_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cubeFun_sub

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.hatFun_eq_setIntegral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hatFun_eq_setIntegral

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.integrable_norm_voxelFun_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_norm_voxelFun_sq

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.norm_hatFun_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_hatFun_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.norm_scaleCoeff_sq_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_scaleCoeff_sq_sum

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.integrable_cellR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_cellR

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.integral_cellR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_cellR

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.integrable_hatDom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_hatDom

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.setIntegral_shiftCell_eq_hatDom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setIntegral_shiftCell_eq_hatDom

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.norm_hatFun_sq_le_hatDom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_hatFun_sq_le_hatDom

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.integral_hatDom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_hatDom

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.integrable_norm_hatFun_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_norm_hatFun_sq

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.memLp_hatFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_hatFun

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.integral_norm_hatFun_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_norm_hatFun_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.norm_prod_boxFT_sq_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_prod_boxFT_sq_ge

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.le_setIntegral_nyquistCube_norm_fourier_hatFun_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms le_setIntegral_nyquistCube_norm_fourier_hatFun_sq

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.coeFn_hatL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coeFn_hatL2

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.norm_hatL2_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_hatL2_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.le_norm_spectralProj_hatL2_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms le_norm_spectralProj_hatL2_sq

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.hat_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hat_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.hat_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hat_zero

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.prod_hat_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prod_hat_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.hatClass_le_supportedL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hatClass_le_supportedL2

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.hatFun_latticePt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hatFun_latticePt

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.visibleOn_hatClass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms visibleOn_hatClass

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.visibleOn_hatClass_of_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms visibleOn_hatClass_of_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.inv_two_div_pi_pow_six' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inv_two_div_pi_pow_six

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.norm_visibleLeftInverse_hatClass_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_visibleLeftInverse_hatClass_le

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.closedForm_hatClass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms closedForm_hatClass

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.master_theorem_hatClass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms master_theorem_hatClass

/--
info: 'MathlibExt.Analysis.Scattering.HatVisibilityMargin.visibleOn_hatClass_of_ewald' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms visibleOn_hatClass_of_ewald

end MathlibExtTest.Analysis.Scattering.HatVisibilityMargin
