/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.VoxelVisibilityMargin

/-!
# Explicit visibility margin for voxel model classes: API Checks

Verifies that every theorem of
`MathlibExt.Analysis.Scattering.VoxelVisibilityMargin` depends only on the standard
Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.VoxelVisibilityMargin

open MathlibExt.Analysis.Scattering.VoxelVisibilityMargin

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.fourierChar_neg_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourierChar_neg_mul

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.boxFT_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boxFT_zero

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.boxFT_of_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boxFT_of_ne

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.norm_boxFT_of_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_boxFT_of_ne

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.two_div_pi_mul_le_norm_boxFT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_div_pi_mul_le_norm_boxFT

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.integral_fourierChar_int_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_fourierChar_int_mul

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.integral_Ico_fourierChar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_Ico_fourierChar

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.coe_fourierChar_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coe_fourierChar_sum

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.integral_euclidean_prod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_euclidean_prod

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.indicator_setOf_forall_prod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms indicator_setOf_forall_prod

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.measurableSet_setOf_forall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurableSet_setOf_forall

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.volume_setOf_forall_Ico' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_setOf_forall_Ico

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.measurableSet_voxel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurableSet_voxel

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.measurableSet_nyquistCube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurableSet_nyquistCube

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.volume_voxel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_voxel

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.inner_latticePt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_latticePt

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.fourier_voxel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_voxel

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.volume_nyquistCube_lt_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_nyquistCube_lt_top

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.setIntegral_nyquistCube_prod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setIntegral_nyquistCube_prod

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.conj_fourierChar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conj_fourierChar

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.continuous_latticeSum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_latticeSum

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.setIntegral_nyquistCube_norm_latticeSum_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setIntegral_nyquistCube_norm_latticeSum_sq

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.disjoint_voxel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms disjoint_voxel

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.voxelFun_of_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms voxelFun_of_mem

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.norm_voxelFun_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_voxelFun_sq

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.integrable_voxel_indicator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_voxel_indicator

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.integrable_voxelFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_voxelFun

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.memLp_voxelFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_voxelFun

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.integral_norm_voxelFun_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_norm_voxelFun_sq

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.fourier_voxelFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_voxelFun

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.norm_prod_boxFT_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_prod_boxFT_ge

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.le_setIntegral_nyquistCube_norm_fourier_voxelFun_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms le_setIntegral_nyquistCube_norm_fourier_voxelFun_sq

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.norm_sq_eq_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sq_eq_integral

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.norm_spatialProj_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_spatialProj_sq

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.norm_spatialProj_fourier_le_norm_spectralProj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_spatialProj_fourier_le_norm_spectralProj

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.coeFn_voxelL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coeFn_voxelL2

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.norm_voxelL2_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_voxelL2_sq

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.le_norm_spectralProj_voxelL2_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms le_norm_spectralProj_voxelL2_sq

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.voxelClass_le_supportedL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms voxelClass_le_supportedL2

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.visibleOn_voxelClass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms visibleOn_voxelClass

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.nyquistCube_subset_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nyquistCube_subset_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.visibleOn_voxelClass_of_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms visibleOn_voxelClass_of_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.inv_two_div_pi_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inv_two_div_pi_pow

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.norm_visibleLeftInverse_voxelClass_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_visibleLeftInverse_voxelClass_le

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.closedForm_voxelClass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms closedForm_voxelClass

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.master_theorem_voxelClass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms master_theorem_voxelClass

/--
info: 'MathlibExt.Analysis.Scattering.VoxelVisibilityMargin.visibleOn_voxelClass_of_ewald' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms visibleOn_voxelClass_of_ewald

end MathlibExtTest.Analysis.Scattering.VoxelVisibilityMargin
