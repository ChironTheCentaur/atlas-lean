/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D

/-!
# Linear sampling / range test for 3D inverse obstacle scattering: soundness checks

Confirms every theorem of `MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D`
depends only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.InverseObstacleLinearSampling3D

open MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.planeWaveFun_neg_eq_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeWaveFun_neg_eq_conj

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.planeWaveFun_circle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeWaveFun_circle

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.circleFarField_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms circleFarField_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.circlePointSource_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms circlePointSource_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.norm_cos_le_exp_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cos_le_exp_norm

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.norm_sin_le_exp_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sin_le_exp_norm

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.norm_circlePhase_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_circlePhase_le

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.differentiable_circleFarField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiable_circleFarField

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.differentiable_circlePointSource' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiable_circlePointSource

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.re_circlePhase_mul_I' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms re_circlePhase_mul_I

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.densityFarField_ne_pointSource_of_separated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms densityFarField_ne_pointSource_of_separated

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.exists_unit_orthogonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_unit_orthogonal

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.norm_cos_smul_add_sin_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cos_smul_add_sin_smul

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.pointSource_not_mem_farFieldRange' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pointSource_not_mem_farFieldRange

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.planeWaveFun_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeWaveFun_add

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.densityFarField_indicator_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms densityFarField_indicator_ball

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.ballFarField_eq_of_norm_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ballFarField_eq_of_norm_eq_one

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.ballFarField_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ballFarField_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.pointSource_mem_farFieldRange' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pointSource_mem_farFieldRange

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.convex_farFieldRange_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms convex_farFieldRange_test

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.isFiniteMeasure_restrict_of_subset_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isFiniteMeasure_restrict_of_subset_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.herglotzVec_coeFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms herglotzVec_coeFn

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.inner_herglotzVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_herglotzVec

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.norm_herglotzVec_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_herglotzVec_le

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.norm_planeWaveFun_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_planeWaveFun_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.continuous_herglotzVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_herglotzVec

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.memLp_farFieldFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_farFieldFun

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.farFieldAdj_coeFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldAdj_coeFn

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.integrable_smul_herglotzVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_smul_herglotzVec

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.herglotzOp_eq_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms herglotzOp_eq_integral

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.farFieldOp_factorization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldOp_factorization

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.farFieldMatrix_factorization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldMatrix_factorization

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.contrastOp_coeFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contrastOp_coeFn

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.inner_contrastOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_contrastOp

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.integrable_inner_contrastOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_inner_contrastOp

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.im_inner_contrastOp_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms im_inner_contrastOp_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.re_inner_contrastOp_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms re_inner_contrastOp_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.isSelfAdjoint_contrastOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isSelfAdjoint_contrastOp

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.farFieldKernel_born' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldKernel_born

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.lsContrastOp_factorization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lsContrastOp_factorization

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.inner_farFieldOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_farFieldOp

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.im_inner_farFieldOp_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms im_inner_farFieldOp_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.re_inner_farFieldOp_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms re_inner_farFieldOp_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.isSelfAdjoint_farFieldOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isSelfAdjoint_farFieldOp

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.born_farFieldOp_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms born_farFieldOp_sign

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.continuous_pointSourceFarField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_pointSourceFarField

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.pointSourceLp_coeFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pointSourceLp_coeFn

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.linearSampling_exterior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linearSampling_exterior

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.linearSampling_interior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linearSampling_interior

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D.linearSampling_unitBall_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linearSampling_unitBall_witness

end MathlibExtTest.Analysis.Scattering.InverseObstacleLinearSampling3D
