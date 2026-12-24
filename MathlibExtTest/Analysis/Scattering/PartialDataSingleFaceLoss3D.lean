/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D

open MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.lossUnit_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lossUnit_pos

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.lossR₀_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lossR₀_lt

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.half_sub_lossR₀' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms half_sub_lossR₀

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.unitBumpSlope_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unitBumpSlope_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.patchTestConst_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms patchTestConst_le

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.supNorm3_le_of_mem_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms supNorm3_le_of_mem_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.le_supNorm3_of_mem_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms le_supNorm3_of_mem_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.closedBall_subset_box' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms closedBall_subset_box

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.setIntegral_sq_le_of_subset_box' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setIntegral_sq_le_of_subset_box

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.dist_frontPoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dist_frontPoint

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.supNorm3_frontPoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms supNorm3_frontPoint

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.slabChart_symm_frontPoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms slabChart_symm_frontPoint

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.liftDiff_mem_H10' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms liftDiff_mem_H10

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.h1AnisoBilin_liftDiff_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms h1AnisoBilin_liftDiff_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.norm_h1ValLp_liftDiff_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_h1ValLp_liftDiff_le

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.contDiff_two_of_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_two_of_top

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.gradVec_eq_zero_of_halfspace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gradVec_eq_zero_of_halfspace

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.gradVec_eq_zero_of_tsupport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gradVec_eq_zero_of_tsupport

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.frontK_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms frontK_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.faceRateConst_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faceRateConst_pos

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.frontHolderConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms frontHolderConst_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.liftConst_ge_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms liftConst_ge_one

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.abs_inv_mul_le_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_inv_mul_le_rate

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.patch_rate_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms patch_rate_le

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.frontM_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms frontM_eq

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.front_mass_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms front_mass_le

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.chainT_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chainT_pos

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.frameRate_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms frameRate_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.rpow_mul_rpow_one_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rpow_mul_rpow_one_sub

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.frame_mass_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms frame_mass_le

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.frame_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms frame_order

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.lossLam_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lossLam_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.abs_pairing_sub_le_lossLam' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_pairing_sub_le_lossLam

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.frameRate_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms frameRate_eq

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.lossLam_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lossLam_eq

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.lossExp_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lossExp_pos

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.lossHolderConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lossHolderConst_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.four_lossLam_le_lossDist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms four_lossLam_le_lossDist

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.norm_le_of_isoMat3_ne_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_of_isoMat3_ne_one

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.single_face_partial_to_full_loss_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms single_face_partial_to_full_loss_3D

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.single_face_loglog_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms single_face_loglog_stability_3D
