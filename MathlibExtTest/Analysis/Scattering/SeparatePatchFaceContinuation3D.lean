/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D

/-! Axiom checks for `SeparatePatchFaceContinuation3D` (SS3: the output moved to the whole open
face, separate-patch adjacent-face stability). -/


/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.contDiff_cutX' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.contDiff_cutX

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.cutX_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.cutX_eq_zero

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.cutX_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.cutX_eq_one

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.cutX_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.cutX_nonneg

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.cutX_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.cutX_le_one

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.cutX_eventually_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.cutX_eventually_one

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.vanishesBoxBdryR_of_bdry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.vanishesBoxBdryR_of_bdry

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.norm_h1ValLp_le_of_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.norm_h1ValLp_le_of_ae

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.lift_val_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.lift_val_le

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.normD_pd_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.normD_pd_le

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.aff_eq_affL' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.aff_eq_affL

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.norm_affL_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.norm_affL_le

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.normD_aff_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.normD_aff_le

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.normD_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.normD_mul_le

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.normD_gradDot_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.normD_gradDot_le

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.normD_liftV_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.normD_liftV_le

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.nearN_bdry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.nearN_bdry

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.nearN_eq_zero_of_bdry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.nearN_eq_zero_of_bdry

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.exists_slab_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.exists_slab_current

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.front_ball_holder_even' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.front_ball_holder_even

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.abs_sub_le_of_fderiv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.abs_sub_le_of_fderiv_le

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.abs_le_of_local_lipschitz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.abs_le_of_local_lipschitz

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.bp_finTwoArrow_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.bp_finTwoArrow_symm

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.setIntegral_boxCube_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.setIntegral_boxCube_two

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.setIntegral_Ioc_bumpTest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.setIntegral_Ioc_bumpTest

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.abs_face_le_of_patch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.abs_face_le_of_patch

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.coord_mem_uIcc_of_mem_segment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.coord_mem_uIcc_of_mem_segment

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.abs_lt_of_mem_uIcc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.abs_lt_of_mem_uIcc

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.abs_le_ssSmall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.abs_le_ssSmall

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.abs_le_of_face_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.abs_le_of_face_square

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.patchTest_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.patchTest_ne_zero

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.tsupport_patchTest_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.tsupport_patchTest_subset

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.tsupport_patchTest_subset_nearN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.tsupport_patchTest_subset_nearN

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.vanishesOffPatch_patchTest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.vanishesOffPatch_patchTest

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.rate_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.rate_le

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.ssKl_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.ssKl_nonneg

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.ssKD_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.ssKD_pos

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.norm_le_two_L' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.norm_le_two_L

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.normD_liftV_le_ssKl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.normD_liftV_le_ssKl

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.normD_liftDiff_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.normD_liftDiff_le

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.ssU_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.ssU_pos

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.ssSmall_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.ssSmall_pos

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.ssExp_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.ssExp_pos

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.ssT_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.ssT_pos

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.ssθ_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.ssθ_pos

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.ssCf_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.ssCf_pos

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.ssK_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.ssK_pos

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.patch_rate_le_ssCf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.patch_rate_le_ssCf

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.integrableOn_boxCube_face' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.integrableOn_boxCube_face

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.abs_le_on_face' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.abs_le_on_face

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.exists_faceGap_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D.exists_faceGap_le
