/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D

open MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.deriv_smoothTransition_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms deriv_smoothTransition_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.bddAbove_abs_deriv_smoothTransition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bddAbove_abs_deriv_smoothTransition

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.abs_deriv_smoothTransition_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_deriv_smoothTransition_le

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.stepSlope_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stepSlope_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.contDiff_cut1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_cut1

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.cut1_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cut1_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.mul_le_one_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mul_le_one_of_le

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.cut1_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cut1_le_one

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.abs_cut1_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_cut1_le_one

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.cut1_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cut1_eq_one

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.cut1_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cut1_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.abs_deriv_cut1_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_deriv_cut1_le

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.continuous_supNorm3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_supNorm3

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.supNorm3_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms supNorm3_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.exists_abs_eq_supNorm3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_abs_eq_supNorm3

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.isClosed_frameSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isClosed_frameSet

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.measurableSet_frameSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurableSet_frameSet

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.contDiff_cube3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_cube3

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.gradVec_eq_deriv_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gradVec_eq_deriv_line

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.abs_gradVec_cube3_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_gradVec_cube3_le

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.abs_cube3_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_cube3_le_one

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.cube3_cut1_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cube3_cut1_eq_one

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.cube3_cut1_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cube3_cut1_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.gradVec_eq_zero_of_eventuallyEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gradVec_eq_zero_of_eventuallyEq

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.cube3_cut1_eventually_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cube3_cut1_eventually_one

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.cube3_cut1_eventually_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cube3_cut1_eventually_zero

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.contDiff_psiCut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_psiCut

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.contDiff_zetaCut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_zetaCut

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.abs_gradVec_psiCut_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_gradVec_psiCut_le

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.psiSlope_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms psiSlope_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.zetaSlope_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zetaSlope_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.psiCut_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms psiCut_eq_one

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.psiCut_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms psiCut_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.psiCut_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms psiCut_inner

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.mem_frameSet_of_gradVec_psiCut_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_frameSet_of_gradVec_psiCut_ne

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.vanishesBoxBdryR_psiCut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vanishesBoxBdryR_psiCut

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.abs_zetaCut_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_zetaCut_le_one

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.gradVec_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gradVec_mul

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.gradVec_const_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gradVec_const_sub

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.abs_gradVec_zetaCut_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_gradVec_zetaCut_le

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.zetaCut_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zetaCut_eq_one

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.zetaCut_eventually_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zetaCut_eventually_zero

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.zetaCut_off_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zetaCut_off_frame

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.shell_inputs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shell_inputs

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.integral_sq_zetaCut_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_sq_zetaCut_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.integral_sq_mul_grad_zetaCut_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_sq_mul_grad_zetaCut_le

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.card_frameGrid_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms card_frameGrid_le

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.frameGrid_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms frameGrid_subset

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.exists_frameGrid_near' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_frameGrid_near

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.setIntegral_frameSet_le_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setIntegral_frameSet_le_sum

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.setIntegral_frameSet_le_card_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setIntegral_frameSet_le_card_mul

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.integrableOn_sq_closedBall_of_rep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrableOn_sq_closedBall_of_rep

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.setIntegral_frameSet_sq_le_of_front' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setIntegral_frameSet_sq_le_of_front

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.frameSet_subset_box' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms frameSet_subset_box

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.setIntegral_frameSet_muBox3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setIntegral_frameSet_muBox3

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.norm_complex_combo_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_complex_combo_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D.norm_weakIsoDtNPairingC_sub_le_of_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_weakIsoDtNPairingC_sub_le_of_real
