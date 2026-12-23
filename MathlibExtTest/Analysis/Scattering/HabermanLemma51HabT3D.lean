/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HabermanLemma51HabT3D

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habShear_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habShear_apply

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.measurePreserving_habShear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurePreserving_habShear

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.stronglyMeasurable_habLineKer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stronglyMeasurable_habLineKer

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lintegral_habLineKer_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_habLineKer_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habTrans_eq_habConv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habTrans_eq_habConv

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.fourier_habLineKer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_habLineKer

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.ae_integrable_translate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_integrable_translate

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lintegral_habDKer_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_habDKer_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.measurable_habDKer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_habDKer

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lintegral_habH_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_habH_ne_top

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habT_ae_eq_habConv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habT_ae_eq_habConv

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.fourier_habTKer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_habTKer

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.memLp_two_habDKer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_two_habDKer

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.stronglyMeasurable_habTKer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stronglyMeasurable_habTKer

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lintegral_habTKer_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_habTKer_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.integrable_habTKer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_habTKer

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.memLp_two_habTKer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_two_habTKer

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habDir_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habDir_map

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.measurable_habTKer_rot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_habTKer_rot

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habTMul_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habTMul_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habPsi_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habPsi_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lintegral_rot_fourier_habTKer_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_rot_fourier_habTKer_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.eLpNorm_habG_le_habGL1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_habG_le_habGL1

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habGL1_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habGL1_ne_top

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habT51Const_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habT51Const_ne_top

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.min_one_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms min_one_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habLemma51_habT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habLemma51_habT

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habTMul_eq_zero_of_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habTMul_eq_zero_of_ge

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lintegral_rot_fourier_habTKer_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_rot_fourier_habTKer_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habLev_div_habLam' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habLev_div_habLam

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habW3_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habW3_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.max_mul_min_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms max_mul_min_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habW3_mul_min_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habW3_mul_min_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.tsum_le_three_of_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tsum_le_three_of_window

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.measurable_habWt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_habWt

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habWt_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habWt_ne_top

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.continuous_habLKer_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_habLKer_joint

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.continuous_habDKer_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_habDKer_joint

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.measurable_habKFam' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_habKFam

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habGeom_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habGeom_ne_top

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habOrthC_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habOrthC_ne_top

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lintegral_rot_fourier_habTKer_block_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_rot_fourier_habTKer_block_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.tsum_ite_le_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tsum_ite_le_succ

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.inv_mul_habWin_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inv_mul_habWin_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lintegral_habRho23_fourier_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_habRho23_fourier_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habSumConst_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habSumConst_ne_top

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habWt_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habWt_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habLemma51_sumH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habLemma51_sumH

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habLemma51_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habLemma51_sum

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habW_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habW_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habW_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habW_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habW_rpow_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habW_rpow_three

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lintegral_coord_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_coord_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lintegral_norm_three_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_norm_three_ne_top

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.eLpNorm_habT_rpow_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_habT_rpow_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.measurable_habA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_habA

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habA_23' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habA_23

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lintegral_mul_cube_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_mul_cube_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.volume_line_ball_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_line_ball_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.norm_habDir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_habDir

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lintegral_habT_cube_le_of_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_habT_cube_le_of_support

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habW3_mul_habLev_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habW3_mul_habLev_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.norm_habH_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_habH_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habNuTailC_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habNuTailC_ne_top

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habT_tail_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habT_tail_le
