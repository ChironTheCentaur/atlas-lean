/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HabermanLemma42LowLow3D

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lintegral_mul_le_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_mul_le_three

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lintegral_comp_sub_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_comp_sub_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lintegral_mul_comp_add_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_mul_comp_add_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.integrable_prod_adjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_prod_adjoint

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.integral_habTrans_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_habTrans_mul

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.integral_kernel_fourierInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_kernel_fourierInv

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habPsi_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habPsi_apply

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habPsi_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habPsi_eq_one

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.integral_habH_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_habH_mul

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.fourierInv_habLKer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourierInv_habLKer

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.integrable_habLKer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_habLKer

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.continuous_habLKer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_habLKer

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.eLpNorm_habLKer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_habLKer

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.measurable_habOpShift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_habOpShift

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.integrable_habOpKer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_habOpKer

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.integral_habOpKer_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_habOpKer_mul

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.fourierInv_const_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourierInv_const_mul

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.fourierInv_habDKer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourierInv_habDKer

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.integrable_habDKer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_habDKer

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.continuous_habDKer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_habDKer

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habLam_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habLam_pos

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habLam_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habLam_succ

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.aestronglyMeasurable_habTrans' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aestronglyMeasurable_habTrans

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habAdj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habAdj

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habAdj_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habAdj_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lintegral_habOpKer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_habOpKer

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.eLpNorm_habTrans_opKer_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_habTrans_opKer_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.eLpNorm_habT_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_habT_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habT_fourierInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habT_fourierInv

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.norm_habBump_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_habBump_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habBump_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habBump_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.norm_habPsi_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_habPsi_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.norm_habLMul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_habLMul_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.fourierInv_habLKer_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourierInv_habLKer_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.continuous_habLMul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_habLMul

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.mul_habLMul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mul_habLMul

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habEta_mul_eq_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habEta_mul_eq_sum

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.norm_habTMul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_habTMul_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.integrable_mulPiece' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_mulPiece

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habShellPair_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habShellPair_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habEta_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habEta_add

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.fourierInv_mul_add_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourierInv_mul_add_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.exists_of_convolution_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_of_convolution_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.eLpNorm_mul_le_six_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_mul_le_six_two

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.eLpNorm_mul_le_two_six' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_mul_le_two_six

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habXHat_le_of_low' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habXHat_le_of_low

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.eLpNorm_fourierInv_indicator_two_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_fourierInv_indicator_two_sq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.eLpNorm_fourierInv_indicator_six_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_fourierInv_indicator_six_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lintegral_sq_lt_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_sq_lt_top

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habLev_antitone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habLev_antitone

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habShell_subset_habLow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habShell_subset_habLow

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.abs_inner_le_of_mem_habShell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_inner_le_of_mem_habShell

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.fourier_lineDeriv_indicator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_lineDeriv_indicator

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habPairTerm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habPairTerm_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.measurableSet_habTail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurableSet_habTail

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habTail_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habTail_zero

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habTail_antitone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habTail_antitone

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habTail_subset_habLow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habTail_subset_habLow

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.indicator_habLow_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms indicator_habLow_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habLowPart_eq_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habLowPart_eq_sum

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.tendsto_habLev' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_habLev

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.tendsto_habTail_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_habTail_two

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habK_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habK_ne_top

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.le_one_add_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms le_one_add_sq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habPiece_facts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habPiece_facts

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lintegral_mul_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_mul_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.integrable_mul_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_mul_mul

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habLLj_alg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habLLj_alg

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habLLj_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habLLj_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.eLpNorm_neg_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_neg_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habLLj_le_of_pairs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habLLj_le_of_pairs

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habWeight_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habWeight_inv

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habPairTerm_le_S' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habPairTerm_le_S

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.aestronglyMeasurable_habQ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aestronglyMeasurable_habQ

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habPairs_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habPairs_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habLam_geom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habLam_geom

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habLLConst_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habLLConst_ne_top

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habLLj_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habLLj_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habLemma42_low' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habLemma42_low

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.integrable_habLL' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_habLL

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habLemma42' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habLemma42
