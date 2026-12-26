/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HabermanLemma33Strichartz3D

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.tripleConv_eq_prod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tripleConv_eq_prod

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lintegral_tripleConv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_tripleConv

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lintegral_mul_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_mul_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.tripleConv_indicator_mul_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tripleConv_indicator_mul_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.fourier_ae_eq_toLp_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_ae_eq_toLp_fourier

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.eLpNorm_fourier_two_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_fourier_two_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.integrable_conv3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_conv3

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.fourier_conv3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_conv3

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.enorm_conv3_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms enorm_conv3_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.eLpNorm_natCast_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_natCast_pow

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.eLpNorm_two_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_two_pow

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.eLpNorm_six_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_six_pow

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.continuous_fourier_of_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_fourier_of_integrable

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.eLpNorm_fourier_six_pow_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_fourier_six_pow_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.tripleConv_comp_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tripleConv_comp_neg

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.eLpNorm_fourierInv_six_pow_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_fourierInv_six_pow_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.volume_abs_mem_Icc_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_abs_mem_Icc_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.volume_sq_mem_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_sq_mem_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.volume_annulus_section_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_annulus_section_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.vec3_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vec3_sub

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.measurable_vec3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_vec3

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lintegral_fin3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_fin3

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.measurableSet_Ann3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurableSet_Ann3

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.neg_mem_Ann3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms neg_mem_Ann3

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lintegral_Ann3_inter_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_Ann3_inter_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lintegral_Ann3_good_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_Ann3_good_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.vec3_mem_Ann3_swap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vec3_mem_Ann3_swap

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lintegral_Ann3_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_Ann3_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.rpow_neg_half_anti' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rpow_neg_half_anti

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.volume_Ann3_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_Ann3_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lintegral_Ann3_dist_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_Ann3_dist_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.exists_basis_01' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_basis_01

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.exists_basis_0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_basis_0

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.coordEquiv_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coordEquiv_sub

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.perpSq_eq_coord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms perpSq_eq_coord

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.mem_habCyl0_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_habCyl0_iff

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.indicator_habCyl0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms indicator_habCyl0

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lintegral_comp_coordEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_comp_coordEquiv

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.measurableSet_habCyl0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurableSet_habCyl0

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.volume_habCyl0_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_habCyl0_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lintegral_habCyl0_perp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_habCyl0_perp_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lintegral_habCyl0_inter_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_habCyl0_inter_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.neg_mem_habCyl0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms neg_mem_habCyl0

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.le_rpow_half_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms le_rpow_half_mul

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lintegral_habCyl0_inter_le_rpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_habCyl0_inter_le_rpow

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.tripleConv_habCyl_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tripleConv_habCyl_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.perpSq_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms perpSq_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.perpSq_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms perpSq_smul

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.mem_habCyl0_of_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_habCyl0_of_smul

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habSym_re' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habSym_re

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habSym_im' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habSym_im

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habSym_norm_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habSym_norm_ge

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.sub_mem_habCyl0_of_habMod_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sub_mem_habCyl0_of_habMod_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habConst_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habConst_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.freq_sub_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms freq_sub_smul

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habLemma33_12' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habLemma33_12

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.eLpNorm_fourierInv_six_pow_le_habXHat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_fourierInv_six_pow_le_habXHat

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habSym_norm_ge_far' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habSym_norm_ge_far

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.tripleConv_indicator_le_volume_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tripleConv_indicator_le_volume_sq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.eLpNorm_six_le_fderiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_six_le_fderiv

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.eLpNorm_two_pow_gen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_two_pow_gen

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.norm_sq_clm_le_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sq_clm_le_sum

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.eLpNorm_fderiv_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_fderiv_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.fourierInv_add_of_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourierInv_add_of_integrable

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.fourierInv_finset_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourierInv_finset_sum

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.continuous_fourierInv_of_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_fourierInv_of_integrable

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.le_of_pow_six_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms le_of_pow_six_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.shell_const_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shell_const_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.shell_sum_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shell_sum_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habLemma33_bottom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habLemma33_bottom

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habLemma33_mid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habLemma33_mid

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.continuous_habMod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_habMod

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.indicator_low_eq_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms indicator_low_eq_sum

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habXHat_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habXHat_mono

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habLemma33_low' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habLemma33_low

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habLemma33_high' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habLemma33_high

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habLemma33_13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habLemma33_13

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habLemma33_low_of_measurable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habLemma33_low_of_measurable
