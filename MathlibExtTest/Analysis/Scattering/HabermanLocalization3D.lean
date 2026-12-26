/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HabermanLocalization3D

open MathlibExt.Analysis.Scattering.HabermanLocalization3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLocalization3D.measurableSet_cube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurableSet_cube

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLocalization3D.lintegral_cube_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_cube_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLocalization3D.volume_cube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_cube

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLocalization3D.ofReal_div_four_rpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ofReal_div_four_rpow

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLocalization3D.lintegral_Icc_abs_sub_rpow_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_Icc_abs_sub_rpow_half

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLocalization3D.cube_lintegral_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cube_lintegral_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLocalization3D.norm_sq_symStd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sq_symStd

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLocalization3D.norm_sq_symStdB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sq_symStdB

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLocalization3D.le_norm_of_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms le_norm_of_sq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLocalization3D.abs_y0_le_symStd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_y0_le_symStd

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLocalization3D.abs_y0_le_symStdB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_y0_le_symStdB

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLocalization3D.lintegral_cube_far' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_cube_far

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLocalization3D.lintegral_cube_symStd_A' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_cube_symStd_A

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLocalization3D.abs_re_le_symStdB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_re_le_symStdB

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLocalization3D.abs_sub_signed_sqrt_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_sub_signed_sqrt_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLocalization3D.lintegral_cube_symStdB_B' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_cube_symStdB_B

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLocalization3D.closedBall_subset_cube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms closedBall_subset_cube

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLocalization3D.lintegral_closedBall_le_cube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_closedBall_le_cube

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLocalization3D.habSym_one_eq_symStdB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habSym_one_eq_symStdB

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLocalization3D.lintegral_closedBall_habSym_one_inv_le_small' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_closedBall_habSym_one_inv_le_small

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLocalization3D.lintegral_closedBall_habSym_one_inv_le_any' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_closedBall_habSym_one_inv_le_any

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLocalization3D.lintegral_closedBall_habSym_one_inv_le_large' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_closedBall_habSym_one_inv_le_large

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLocalization3D.lintegral_closedBall_habSym_inv_eq_scale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_closedBall_habSym_inv_eq_scale

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLocalization3D.lintegral_closedBall_habSym_inv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_closedBall_habSym_inv_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLocalization3D.norm_habSym_add_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_habSym_add_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLocalization3D.norm_freq_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_freq_sub

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLocalization3D.habW_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habW_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLocalization3D.fourier_mul_eq_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_mul_eq_integral

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLocalization3D.sq_lintegral_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_lintegral_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLocalization3D.exists_dyadic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_dyadic

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLocalization3D.lintegral_kernel_dyadic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_kernel_dyadic

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLocalization3D.setLIntegral_closedBall_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setLIntegral_closedBall_smul

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLocalization3D.measurable_habSym_freq_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_habSym_freq_inv

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLocalization3D.lintegral_closedBall_habSym_freq_inv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_closedBall_habSym_freq_inv_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLocalization3D.lintegral_closedBall_one_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_closedBall_one_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLocalization3D.decayConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms decayConst_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLocalization3D.norm_le_decayConst6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_decayConst6

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLocalization3D.norm_le_decayConst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_decayConst

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLocalization3D.enorm_le_decayConst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms enorm_le_decayConst

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLocalization3D.enorm_mul_weight_le_decayConst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms enorm_mul_weight_le_decayConst

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLocalization3D.enorm_habW_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms enorm_habW_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLocalization3D.habW_mul_lintegral_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habW_mul_lintegral_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLocalization3D.habermanLemma61' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habermanLemma61
