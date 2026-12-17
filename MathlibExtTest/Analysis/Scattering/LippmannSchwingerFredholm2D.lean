/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

public import MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D

/-!
# 2D Lippmann–Schwinger Fredholm theory: API checks

Verifies the theorems of `MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D` and confirms
they depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.LippmannSchwingerFredholm2D

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.isUnit_one_add_comp_of_isUnit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.isUnit_one_add_comp_of_isUnit

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.isUnit_one_sub_comp_of_isUnit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.isUnit_one_sub_comp_of_isUnit

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.isUnit_one_sub_iff_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.isUnit_one_sub_iff_injective

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.finiteDimensional_ker_one_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.finiteDimensional_ker_one_sub

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.isUnit_or_exists_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.isUnit_or_exists_fixed

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.exists_starProjection_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.exists_starProjection_split

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.differentiable_det' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.differentiable_det

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.local_dichotomy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.local_dichotomy

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.eventually_isUnit_of_isUnit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.eventually_isUnit_of_isUnit

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.analytic_fredholm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.analytic_fredholm

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.isCompactOperator_smulRight_innerSL' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.isCompactOperator_smulRight_innerSL

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.isCompactOperator_finset_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.isCompactOperator_finset_sum

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.isCompactOperator_of_sum_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.isCompactOperator_of_sum_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.eLpNorm_two_rpow_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.eLpNorm_two_rpow_eq

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.lintegral_eNorm_mul_le_sqrt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.lintegral_eNorm_mul_le_sqrt

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.eNorm_kernelApply_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.eNorm_kernelApply_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.lintegral_prod_eNorm_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.lintegral_prod_eNorm_sq

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.ae_lintegral_section_lt_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.ae_lintegral_section_lt_top

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.ae_integrable_section' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.ae_integrable_section

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.memLp_kernelApply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.memLp_kernelApply

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.kernelApply_congr_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.kernelApply_congr_right

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.hsApply_ae_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.hsApply_ae_eq

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.norm_hsApply_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.norm_hsApply_le

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.hsApply_add_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.hsApply_add_right

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.hsApply_smul_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.hsApply_smul_right

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.kernelApply_ae_congr_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.kernelApply_ae_congr_left

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.hsApply_add_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.hsApply_add_left

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.hsApply_smul_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.hsApply_smul_left

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.hsOp_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.hsOp_apply

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.norm_hsOp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.norm_hsOp_le

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.eLpNorm_conj_section' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.eLpNorm_conj_section

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.ae_memLp_conj_section' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.ae_memLp_conj_section

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.kernelApply_eq_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.kernelApply_eq_inner

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.eNorm_kernelSection_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.eNorm_kernelSection_sq

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.sum_norm_sq_hsOp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.sum_norm_sq_hsOp_le

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.isCompactOperator_hsOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.isCompactOperator_hsOp

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.norm_green2D_sq_le_rpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.norm_green2D_sq_le_rpow

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.memLp_green2D_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.memLp_green2D_ball

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.greenL2Mass_lt_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.greenL2Mass_lt_top

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.lintegral_green2D_sub_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.lintegral_green2D_sub_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.aestronglyMeasurable_lsKernelFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.aestronglyMeasurable_lsKernelFun

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.lintegral_lsKernelFun_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.lintegral_lsKernelFun_le

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.memLp_lsKernelFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.memLp_lsKernelFun

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.lsOp2D_ae_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.lsOp2D_ae_eq

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.isCompactOperator_lsOp2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.isCompactOperator_lsOp2D

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.norm_lsOp2D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.norm_lsOp2D_le

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.lsKernel2D_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.lsKernel2D_smul

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.lsOp2D_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.lsOp2D_smul

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.lsOp2D_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.lsOp2D_zero

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.isUnit_one_sub_lsOp2D_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.isUnit_one_sub_lsOp2D_iff

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.isUnit_or_exists_resonanceState2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.isUnit_or_exists_resonanceState2D

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.finiteDimensional_resonanceStates2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.finiteDimensional_resonanceStates2D

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.totalField2D_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.totalField2D_eq

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.existsUnique_lsSolution2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.existsUnique_lsSolution2D

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.norm_totalField2D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.norm_totalField2D_le

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.totalField2D_ae_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.totalField2D_ae_eq

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.isUnit_one_sub_lsOp2D_of_norm_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.isUnit_one_sub_lsOp2D_of_norm_lt

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.eventually_not_mem_contrastResonanceSet2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.eventually_not_mem_contrastResonanceSet2D

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.isClosed_contrastResonanceSet2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.isClosed_contrastResonanceSet2D

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.finite_contrastResonanceSet2D_inter_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.finite_contrastResonanceSet2D_inter_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.countable_contrastResonanceSet2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.countable_contrastResonanceSet2D

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.zero_not_mem_contrastResonanceSet2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.zero_not_mem_contrastResonanceSet2D

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.norm_planeWave2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.norm_planeWave2D

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.continuous_planeWave2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.continuous_planeWave2D

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.isFiniteMeasure_volX' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.isFiniteMeasure_volX

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.memLp_planeWave2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.memLp_planeWave2D

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.integrable_lsSource2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.integrable_lsSource2D

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.lsSource2D_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.lsSource2D_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.memLp_lsSource2D_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.memLp_lsSource2D_of_bounded

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.lsOp2D_ae_eq_scatteredField2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.lsOp2D_ae_eq_scatteredField2D

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.tendsto_scatteredField2D_lsFarField2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.tendsto_scatteredField2D_lsFarField2D

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.scatteredField2D_eq_zero_of_lsFarField2D_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D.scatteredField2D_eq_zero_of_lsFarField2D_eq_zero

end MathlibExtTest.Analysis.Scattering.LippmannSchwingerFredholm2D
