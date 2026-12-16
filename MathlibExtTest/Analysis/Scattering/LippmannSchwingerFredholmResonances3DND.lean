/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND

/-!
# Axiom-Hygiene Tests for `LippmannSchwingerFredholmResonances3DND`

Verifies that every theorem of the Lippmann–Schwinger Fredholm resonance module (Track Z, rung Z4)
depends solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND

open MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.isUnit_one_sub_iff_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_one_sub_iff_injective

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.finiteDimensional_ker_one_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms finiteDimensional_ker_one_sub

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.isUnit_or_exists_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_or_exists_fixed

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.exists_starProjection_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_starProjection_split

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.differentiable_det' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiable_det

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.local_dichotomy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms local_dichotomy

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.eventually_isUnit_of_isUnit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eventually_isUnit_of_isUnit

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.analytic_fredholm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms analytic_fredholm

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.isCompactOperator_smulRight_innerSL' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isCompactOperator_smulRight_innerSL

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.isCompactOperator_finset_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isCompactOperator_finset_sum

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.isCompactOperator_of_sum_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isCompactOperator_of_sum_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.eLpNorm_two_rpow_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_two_rpow_eq

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.lintegral_eNorm_mul_le_sqrt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_eNorm_mul_le_sqrt

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.eNorm_kernelApply_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eNorm_kernelApply_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.lintegral_prod_eNorm_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_prod_eNorm_sq

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.ae_lintegral_section_lt_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_lintegral_section_lt_top

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.ae_integrable_section' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_integrable_section

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.memLp_kernelApply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_kernelApply

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.kernelApply_congr_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kernelApply_congr_right

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.hsApply_ae_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hsApply_ae_eq

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.norm_hsApply_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_hsApply_le

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.hsApply_add_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hsApply_add_right

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.hsApply_smul_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hsApply_smul_right

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.kernelApply_ae_congr_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kernelApply_ae_congr_left

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.hsApply_add_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hsApply_add_left

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.hsApply_smul_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hsApply_smul_left

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.hsOp_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hsOp_apply

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.norm_hsOp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_hsOp_le

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.eLpNorm_conj_section' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_conj_section

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.ae_memLp_conj_section' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_memLp_conj_section

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.kernelApply_eq_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kernelApply_eq_inner

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.eNorm_kernelSection_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eNorm_kernelSection_sq

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.sum_norm_sq_hsOp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_norm_sq_hsOp_le

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.isCompactOperator_hsOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isCompactOperator_hsOp

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.continuous_lsPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_lsPhase

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.continuous_lsPhaseDeriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_lsPhaseDeriv

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.norm_exp_I_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_exp_I_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.norm_lsPhase_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_lsPhase_le

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.norm_lsPhaseDeriv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_lsPhaseDeriv_le

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.lsPhase_taylor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lsPhase_taylor

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.norm_lsPhase_taylor_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_lsPhase_taylor_le

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.ae_mem_prod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_mem_prod

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.ae_norm_le_norm_LInfR3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_norm_le_norm_LInfR3

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.ae_prod_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_prod_norm_le

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.memLp_green0_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_green0_sub

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.aestronglyMeasurable_coulombBase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aestronglyMeasurable_coulombBase

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.memLp_coulombBase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_coulombBase

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.memLp_radialKernelFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_radialKernelFun

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.norm_le_of_ae_eq_radial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_of_ae_eq_radial

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.norm_lsKernel_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_lsKernel_le

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.lsKernel_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lsKernel_zero

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.norm_lsKernel_taylor_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_lsKernel_taylor_le

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.hasDerivAt_lsKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_lsKernel

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.differentiable_lsKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiable_lsKernel

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.radialKernelFun_lsPhase_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radialKernelFun_lsPhase_eq

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.lsOp_ae_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lsOp_ae_eq

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.isCompactOperator_lsOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isCompactOperator_lsOp

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.lsOp_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lsOp_zero

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.norm_lsOp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_lsOp_le

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.differentiable_lsOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiable_lsOp

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.isUnit_one_sub_lsOp_iff_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_one_sub_lsOp_iff_injective

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.mem_lsResonanceSet_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_lsResonanceSet_iff

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.finiteDimensional_lsResonanceStates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms finiteDimensional_lsResonanceStates

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.not_mem_lsResonanceSet_of_small' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_mem_lsResonanceSet_of_small

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.eventually_not_mem_lsResonanceSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eventually_not_mem_lsResonanceSet

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.isClosed_lsResonanceSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isClosed_lsResonanceSet

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.discreteTopology_lsResonanceSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms discreteTopology_lsResonanceSet

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.finite_lsResonanceSet_inter_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms finite_lsResonanceSet_inter_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.countable_lsResonanceSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms countable_lsResonanceSet

/--
info: 'MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND.zero_not_mem_lsResonanceSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zero_not_mem_lsResonanceSet

end MathlibExtTest.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND
