/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D`

Axiom hygiene checks: every theorem of the module depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.NonlinearMandacheOptimality3D

open MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.real_exp_sub_sum_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms real_exp_sub_sum_le

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.norm_exp_sub_sum_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_exp_sub_sum_le

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.norm_sum_exp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sum_exp_le

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.pow_div_factorial_le_exp_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pow_div_factorial_le_exp_mul

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.card_mIdx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms card_mIdx

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.norm_mono_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_mono_le_one

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.continuous_basisFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_basisFun

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.norm_coord_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_coord_le

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.norm_basisFun_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_basisFun_le

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.planeWaveFun_eq_prod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeWaveFun_eq_prod

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.truncWaveFun_eq_prod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms truncWaveFun_eq_prod

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.norm_prod_three_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_prod_three_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.taylorErr_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms taylorErr_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.norm_planeWaveFun_sub_trunc_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_planeWaveFun_sub_trunc_le

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.memLp_basisFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_basisFun

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.norm_basisL2_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_basisL2_le

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.coeFn_sum_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coeFn_sum_smul

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.norm_planeWaveL2_sub_truncL2_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_planeWaveL2_sub_truncL2_le

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.taylorConst_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms taylorConst_pos

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.ballVol_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ballVol_pos

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.tailConst_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tailConst_pos

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.taylorErr_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms taylorErr_le

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.taylorErr_le_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms taylorErr_le_const

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.norm_pairCLM_physTotal_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_pairCLM_physTotal_le

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.norm_ffCoeff_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_ffCoeff_le

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.sum_ffCoeff_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_ffCoeff_eq

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.norm_pair_sub_pair_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_pair_sub_pair_le

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.expTail_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expTail_le

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.norm_farFieldData_sub_sum_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_farFieldData_sub_sum_le

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.memℓp_farFieldFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memℓp_farFieldFun

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.farFieldMap_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldMap_apply

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.norm_farFieldData_sub_le_dist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_farFieldData_sub_le_dist

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.dist_farFieldMap_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dist_farFieldMap_le

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.dist_farFieldMap_le_coeff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dist_farFieldMap_le_coeff

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.exists_farFieldMap_partition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_farFieldMap_partition

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.smoothClass_subset_passiveBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms smoothClass_subset_passiveBall

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.contDiff_baseBump' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_baseBump

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.exists_baseBump_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_baseBump_bound

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.one_le_bumpConst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms one_le_bumpConst

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.norm_iteratedFDeriv_baseBump_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_iteratedFDeriv_baseBump_le

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.gridStep_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gridStep_pos

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.gridStep_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gridStep_le_one

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.gridStep_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gridStep_mul

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.gridPt_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gridPt_apply

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.norm_gridPt_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_gridPt_le

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.le_norm_gridPt_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms le_norm_gridPt_sub

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.gridBump_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gridBump_eq_one

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.norm_sub_lt_of_gridBump_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_lt_of_gridBump_ne

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.tsupport_gridBump_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tsupport_gridBump_subset

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.not_mem_closedBall_of_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_mem_closedBall_of_ne

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.gridBump_eq_zero_of_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gridBump_eq_zero_of_ne

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.contDiff_gridBump' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_gridBump

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.norm_iteratedFDeriv_gridBump_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_iteratedFDeriv_gridBump_le

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.contDiff_pktFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_pktFun

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.pktFun_eq_of_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pktFun_eq_of_mem

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.abs_bitSign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_bitSign

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.norm_iteratedFDeriv_pktFun_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_iteratedFDeriv_pktFun_le

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.norm_lt_of_pktFun_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_lt_of_pktFun_ne

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.memLp_pktFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_pktFun

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.pktL_mem_smoothClass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pktL_mem_smoothClass

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.toL2_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms toL2_ae

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.toL2_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms toL2_injective

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.norm_sq_L2X' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sq_L2X

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.bitSign_sub_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bitSign_sub_sq

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.volume_real_closedBall_R3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_real_closedBall_R3

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.volume_real_closedBall_one_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_real_closedBall_one_pos

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.pktSepSq_mul_hamming_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pktSepSq_mul_hamming_le

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.hasDiamPartition_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDiamPartition_image

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.farFieldMapL2_toL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldMapL2_toL2

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.pktSepConst_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pktSepConst_pos

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.sqrt_pktSepSq_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sqrt_pktSepSq_mul

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.exists_smoothClass_packing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_smoothClass_packing

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.exp_le_two_pow_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exp_le_two_pow_div

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.ffCoverConst_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ffCoverConst_pos

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.farFieldMapL2_entropy_hyps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldMapL2_entropy_hyps

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.nonlinear_mandache_log_lower_bound_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonlinear_mandache_log_lower_bound_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.nonlinear_no_holder_from_directions_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonlinear_no_holder_from_directions_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D.nonlinear_no_holder_reconstruction_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonlinear_no_holder_reconstruction_3D

end MathlibExtTest.Analysis.Scattering.NonlinearMandacheOptimality3D
