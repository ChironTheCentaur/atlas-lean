/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon

/-!
# Elementary 2D forward/Mandache constants and 3D zero-existential Mandache: axioms
-/

@[expose] public section

set_option autoImplicit false

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemOpSqConst2D_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemOpSqConst2D_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.opSqConst_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.opSqConst_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemFwdConst2D_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemFwdConst2D_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.fwdConst_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.fwdConst_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.norm_ffData_sub_le_elemFwd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.norm_ffData_sub_le_elemFwd

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.norm_ffData2D_sub_le_elemFwd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.norm_ffData2D_sub_le_elemFwd

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemFwdSup2D_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemFwdSup2D_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemNetStep2D_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemNetStep2D_pos

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemNetH2D_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemNetH2D_pos

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemNet_err_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemNet_err_le

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemFwdSup2D_mul_step_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemFwdSup2D_mul_step_le

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.isLipc_elemRecon2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.isLipc_elemRecon2D

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.isLipc_elemRecon2DArcs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.isLipc_elemRecon2DArcs

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.exists_elemNetCand2D_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.exists_elemNetCand2D_fits

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.integral_norm_sq_elemRecon2D_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.integral_norm_sq_elemRecon2D_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.integral_norm_sq_elemRecon2DArcs_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.integral_norm_sq_elemRecon2DArcs_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.norm_contrastLp_elemRecon2D_sub_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.norm_contrastLp_elemRecon2D_sub_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.norm_contrastLp_elemRecon2DArcs_sub_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.norm_contrastLp_elemRecon2DArcs_sub_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemClassTail2D_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemClassTail2D_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemClassCoef2D_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemClassCoef2D_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.classTail_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.classTail_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.classCoef_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.classCoef_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemCoverC0_2D_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemCoverC0_2D_pos

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemCoverC3_2D_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemCoverC3_2D_pos

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemMandacheC4_2D_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemMandacheC4_2D_pos

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemMandacheConst2D_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemMandacheConst2D_pos

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemMandacheNoise2D_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemMandacheNoise2D_pos

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.exists_partition_fwd_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.exists_partition_fwd_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.hcov_fwd_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.hcov_fwd_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.log_elemMandacheC4_div_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.log_elemMandacheC4_div_pos

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.fwd_log_minimax_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.fwd_log_minimax_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.mandache2D_log_lower_bound_elementary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.mandache2D_log_lower_bound_elementary

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.mandache2D_log_lower_bound_sq_elementary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.mandache2D_log_lower_bound_sq_elementary

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.mandache2D_arcs_log_lower_bound_elementary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.mandache2D_arcs_log_lower_bound_elementary

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.logType_sharp2D_full_elementary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.logType_sharp2D_full_elementary

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.logType_sharp2D_arcs_full_elementary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.logType_sharp2D_arcs_full_elementary

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.posPow_of_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.posPow_of_pos

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.posPow_of_nonpos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.posPow_of_nonpos

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.posPow_succ_eq_max_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.posPow_succ_eq_max_pow

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.continuous_posPow_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.continuous_posPow_succ

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.hasDerivAt_posPow_add_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.hasDerivAt_posPow_add_two

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.contDiff_posPow_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.contDiff_posPow_add

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.contDiff_posPow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.contDiff_posPow

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.contDiff_quad3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.contDiff_quad3D

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.hasFDerivAt_quad3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.hasFDerivAt_quad3D

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.fderiv_quad3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.fderiv_quad3D

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.norm_innerSL_R3_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.norm_innerSL_R3_le

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.norm_neg18_innerSL_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.norm_neg18_innerSL_le

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.norm_iteratedFDeriv_quad3D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.norm_iteratedFDeriv_quad3D_le

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.norm_iteratedFDeriv_quad3D_pow_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.norm_iteratedFDeriv_quad3D_pow_le

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.one_le_elemBumpConst3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.one_le_elemBumpConst3D

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.contDiff_elemPolyBump3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.contDiff_elemPolyBump3D

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemPolyBump3D_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemPolyBump3D_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemPolyBump3D_ge_on_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemPolyBump3D_ge_on_inner

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.norm_lt_of_elemPolyBump3D_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.norm_lt_of_elemPolyBump3D_ne

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.iteratedFDeriv_elemPolyBump3D_eq_zero_of_gt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.iteratedFDeriv_elemPolyBump3D_eq_zero_of_gt

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.norm_iteratedFDeriv_elemPolyBump3D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.norm_iteratedFDeriv_elemPolyBump3D_le

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemGridBump_ge_on_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemGridBump_ge_on_inner

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.norm_sub_lt_of_elemGridBump_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.norm_sub_lt_of_elemGridBump_ne

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.tsupport_elemGridBump_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.tsupport_elemGridBump_subset

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemGridBump_eq_zero_of_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemGridBump_eq_zero_of_ne

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.contDiff_elemGridBump' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.contDiff_elemGridBump

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.norm_iteratedFDeriv_elemGridBump_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.norm_iteratedFDeriv_elemGridBump_le

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.contDiff_elemPktFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.contDiff_elemPktFun

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemPktFun_eq_of_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemPktFun_eq_of_mem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.norm_iteratedFDeriv_elemPktFun_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.norm_iteratedFDeriv_elemPktFun_le

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.norm_lt_of_elemPktFun_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.norm_lt_of_elemPktFun_ne

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.memLp_elemPktFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.memLp_elemPktFun

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemPktL_mem_smoothClass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemPktL_mem_smoothClass

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.volume_real_closedBall_one_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.volume_real_closedBall_one_eq

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemPktSepConst3D_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemPktSepConst3D_pos

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.sqrt_elemPktSepSq3D_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.sqrt_elemPktSepSq3D_mul

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemPktSepSq3D_mul_hamming_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemPktSepSq3D_mul_hamming_le

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.exists_smoothClass_packing_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.exists_smoothClass_packing_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemMandacheTotalOp3D_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemMandacheTotalOp3D_pos

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.totalOpBound_le_elemMandache' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.totalOpBound_le_elemMandache

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.coeffBound_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.coeffBound_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.tailConst_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.tailConst_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemCoeffBound3D_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemCoeffBound3D_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemTailConst3D_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemTailConst3D_pos

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemFFCoverConst3D_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemFFCoverConst3D_pos

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemNlNoiseThreshold3D_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemNlNoiseThreshold3D_pos

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemNlLogConst3D_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.elemNlLogConst3D_pos

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.exists_farFieldMap_partition_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.exists_farFieldMap_partition_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.farFieldMapL2_entropy_hyps_closed_form' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.farFieldMapL2_entropy_hyps_closed_form

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.nonlinear_mandache_log_lower_bound_3D_closed_form' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.nonlinear_mandache_log_lower_bound_3D_closed_form

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.nonlinear_no_holder_from_directions_3D_closed_form' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.nonlinear_no_holder_from_directions_3D_closed_form

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.nonlinear_no_holder_reconstruction_3D_closed_form' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon.nonlinear_no_holder_reconstruction_3D_closed_form
