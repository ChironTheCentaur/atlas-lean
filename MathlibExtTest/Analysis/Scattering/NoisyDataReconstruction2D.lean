/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

public import MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D

/-!
# 2D data-only noisy reconstruction: API checks

Every declaration of `NoisyDataReconstruction2D` uses only the standard axioms.
-/

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.LipR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.LipR

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.lipR_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.lipR_const

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.LipR.min' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.LipR.min

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.LipR.max' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.LipR.max

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.LipR.neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.LipR.neg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.LipR.const_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.LipR.const_add

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.LipR.const_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.LipR.const_mul

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.lipR_norm_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.lipR_norm_sub

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.lipR_re_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.lipR_re_comp

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.lipR_im_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.lipR_im_comp

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.lipschitzWith_mk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.lipschitzWith_mk

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.mcMin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.mcMin

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.mcMin_nil' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.mcMin_nil

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.mcMin_cons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.mcMin_cons

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.lipR_mcMin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.lipR_mcMin

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.mcMin_le_of_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.mcMin_le_of_mem

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.le_mcMin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.le_mcMin

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.abs_clampS_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.abs_clampS_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.abs_clampP_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.abs_clampP_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.gridPt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.gridPt

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.toPts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.toPts

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.capM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.capM

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.candRe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.candRe

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.candIm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.candIm

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.candidate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.candidate

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.candOfNat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.candOfNat

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.candOfNat_encode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.candOfNat_encode

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.capM_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.capM_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.capM_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.capM_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.capM_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.capM_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.lipR_capM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.lipR_capM

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.lipR_candRe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.lipR_candRe

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.lipR_candIm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.lipR_candIm

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.abs_candRe_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.abs_candRe_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.candIm_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.candIm_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.candIm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.candIm_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.candidate_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.candidate_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.norm_candidate_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.norm_candidate_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.candidate_im_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.candidate_im_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.lipschitzWith_candidate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.lipschitzWith_candidate

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.isLipc_candidate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.isLipc_candidate

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.norm_le_of_isLipc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.norm_le_of_isLipc

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.sampleList' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.sampleList

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.mem_toPts_sampleList' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.mem_toPts_sampleList

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.exists_mem_toPts_sampleList' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.exists_mem_toPts_sampleList

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.abs_mcMin_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.abs_mcMin_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.exists_code_norm_candidate_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.exists_code_norm_candidate_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.lsKernel2D_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.lsKernel2D_sub

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.lsOp2D_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.lsOp2D_sub

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.norm_sq_eq_toReal_lintegral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.norm_sq_eq_toReal_lintegral

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.opSqConst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.opSqConst

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.opSqConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.opSqConst_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.norm_lsOp2D_le_sqrt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.norm_lsOp2D_le_sqrt

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.norm_obsVec_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.norm_obsVec_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.fwdConst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.fwdConst

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.fwdConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.fwdConst_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.norm_ffData_sub_le_fwd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.norm_ffData_sub_le_fwd

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.norm_contrastLp_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.norm_contrastLp_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.norm_ffData2D_sub_le_fwd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.norm_ffData2D_sub_le_fwd

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.isLipc_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.isLipc_zero

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.isLipc_candOfNat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.isLipc_candOfNat

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.lipschitzWith_candOfNat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.lipschitzWith_candOfNat

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.norm_candOfNat_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.norm_candOfNat_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.candOfNat_im_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.candOfNat_im_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.fwdSup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.fwdSup

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.netStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.netStep

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.netH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.netH

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.FitsAll' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.FitsAll

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.FitsArcs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.FitsArcs

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.netCand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.netCand

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.recon2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.recon2D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.recon2DArcs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.recon2DArcs

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.fwdSup_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.fwdSup_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.netStep_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.netStep_pos

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.netH_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.netH_pos

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.net_err_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.net_err_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.fwdSup_mul_netStep_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.fwdSup_mul_netStep_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.exists_netCand_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.exists_netCand_fits

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.recon2D_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.recon2D_spec

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.recon2DArcs_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.recon2DArcs_spec

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.integral_norm_sq_recon2D_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.integral_norm_sq_recon2D_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.integral_norm_sq_recon2DArcs_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.integral_norm_sq_recon2DArcs_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.tendsto_reconRate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.tendsto_reconRate

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.norm_contrastLp_sub_sq_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D.norm_contrastLp_sub_sq_eq
