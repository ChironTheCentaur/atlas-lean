/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D`

Axiom hygiene checks: every theorem of the module depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.NoisyReconstructionChoiceFree3D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.norm_add_sq_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.norm_add_sq_eq

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.tikMat_mulVec_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.tikMat_mulVec_sub

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.tikMat_cross' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.tikMat_cross

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.tikJ_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.tikJ_add

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.tikJ_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.tikJ_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.tikMat_det_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.tikMat_det_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.tikMat_mulVec_tikSol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.tikMat_mulVec_tikSol

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.tikJ_tikSol_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.tikJ_tikSol_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.integral_mul_comp_cellOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.integral_mul_comp_cellOf

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.measurable_comp_cellOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.measurable_comp_cellOf

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.cellMass_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.cellMass_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.setIntegral_faceWeight_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.setIntegral_faceWeight_comp

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.sum_cellMass_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.sum_cellMass_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.measurable_sqIdx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.measurable_sqIdx

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.measurableSet_sqCell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.measurableSet_sqCell

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.abs_sub_sqMid_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.abs_sub_sqMid_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.abs_apply_le_of_mem_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.abs_apply_le_of_mem_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.dist_sqPt_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.dist_sqPt_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.norm_sqCenter_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.norm_sqCenter_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.sqCenter_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.sqCenter_mem

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.dist_radial_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.dist_radial_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.dist_sqCenter_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.dist_sqCenter_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.gridL_mulVec_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.gridL_mulVec_sub

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.noisyAdmissibleL2_embedGrid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.noisyAdmissibleL2_embedGrid

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.sum_mul_le_of_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.sum_mul_le_of_div

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.gridSol_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.gridSol_bounds

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.norm_truncValue_sub_fourier_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.norm_truncValue_sub_fourier_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.reconErrBound_scale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.reconErrBound_scale

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.norm_discRes_sample_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.norm_discRes_sample_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.exists_uniform_modulus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.exists_uniform_modulus

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.exists_bound_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.exists_bound_family

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.reconErrBound_le_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.reconErrBound_le_of_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.continuous_wavePair_negFaceVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.continuous_wavePair_negFaceVec

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.integrableOn_noisyB_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.integrableOn_noisyB_mul

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.integrableOn_noisyFaceP_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.integrableOn_noisyFaceP_mul

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.norm_hSol_resid_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.norm_hSol_resid_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.gridSol_bounds_of_sample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.gridSol_bounds_of_sample

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.noiseErr_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.noiseErr_pos

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.noiseErr_mul_le_trueResid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.noiseErr_mul_le_trueResid

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.norm_hSol_le_trueHBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.norm_hSol_le_trueHBound

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.noisy_osc_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.noisy_osc_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.norm_dataReconChoiceFree_sub_fourier_le_of_osc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.norm_dataReconChoiceFree_sub_fourier_le_of_osc

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.exists_norm_dataReconChoiceFree_sub_fourier_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.exists_norm_dataReconChoiceFree_sub_fourier_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.reconErrBound_le_omegaSX' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.reconErrBound_le_omegaSX

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.tendsto_dataReconChoiceFree_sub_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D.tendsto_dataReconChoiceFree_sub_fourier

end MathlibExtTest.Analysis.Scattering.NoisyReconstructionChoiceFree3D
