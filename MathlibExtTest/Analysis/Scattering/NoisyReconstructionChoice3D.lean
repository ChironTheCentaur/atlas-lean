/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D`

Axiom hygiene checks: every theorem of the module depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.NoisyReconstructionChoice3D

open MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D


/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D.mul_exp_le_abs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mul_exp_le_abs

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D.expQ_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expQ_const

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D.expQ_exp_affine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expQ_exp_affine

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D.expQ_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expQ_add

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D.expQ_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expQ_mul

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D.expQ_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expQ_mono

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D.expQ_tendsto_mul_exp_neg_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expQ_tendsto_mul_exp_neg_sq

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D.sq_le_exp_two_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_le_exp_two_mul

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D.reconErrBound_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms reconErrBound_mono

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D.invConst_nonneg_of_lt_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invConst_nonneg_of_lt_one

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D.norm_dataRecon_sub_fourier_le_omegaSX' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_dataRecon_sub_fourier_le_omegaSX

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D.one_le_choiceT₀' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms one_le_choiceT₀

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D.norm_dataRecon_sub_fourier_le_omega' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_dataRecon_sub_fourier_le_omega

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D.reconErrBound_le_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms reconErrBound_le_split

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D.tailRate_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tailRate_pos

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D.omegaSX_le_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms omegaSX_le_split

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D.omegaSX_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms omegaSX_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D.expQ_exp_im_cgoVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expQ_exp_im_cgoVec

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D.expQ_e1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expQ_e1

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D.expQ_e2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expQ_e2

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D.expQ_invConst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expQ_invConst

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D.expQ_kerMassS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expQ_kerMassS

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D.expQ_trueHConst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expQ_trueHConst

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D.expQ_faceMassS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expQ_faceMassS

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D.expQ_faceTailPre' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expQ_faceTailPre

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D.expQ_noiseCoeff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expQ_noiseCoeff

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D.expQ_tailCoeff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expQ_tailCoeff

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D.tendsto_sq_sub_cube_div_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_sq_sub_cube_div_log

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D.choiceT_pow_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms choiceT_pow_three

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D.tendsto_choiceT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_choiceT

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D.uniformCut_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms uniformCut_ge

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D.noiseC_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noiseC_pos

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D.pairErrBound_le_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pairErrBound_le_exp

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D.noiseErr_choice_mul_exp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noiseErr_choice_mul_exp_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D.tendsto_noiseErr_choice_mul_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_noiseErr_choice_mul_exp

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D.tendsto_omega' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_omega

end MathlibExtTest.Analysis.Scattering.NoisyReconstructionChoice3D
