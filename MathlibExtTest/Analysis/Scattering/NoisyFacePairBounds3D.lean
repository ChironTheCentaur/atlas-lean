/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D`

Axiom hygiene checks: every theorem of the module depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.NoisyFacePairBounds3D

open MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.cgoSize_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoSize_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.k_le_cgoSize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms k_le_cgoSize

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.norm_im_le_cgoSize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_im_le_cgoSize

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.cgoSize_negVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoSize_negVec

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.sq_rate0_im_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_rate0_im_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.norm_faceVec_re_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_faceVec_re_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.norm_faceVec_im' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_faceVec_im

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.sqrt_rate_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sqrt_rate_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.cgoSize_faceVec_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoSize_faceVec_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.cgoSize_negVec_faceVec_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoSize_negVec_faceVec_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.cgoAlpha_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoAlpha_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.cgoBeta_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoBeta_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.cgoSize_frame_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoSize_frame_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.cgoSize_cgoVec2_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoSize_cgoVec2_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.cgoSize_cgoVec1Neg_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoSize_cgoVec1Neg_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.cgoSize_faceVec_le_dirBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoSize_faceVec_le_dirBound

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.cgoSize_negVec_faceVec_le_dirBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoSize_negVec_faceVec_le_dirBound

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.cgoSize_cgoVec2_le_dirBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoSize_cgoVec2_le_dirBound

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.cgoSize_cgoVec1Neg_le_dirBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoSize_cgoVec1Neg_le_dirBound

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.qErrBound_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms qErrBound_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.qErrBound_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms qErrBound_mono

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.qErr_le_qErrBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms qErr_le_qErrBound

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.pow_div_factorial_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pow_div_factorial_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.pow_le_exp_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pow_le_exp_neg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.qErrBound_le_exp_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms qErrBound_le_exp_neg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.tendsto_qErrBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_qErrBound

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.exactPairErr_le_pairErrBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exactPairErr_le_pairErrBound

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.tendsto_pairErrBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_pairErrBound

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.qMass_le_of_cgoSize_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms qMass_le_of_cgoSize_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.log_div_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms log_div_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.one_le_uniformExp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms one_le_uniformExp

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.qMass_mul_qMass_uniformCut_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms qMass_mul_qMass_uniformCut_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.tendsto_uniformCut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_uniformCut

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.norm_noisyPair_uniformCut_sub_cwPair_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_noisyPair_uniformCut_sub_cwPair_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.tendsto_uniformPairBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_uniformPairBound

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.noisy_dataB_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noisy_dataB_uniform

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.noisy_dataA₀_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noisy_dataA₀_uniform

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.noisy_faceP_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noisy_faceP_uniform

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.noisy_P₀_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noisy_P₀_uniform

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.norm_cwPair_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cwPair_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.norm_cwPair_faceVec_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cwPair_faceVec_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.continuous_cwPair_faceVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_cwPair_faceVec

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.norm_mul_le_decay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_mul_le_decay

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.decay_le_tail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms decay_le_tail

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.norm_integral_sub_setIntegral_closedBall_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_integral_sub_setIntegral_closedBall_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.faceDecayA_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faceDecayA_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.faceDecayB_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faceDecayB_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.norm_faceDensity_le_decay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_faceDensity_le_decay

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.norm_faceIntegral_tail_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_faceIntegral_tail_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D.tendsto_faceTailBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_faceTailBound

end MathlibExtTest.Analysis.Scattering.NoisyFacePairBounds3D
