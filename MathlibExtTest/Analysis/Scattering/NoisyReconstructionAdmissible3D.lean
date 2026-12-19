/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NoisyReconstructionAdmissible3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.NoisyReconstructionAdmissible3D`

Axiom hygiene checks: every theorem of the module depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.NoisyReconstructionAdmissible3D

open MathlibExt.Analysis.Scattering.NoisyReconstructionAdmissible3D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionAdmissible3D.continuous_lift3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_lift3

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionAdmissible3D.continuous_faceVec_re' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_faceVec_re

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionAdmissible3D.continuous_faceVec_im' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_faceVec_im

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionAdmissible3D.continuous_quadWeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_quadWeight

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionAdmissible3D.measurable_dataSum_faceVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_dataSum_faceVec

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionAdmissible3D.measurable_noisyPair_faceVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_noisyPair_faceVec

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionAdmissible3D.cgoWaveConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoWaveConst_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionAdmissible3D.lt_of_threshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lt_of_threshold

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionAdmissible3D.norm_physTotalCLM_novikovSol_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_physTotalCLM_novikovSol_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionAdmissible3D.norm_hSol_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_hSol_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionAdmissible3D.sqrt_le_of_mem_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sqrt_le_of_mem_ball

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionAdmissible3D.exp_le_of_mem_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exp_le_of_mem_ball

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionAdmissible3D.trueHConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trueHConst_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionAdmissible3D.trueHBound_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trueHBound_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionAdmissible3D.norm_row_resid_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_row_resid_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionAdmissible3D.integrableOn_faceK_noisy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrableOn_faceK_noisy

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionAdmissible3D.norm_trueTail_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_trueTail_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionAdmissible3D.trueResid_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trueResid_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionAdmissible3D.noisyAdmissible_hSol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noisyAdmissible_hSol

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionAdmissible3D.norm_dataRecon_sub_fourier_le_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_dataRecon_sub_fourier_le_uncond

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionAdmissible3D.trueResid_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trueResid_zero

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionAdmissible3D.tendsto_dataReconBound_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_dataReconBound_uncond

end MathlibExtTest.Analysis.Scattering.NoisyReconstructionAdmissible3D
