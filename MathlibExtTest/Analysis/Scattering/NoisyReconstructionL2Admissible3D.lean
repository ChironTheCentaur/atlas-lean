/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NoisyReconstructionL2Admissible3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.NoisyReconstructionL2Admissible3D`

Axiom hygiene checks: every theorem of the module depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.NoisyReconstructionL2Admissible3D

open MathlibExt.Analysis.Scattering.NoisyReconstructionL2Admissible3D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionL2Admissible3D.le_mul_of_forall_add_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms le_mul_of_forall_add_mul

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionL2Admissible3D.integral_mul_abs_le_of_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mul_abs_le_of_sq

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionL2Admissible3D.setIntegral_mul_abs_le_of_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setIntegral_mul_abs_le_of_sq

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionL2Admissible3D.setIntegral_mul_norm_le_of_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setIntegral_mul_norm_le_of_sq

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionL2Admissible3D.faceWeight_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faceWeight_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionL2Admissible3D.faceWeightMass_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faceWeightMass_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionL2Admissible3D.one_le_exp_two_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms one_le_exp_two_mul

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionL2Admissible3D.norm_le_faceWeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_faceWeight

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionL2Admissible3D.continuous_exp_two_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_exp_two_mul

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionL2Admissible3D.aestronglyMeasurable_faceWeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aestronglyMeasurable_faceWeight

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionL2Admissible3D.sum_faceWeightMass_faceK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_faceWeightMass_faceK

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionL2Admissible3D.integrable_faceWeight_faceK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_faceWeight_faceK

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionL2Admissible3D.norm_ofReal_kSq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_ofReal_kSq

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionL2Admissible3D.integrable_truncIntegrand_of_weighted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_truncIntegrand_of_weighted

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionL2Admissible3D.wavePair_truncTransfer_of_weighted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wavePair_truncTransfer_of_weighted

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionL2Admissible3D.norm_faceTerm_le_weight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_faceTerm_le_weight

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionL2Admissible3D.integrableOn_faceTerm_of_weighted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrableOn_faceTerm_of_weighted

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionL2Admissible3D.norm_setIntegral_faceTerm_le_weighted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_setIntegral_faceTerm_le_weighted

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionL2Admissible3D.inner_novikovDefect_truncTransfer_of_weighted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_novikovDefect_truncTransfer_of_weighted

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionL2Admissible3D.inner_novikovDefect_truncTransfer_split_of_weighted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_novikovDefect_truncTransfer_split_of_weighted

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionL2Admissible3D.norm_novikovDefect_truncTransfer_le_weighted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_novikovDefect_truncTransfer_le_weighted

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionL2Admissible3D.integrableOn_faceK_cwPair_of_weighted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrableOn_faceK_cwPair_of_weighted

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionL2Admissible3D.hSol_truncTransfer_of_weighted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hSol_truncTransfer_of_weighted

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionL2Admissible3D.hSol_truncTransfer_sub_of_truncHEquation_of_weighted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hSol_truncTransfer_sub_of_truncHEquation_of_weighted

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionL2Admissible3D.weighted_hSol_truncTransfer_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weighted_hSol_truncTransfer_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionL2Admissible3D.norm_truncTransfer_le_weighted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_truncTransfer_le_weighted

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionL2Admissible3D.norm_cgoTransform_sub_le_of_truncHEquation_L2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cgoTransform_sub_le_of_truncHEquation_L2

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionL2Admissible3D.noisyAdmissibleL2_of_noisyAdmissible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noisyAdmissibleL2_of_noisyAdmissible

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionL2Admissible3D.norm_truncValue_sub_le_weighted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_truncValue_sub_le_weighted

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionL2Admissible3D.norm_dataReconL2_sub_fourier_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_dataReconL2_sub_fourier_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionL2Admissible3D.noisyAdmissibleL2_hSol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noisyAdmissibleL2_hSol

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionL2Admissible3D.norm_dataReconL2_sub_fourier_le_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_dataReconL2_sub_fourier_le_uncond

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionL2Admissible3D.norm_dataReconL2_sub_fourier_le_omegaSX' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_dataReconL2_sub_fourier_le_omegaSX

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionL2Admissible3D.norm_dataReconL2_sub_fourier_le_omega' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_dataReconL2_sub_fourier_le_omega

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionL2Admissible3D.tendsto_dataReconL2_sub_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_dataReconL2_sub_fourier

end MathlibExtTest.Analysis.Scattering.NoisyReconstructionL2Admissible3D
