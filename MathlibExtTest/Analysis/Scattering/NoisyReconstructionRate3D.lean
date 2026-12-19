/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NoisyReconstructionRate3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.NoisyReconstructionRate3D`

Axiom hygiene checks: every theorem of the module depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.NoisyReconstructionRate3D

open MathlibExt.Analysis.Scattering.NoisyReconstructionRate3D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionRate3D.norm_faceK_mul_exp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_faceK_mul_exp_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionRate3D.faceMass_le_faceMassBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faceMass_le_faceMassBound

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionRate3D.faceMassBound_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faceMassBound_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionRate3D.physTotalBound_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physTotalBound_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionRate3D.norm_physTotalCLM_le_explicit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_physTotalCLM_le_explicit

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionRate3D.norm_truncTransfer_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_truncTransfer_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionRate3D.invConst_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invConst_mono

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionRate3D.faddeevQ_le_faddeevQM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faddeevQ_le_faddeevQM

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionRate3D.faddeevQM_lt_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faddeevQM_lt_one

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionRate3D.norm_cgoTransform_sub_le_of_truncHEquation_explicit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cgoTransform_sub_le_of_truncHEquation_explicit

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionRate3D.pairErrBound_mono_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pairErrBound_mono_const

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionRate3D.noiseErr_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noiseErr_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionRate3D.norm_noisyPair_sub_le_noiseErr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_noisyPair_sub_le_noiseErr

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionRate3D.exactRate_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exactRate_mono

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionRate3D.norm_truncValue_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_truncValue_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionRate3D.integrableOn_faceK_cwPair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrableOn_faceK_cwPair

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionRate3D.norm_sub_inv_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_inv_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionRate3D.norm_dataRecon_sub_fourier_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_dataRecon_sub_fourier_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionRate3D.tendsto_noiseErr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_noiseErr

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionRate3D.le_dirBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms le_dirBound

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionRate3D.reconErrBound_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms reconErrBound_zero

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionRate3D.tendsto_reconErrBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_reconErrBound

/--
info: 'MathlibExt.Analysis.Scattering.NoisyReconstructionRate3D.tendsto_dataReconBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_dataReconBound

end MathlibExtTest.Analysis.Scattering.NoisyReconstructionRate3D
