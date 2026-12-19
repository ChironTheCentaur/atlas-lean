/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NoisyFaceConstantsExplicit3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.NoisyFaceConstantsExplicit3D`

Axiom hygiene checks: every theorem of the module depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.NoisyFaceConstantsExplicit3D

open MathlibExt.Analysis.Scattering.NoisyFaceConstantsExplicit3D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFaceConstantsExplicit3D.kernelZ_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kernelZ_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFaceConstantsExplicit3D.norm_faddeevKernelTorus_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_faddeevKernelTorus_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFaceConstantsExplicit3D.integral_norm_le_norm_L2Torus3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_norm_le_norm_L2Torus3

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFaceConstantsExplicit3D.integral_norm_faddeevKernelR_ball_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_norm_faddeevKernelR_ball_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFaceConstantsExplicit3D.inv_kernelDelta_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inv_kernelDelta_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFaceConstantsExplicit3D.kernelDeltaInvBound_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kernelDeltaInvBound_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFaceConstantsExplicit3D.kerMass_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kerMass_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFaceConstantsExplicit3D.le_norm_of_mem_facePiece' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms le_norm_of_mem_facePiece

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFaceConstantsExplicit3D.integral_facePiece_norm_novKer_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_facePiece_norm_novKer_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFaceConstantsExplicit3D.eq_zero_of_tsupport_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_tsupport_subset

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFaceConstantsExplicit3D.faceDecayA_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faceDecayA_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFaceConstantsExplicit3D.faceDecayB_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faceDecayB_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFaceConstantsExplicit3D.kerMassS_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kerMassS_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFaceConstantsExplicit3D.kerMass_cgoVec2_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kerMass_cgoVec2_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFaceConstantsExplicit3D.integral_helmholtzBoundRadial_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_helmholtzBoundRadial_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFaceConstantsExplicit3D.faceMassBound_le_faceMassS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faceMassBound_le_faceMassS

/--
info: 'MathlibExt.Analysis.Scattering.NoisyFaceConstantsExplicit3D.faceTail_le_faceTailS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faceTail_le_faceTailS

end MathlibExtTest.Analysis.Scattering.NoisyFaceConstantsExplicit3D
