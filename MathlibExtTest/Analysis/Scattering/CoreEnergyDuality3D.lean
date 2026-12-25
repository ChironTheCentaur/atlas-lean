/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CoreEnergyDuality3D

/-! Axiom checks for `CoreEnergyDuality3D` (AH106a P4b). -/

open MathlibExt.Analysis.Scattering.CoreEnergyDuality3D

/-- info: 'MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.isOpen_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.isOpen_core

/-- info: 'MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.gradVec_eq_zero_of_eventuallyEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.gradVec_eq_zero_of_eventuallyEq

/-- info: 'MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.eventuallyEq_zero_of_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.eventuallyEq_zero_of_core

/-- info: 'MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.layerSupported_embH1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.layerSupported_embH1

/-- info: 'MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.layerSupported_h1MulSmooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.layerSupported_h1MulSmooth

/-- info: 'MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.h1MulSmooth_inv_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.h1MulSmooth_inv_mul

/-- info: 'MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.h1GradLp_apply_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.h1GradLp_apply_ae

/-- info: 'MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.coreGrad_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.coreGrad_ae

/-- info: 'MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.inner_coreGrad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.inner_coreGrad

/-- info: 'MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.inner_coreGrad_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.inner_coreGrad_self

/-- info: 'MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.inner_coreGrad_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.inner_coreGrad_eq_zero

/-- info: 'MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.norm_coreGrad_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.norm_coreGrad_sq

/-- info: 'MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.dualBilinCLM_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.dualBilinCLM_apply

/-- info: 'MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.dualRhs_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.dualRhs_apply

/-- info: 'MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.exists_dual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.exists_dual

/-- info: 'MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.harmOffCore_mul_dual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.harmOffCore_mul_dual

/-- info: 'MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.sqrt_coreEnergy_le_of_pairing_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.sqrt_coreEnergy_le_of_pairing_bound

/-- info: 'MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.contDiff_affineFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.contDiff_affineFun

/-- info: 'MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.gradVec_affineFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.gradVec_affineFun

/-- info: 'MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.faceL1_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.faceL1_nonneg

/-- info: 'MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.integrableOn_face' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.integrableOn_face

/-- info: 'MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.faceL1_mul_coord_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.faceL1_mul_coord_le

/-- info: 'MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.h1c_add_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.h1c_add_ae

/-- info: 'MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.h1c_smul_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.h1c_smul_ae

/-- info: 'MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.gradVec_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.gradVec_four

/-- info: 'MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.bilin_one_embH1_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.bilin_one_embH1_four

/-- info: 'MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.contDiff_sepTest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.contDiff_sepTest

/-- info: 'MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.abs_pairing_sepTest_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.abs_pairing_sepTest_le

/-- info: 'MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.abs_pairing_affine_sep_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.abs_pairing_affine_sep_le

/-- info: 'MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.h1MulSmooth_embH1_layer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.h1MulSmooth_embH1_layer

/-- info: 'MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.supNorm3_faceIso_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.supNorm3_faceIso_symm

/-- info: 'MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.affineFun_faceIso_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.affineFun_faceIso_symm

/-- info: 'MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.h1ValNormSq_pullbackH1Face' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.h1ValNormSq_pullbackH1Face

/-- info: 'MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.norm_h1ValLp_pullbackH1Face' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.norm_h1ValLp_pullbackH1Face

/-- info: 'MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.supNorm3_single' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.supNorm3_single

/-- info: 'MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.abs_affine_face_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.abs_affine_face_le

/-- info: 'MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.sqrt_coreEnergy_le_face' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.sqrt_coreEnergy_le_face

/-- info: 'MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.coreEnergy_le_face' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.coreEnergy_le_face

/-- info: 'MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.abs_remainder_le_L1_faces' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CoreEnergyDuality3D.abs_remainder_le_L1_faces
