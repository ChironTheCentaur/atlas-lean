/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnknownLayerTinyPatchLogStability3D

/-! Axiom checks for `UnknownLayerTinyPatchLogStability3D` (AH106a, fourth rung). -/

open MathlibExt.Analysis.Scattering.UnknownLayerTinyPatchLogStability3D

/-- info: 'MathlibExt.Analysis.Scattering.UnknownLayerTinyPatchLogStability3D.integrableOn_box_of_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integrableOn_box_of_continuous

/-- info: 'MathlibExt.Analysis.Scattering.UnknownLayerTinyPatchLogStability3D.integral_box_le_affine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integral_box_le_affine

/-- info: 'MathlibExt.Analysis.Scattering.UnknownLayerTinyPatchLogStability3D.sum_sq_eq_norm_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sum_sq_eq_norm_sq

/-- info: 'MathlibExt.Analysis.Scattering.UnknownLayerTinyPatchLogStability3D.sum_gradVec_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sum_gradVec_sq

/-- info: 'MathlibExt.Analysis.Scattering.UnknownLayerTinyPatchLogStability3D.norm_fderiv_green' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_fderiv_green

/-- info: 'MathlibExt.Analysis.Scattering.UnknownLayerTinyPatchLogStability3D.exists_concentrating' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_concentrating

/-- info: 'MathlibExt.Analysis.Scattering.UnknownLayerTinyPatchLogStability3D.memLp_weakGrad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms memLp_weakGrad

/-- info: 'MathlibExt.Analysis.Scattering.UnknownLayerTinyPatchLogStability3D.embH1_succ_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms embH1_succ_ae

/-- info: 'MathlibExt.Analysis.Scattering.UnknownLayerTinyPatchLogStability3D.dotProduct_isoMat3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dotProduct_isoMat3

/-- info: 'MathlibExt.Analysis.Scattering.UnknownLayerTinyPatchLogStability3D.correction_energy_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms correction_energy_le

/-- info: 'MathlibExt.Analysis.Scattering.UnknownLayerTinyPatchLogStability3D.oscillation_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms oscillation_le

/-- info: 'MathlibExt.Analysis.Scattering.UnknownLayerTinyPatchLogStability3D.pairing_concentrating' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pairing_concentrating

/-- info: 'MathlibExt.Analysis.Scattering.UnknownLayerTinyPatchLogStability3D.localDtNClose_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms localDtNClose_mono

/-- info: 'MathlibExt.Analysis.Scattering.UnknownLayerTinyPatchLogStability3D.abs_sub_le_of_face_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms abs_sub_le_of_face_point

/-- info: 'MathlibExt.Analysis.Scattering.UnknownLayerTinyPatchLogStability3D.boundary_value_abs_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms boundary_value_abs_sub_le

/-- info: 'MathlibExt.Analysis.Scattering.UnknownLayerTinyPatchLogStability3D.AprioriClass.toUnknownLayer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms AprioriClass.toUnknownLayer

/-- info: 'MathlibExt.Analysis.Scattering.UnknownLayerTinyPatchLogStability3D.liouvillePotentialReal_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms liouvillePotentialReal_div

/-- info: 'MathlibExt.Analysis.Scattering.UnknownLayerTinyPatchLogStability3D.eq_layer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms eq_layer

/-- info: 'MathlibExt.Analysis.Scattering.UnknownLayerTinyPatchLogStability3D.UnknownLayerClass.div_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms UnknownLayerClass.div_mem

/-- info: 'MathlibExt.Analysis.Scattering.UnknownLayerTinyPatchLogStability3D.h1AnisoBilin_isoMat3_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms h1AnisoBilin_isoMat3_div

/-- info: 'MathlibExt.Analysis.Scattering.UnknownLayerTinyPatchLogStability3D.weakAnisoDtNPairing_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms weakAnisoDtNPairing_div

/-- info: 'MathlibExt.Analysis.Scattering.UnknownLayerTinyPatchLogStability3D.abs_pairing_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms abs_pairing_le

/-- info: 'MathlibExt.Analysis.Scattering.UnknownLayerTinyPatchLogStability3D.le_mul_log_rpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms le_mul_log_rpow

/-- info: 'MathlibExt.Analysis.Scattering.UnknownLayerTinyPatchLogStability3D.localDtNClose_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms localDtNClose_div

/-- info: 'MathlibExt.Analysis.Scattering.UnknownLayerTinyPatchLogStability3D.unknown_layer_log_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms unknown_layer_log_stability_3D

/-- info: 'MathlibExt.Analysis.Scattering.UnknownLayerTinyPatchLogStability3D.unknown_layer_eq_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms unknown_layer_eq_3D

/-- info: 'MathlibExt.Analysis.Scattering.UnknownLayerTinyPatchLogStability3D.unknownLayerClass_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms unknownLayerClass_const
