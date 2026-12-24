/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.AnyFaceTinyPatchLogStability3D

/-! Axiom checks for `AnyFaceTinyPatchLogStability3D` (AH106a, second rung). -/

open MathlibExt.Analysis.Scattering.AnyFaceTinyPatchLogStability3D

/-- info: 'MathlibExt.Analysis.Scattering.AnyFaceTinyPatchLogStability3D.faceSign_mul_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms faceSign_mul_self

/-- info: 'MathlibExt.Analysis.Scattering.AnyFaceTinyPatchLogStability3D.contDiff_comp_faceIso' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms contDiff_comp_faceIso

/-- info: 'MathlibExt.Analysis.Scattering.AnyFaceTinyPatchLogStability3D.contDiff_comp_faceIso_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms contDiff_comp_faceIso_symm

/-- info: 'MathlibExt.Analysis.Scattering.AnyFaceTinyPatchLogStability3D.pullbackH1Face_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pullbackH1Face_ae

/-- info: 'MathlibExt.Analysis.Scattering.AnyFaceTinyPatchLogStability3D.pullbackH1Face_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pullbackH1Face_sub

/-- info: 'MathlibExt.Analysis.Scattering.AnyFaceTinyPatchLogStability3D.norm_pullbackH1Face' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_pullbackH1Face

/-- info: 'MathlibExt.Analysis.Scattering.AnyFaceTinyPatchLogStability3D.boxNorm_eq_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms boxNorm_eq_norm

/-- info: 'MathlibExt.Analysis.Scattering.AnyFaceTinyPatchLogStability3D.gradVec_comp_faceIso' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gradVec_comp_faceIso

/-- info: 'MathlibExt.Analysis.Scattering.AnyFaceTinyPatchLogStability3D.pullbackH1Face_embH1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pullbackH1Face_embH1

/-- info: 'MathlibExt.Analysis.Scattering.AnyFaceTinyPatchLogStability3D.embH1_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms embH1_congr

/-- info: 'MathlibExt.Analysis.Scattering.AnyFaceTinyPatchLogStability3D.pullbackH1Face_embH1_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pullbackH1Face_embH1_symm

/-- info: 'MathlibExt.Analysis.Scattering.AnyFaceTinyPatchLogStability3D.isoMat3_mulVec_dot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isoMat3_mulVec_dot

/-- info: 'MathlibExt.Analysis.Scattering.AnyFaceTinyPatchLogStability3D.h1AnisoBilin_pullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms h1AnisoBilin_pullback

/-- info: 'MathlibExt.Analysis.Scattering.AnyFaceTinyPatchLogStability3D.weakAnisoDtNPairing_pullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms weakAnisoDtNPairing_pullback

/-- info: 'MathlibExt.Analysis.Scattering.AnyFaceTinyPatchLogStability3D.contDiff_facePatchTest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms contDiff_facePatchTest

/-- info: 'MathlibExt.Analysis.Scattering.AnyFaceTinyPatchLogStability3D.pullback_facePatchTest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pullback_facePatchTest

/-- info: 'MathlibExt.Analysis.Scattering.AnyFaceTinyPatchLogStability3D.boxNorm_facePatchTest_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms boxNorm_facePatchTest_le

/-- info: 'MathlibExt.Analysis.Scattering.AnyFaceTinyPatchLogStability3D.isoMat3_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isoMat3_comp

/-- info: 'MathlibExt.Analysis.Scattering.AnyFaceTinyPatchLogStability3D.abs_pairing_sub_le_offLam_face' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms abs_pairing_sub_le_offLam_face

/-- info: 'MathlibExt.Analysis.Scattering.AnyFaceTinyPatchLogStability3D.abs_faceIso_symm_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms abs_faceIso_symm_apply

/-- info: 'MathlibExt.Analysis.Scattering.AnyFaceTinyPatchLogStability3D.vanishesOffPatch_comp_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms vanishesOffPatch_comp_symm

/-- info: 'MathlibExt.Analysis.Scattering.AnyFaceTinyPatchLogStability3D.abs_pairing_sub_le_twoPassLoss_faces' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms abs_pairing_sub_le_twoPassLoss_faces

/-- info: 'MathlibExt.Analysis.Scattering.AnyFaceTinyPatchLogStability3D.exists_front_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_front_point

/-- info: 'MathlibExt.Analysis.Scattering.AnyFaceTinyPatchLogStability3D.any_face_patch_log_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms any_face_patch_log_stability_3D

/-- info: 'MathlibExt.Analysis.Scattering.AnyFaceTinyPatchLogStability3D.any_face_disc_log_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms any_face_disc_log_stability_3D

/-- info: 'MathlibExt.Analysis.Scattering.AnyFaceTinyPatchLogStability3D.any_face_patch_uniqueness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms any_face_patch_uniqueness_3D

/-- info: 'MathlibExt.Analysis.Scattering.AnyFaceTinyPatchLogStability3D.adjacent_face_discs_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms adjacent_face_discs_witness
