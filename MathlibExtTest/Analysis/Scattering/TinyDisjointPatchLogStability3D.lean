/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D

/-! Axiom checks for `TinyDisjointPatchLogStability3D` (AH106a). -/

open MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D

/-- info: 'MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D.supNorm3_offPoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms supNorm3_offPoint

/-- info: 'MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D.laplacian_comp_add_right'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms laplacian_comp_add_right'

/-- info: 'MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D.setIntegral_closedBall_offPoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms setIntegral_closedBall_offPoint

/-- info: 'MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D.offT_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms offT_pos

/-- info: 'MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D.offFrameRate_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms offFrameRate_nonneg

/-- info: 'MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D.setIntegral_offPoint_transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms setIntegral_offPoint_transfer

/-- info: 'MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D.abs_normal_le_faceRate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms abs_normal_le_faceRate

/-- info: 'MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D.front_mass_le_off' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms front_mass_le_off

/-- info: 'MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D.frame_mass_le_off' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms frame_mass_le_off

/-- info: 'MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D.abs_pairing_sub_le_offLam' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms abs_pairing_sub_le_offLam

/-- info: 'MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D.passExp_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms passExp_pos

/-- info: 'MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D.offFrameRate_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms offFrameRate_eq

/-- info: 'MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D.offLam_prefactor_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms offLam_prefactor_nonneg

/-- info: 'MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D.passConst_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms passConst_pos

/-- info: 'MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D.offLam_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms offLam_le

/-- info: 'MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D.contDiff_one_of_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms contDiff_one_of_top

/-- info: 'MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D.bumpTest_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bumpTest_eq_zero

/-- info: 'MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D.vanishesOffPatch_patchTest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms vanishesOffPatch_patchTest

/-- info: 'MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D.abs_pairing_sub_le_twoPassLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms abs_pairing_sub_le_twoPassLoss

/-- info: 'MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D.norm_weakIsoDtNPairingC_sub_le_of_real_C2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_weakIsoDtNPairingC_sub_le_of_real_C2

/-- info: 'MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D.tendsto_rpow_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tendsto_rpow_zero

/-- info: 'MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D.eventually_faceRateSmall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms eventually_faceRateSmall

/-- info: 'MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D.four_twoPassLoss_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms four_twoPassLoss_eq

/-- info: 'MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D.tendsto_log_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tendsto_log_inv

/-- info: 'MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D.eventually_log_inv_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms eventually_log_inv_ge

/-- info: 'MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D.exists_patch_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_patch_unit

/-- info: 'MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D.tiny_disjoint_patch_log_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tiny_disjoint_patch_log_stability_3D

/-- info: 'MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D.tiny_disjoint_patch_loglog_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tiny_disjoint_patch_loglog_stability_3D

/-- info: 'MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D.tiny_disjoint_disc_log_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tiny_disjoint_disc_log_stability_3D

/-- info: 'MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D.tiny_disjoint_patch_uniqueness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tiny_disjoint_patch_uniqueness_3D
