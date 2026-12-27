/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SupNormTinyPatchLogStability3D

/-! Axiom checks for `SupNormTinyPatchLogStability3D` (AH106a, third rung). -/

open MathlibExt.Analysis.Scattering.SupNormTinyPatchLogStability3D

/-- info: 'MathlibExt.Analysis.Scattering.SupNormTinyPatchLogStability3D.abs_pow_five_le_of_lipschitz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms abs_pow_five_le_of_lipschitz

/-- info: 'MathlibExt.Analysis.Scattering.SupNormTinyPatchLogStability3D.abs_le_of_lipschitz_of_sqrt_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms abs_le_of_lipschitz_of_sqrt_le

/-- info: 'MathlibExt.Analysis.Scattering.SupNormTinyPatchLogStability3D.norm_fderiv_le_of_coord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_fderiv_le_of_coord

/-- info: 'MathlibExt.Analysis.Scattering.SupNormTinyPatchLogStability3D.AprioriClass.norm_fderiv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms AprioriClass.norm_fderiv_le

/-- info: 'MathlibExt.Analysis.Scattering.SupNormTinyPatchLogStability3D.AprioriClass.abs_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms AprioriClass.abs_sub_le

/-- info: 'MathlibExt.Analysis.Scattering.SupNormTinyPatchLogStability3D.AprioriClass.eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms AprioriClass.eq_one

/-- info: 'MathlibExt.Analysis.Scattering.SupNormTinyPatchLogStability3D.abs_sub_le_of_sqrt_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms abs_sub_le_of_sqrt_le

/-- info: 'MathlibExt.Analysis.Scattering.SupNormTinyPatchLogStability3D.any_face_patch_sup_log_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms any_face_patch_sup_log_stability_3D

/-- info: 'MathlibExt.Analysis.Scattering.SupNormTinyPatchLogStability3D.any_face_disc_sup_log_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms any_face_disc_sup_log_stability_3D

/-- info: 'MathlibExt.Analysis.Scattering.SupNormTinyPatchLogStability3D.any_face_patch_eq_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms any_face_patch_eq_3D
