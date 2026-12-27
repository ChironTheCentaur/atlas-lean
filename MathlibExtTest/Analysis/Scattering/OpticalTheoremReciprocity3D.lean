/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.OpticalTheoremReciprocity3D

/-!
# 3D Far-Field Reciprocity & Optical-Theorem Energy Identity: API Checks

Verifies the headline theorems of `MathlibExt.Analysis.Scattering.OpticalTheoremReciprocity3D` and confirms
they depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.OpticalTheoremReciprocity3D

open MathlibExt.Analysis.Scattering.OpticalTheoremReciprocity3D

/--
info: 'MathlibExt.Analysis.Scattering.OpticalTheoremReciprocity3D.helmholtzGreen3D_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtzGreen3D_neg

/--
info: 'MathlibExt.Analysis.Scattering.OpticalTheoremReciprocity3D.integrable_kernel_prod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_kernel_prod

/--
info: 'MathlibExt.Analysis.Scattering.OpticalTheoremReciprocity3D.integral_eta_mul_volumeRaw_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_eta_mul_volumeRaw_symm

/--
info: 'MathlibExt.Analysis.Scattering.OpticalTheoremReciprocity3D.recipPairing_volumeOp_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms recipPairing_volumeOp_symm

/--
info: 'MathlibExt.Analysis.Scattering.OpticalTheoremReciprocity3D.recipPairing_incident_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms recipPairing_incident_symm

/--
info: 'MathlibExt.Analysis.Scattering.OpticalTheoremReciprocity3D.farField_reciprocity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farField_reciprocity

/--
info: 'MathlibExt.Analysis.Scattering.OpticalTheoremReciprocity3D.farField_reciprocity_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farField_reciprocity_ae

/--
info: 'MathlibExt.Analysis.Scattering.OpticalTheoremReciprocity3D.bornIterate3D_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornIterate3D_succ

/--
info: 'MathlibExt.Analysis.Scattering.OpticalTheoremReciprocity3D.farField_bornTerm_reciprocity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farField_bornTerm_reciprocity

/--
info: 'MathlibExt.Analysis.Scattering.OpticalTheoremReciprocity3D.farField_bornIterate_reciprocity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farField_bornIterate_reciprocity

/--
info: 'MathlibExt.Analysis.Scattering.OpticalTheoremReciprocity3D.absorbedPower_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms absorbedPower_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.OpticalTheoremReciprocity3D.radiationForm_eq_neg_im' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radiationForm_eq_neg_im

/--
info: 'MathlibExt.Analysis.Scattering.OpticalTheoremReciprocity3D.radiationForm_im_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radiationForm_im_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.OpticalTheoremReciprocity3D.im_farField_forward_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms im_farField_forward_eq

/--
info: 'MathlibExt.Analysis.Scattering.OpticalTheoremReciprocity3D.im_farField_forward_eq_of_lossless' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms im_farField_forward_eq_of_lossless

/--
info: 'MathlibExt.Analysis.Scattering.OpticalTheoremReciprocity3D.im_farField_forward_ge_of_passive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms im_farField_forward_ge_of_passive

/--
info: 'MathlibExt.Analysis.Scattering.OpticalTheoremReciprocity3D.exists_unique_solution_of_norm_lt_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_unique_solution_of_norm_lt_one

/--
info: 'MathlibExt.Analysis.Scattering.OpticalTheoremReciprocity3D.exists_ball_reciprocity_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_ball_reciprocity_witness

end MathlibExtTest.Analysis.Scattering.OpticalTheoremReciprocity3D
