/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeL2_3D

set_option autoImplicit false

/-! # Tests for `CTAGaussianBeamTubeL2_3D`

Axiom guards for every public result.
-/

open MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeL2_3D

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeL2_3D.splitR3_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms splitR3_apply

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeL2_3D.measurePreserving_splitR3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurePreserving_splitR3

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeL2_3D.pairR2_symm_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pairR2_symm_apply

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeL2_3D.measurePreserving_pairR2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurePreserving_pairR2

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeL2_3D.mem_Ioc_of_mem_box' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_Ioc_of_mem_box

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeL2_3D.setIntegral_box_comp_yz2_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setIntegral_box_comp_yz2_le

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeL2_3D.setIntegral_image_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setIntegral_image_le

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeL2_3D.weighted_integral_le_of_tube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weighted_integral_le_of_tube

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeL2_3D.integrable_pow_mul_gauss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_pow_mul_gauss

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeL2_3D.setIntegral_strip_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setIntegral_strip_le

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeL2_3D.integrable_sq_residual_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_sq_residual_profile

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeL2_3D.cutBeam_L2_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutBeam_L2_le

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeL2_3D.cutBeam_L2_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutBeam_L2_bounds

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeL2_3D.wNorm_sub_potential_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wNorm_sub_potential_le

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeL2_3D.cutBeam_beam_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutBeam_beam_bounds

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeL2_3D.star_cutBeam_beam_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms star_cutBeam_beam_bounds
