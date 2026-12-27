/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearFieldSphericalHarmonicTomography3D

/-!
# Near-Field Spherical Tomography on `∂B(0, R₀)`: API Checks

Verifies that the headline theorems of `MathlibExt.Analysis.Scattering.NearFieldSphericalHarmonicTomography3D` depend only on the standard
Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.NearFieldSphericalHarmonicTomography3D

open MathlibExt.Analysis.Scattering.NearFieldSphericalHarmonicTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.NearFieldSphericalHarmonicTomography3D.abs_norm_smul_sub_sub_linear_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_norm_smul_sub_sub_linear_le

/--
info: 'MathlibExt.Analysis.Scattering.NearFieldSphericalHarmonicTomography3D.abs_inv_norm_smul_sub_inv_le_of_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_inv_norm_smul_sub_inv_le_of_lt

/--
info: 'MathlibExt.Analysis.Scattering.NearFieldSphericalHarmonicTomography3D.norm_helmholtzGreen3D_sub_asymptotic_le_of_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_helmholtzGreen3D_sub_asymptotic_le_of_lt

/--
info: 'MathlibExt.Analysis.Scattering.NearFieldSphericalHarmonicTomography3D.integrable_helmholtzGreen_mul_sphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_helmholtzGreen_mul_sphere

/--
info: 'MathlibExt.Analysis.Scattering.NearFieldSphericalHarmonicTomography3D.norm_nearFieldData_sub_farField_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_nearFieldData_sub_farField_le

/--
info: 'MathlibExt.Analysis.Scattering.NearFieldSphericalHarmonicTomography3D.norm_nearFieldNormalized_sub_farField_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_nearFieldNormalized_sub_farField_le

/--
info: 'MathlibExt.Analysis.Scattering.NearFieldSphericalHarmonicTomography3D.hankelCoeff_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hankelCoeff_succ

/--
info: 'MathlibExt.Analysis.Scattering.NearFieldSphericalHarmonicTomography3D.hankelCoeff_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hankelCoeff_le

/--
info: 'MathlibExt.Analysis.Scattering.NearFieldSphericalHarmonicTomography3D.sphericalHankel1_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sphericalHankel1_zero

/--
info: 'MathlibExt.Analysis.Scattering.NearFieldSphericalHarmonicTomography3D.helmholtzGreen3D_eq_sphericalHankel1_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtzGreen3D_eq_sphericalHankel1_zero

/--
info: 'MathlibExt.Analysis.Scattering.NearFieldSphericalHarmonicTomography3D.transferWeight_eq_sphericalHankel1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms transferWeight_eq_sphericalHankel1

/--
info: 'MathlibExt.Analysis.Scattering.NearFieldSphericalHarmonicTomography3D.norm_transferWeight_sub_one_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_transferWeight_sub_one_le

/--
info: 'MathlibExt.Analysis.Scattering.NearFieldSphericalHarmonicTomography3D.norm_transferWeight_sub_one_le_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_transferWeight_sub_one_le_inv

/--
info: 'MathlibExt.Analysis.Scattering.NearFieldSphericalHarmonicTomography3D.invBornSum_near_field_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invBornSum_near_field_stability

/--
info: 'MathlibExt.Analysis.Scattering.NearFieldSphericalHarmonicTomography3D.helmholtzVolumeRaw_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtzVolumeRaw_smul

/--
info: 'MathlibExt.Analysis.Scattering.NearFieldSphericalHarmonicTomography3D.farFieldAmplitude3D_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldAmplitude3D_smul

/--
info: 'MathlibExt.Analysis.Scattering.NearFieldSphericalHarmonicTomography3D.norm_farFieldAmplitude3D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_farFieldAmplitude3D_le

/--
info: 'MathlibExt.Analysis.Scattering.NearFieldSphericalHarmonicTomography3D.helmholtzVolumeOp_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtzVolumeOp_smul

/--
info: 'MathlibExt.Analysis.Scattering.NearFieldSphericalHarmonicTomography3D.profileLeftInverse_leftInverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms profileLeftInverse_leftInverse

/--
info: 'MathlibExt.Analysis.Scattering.NearFieldSphericalHarmonicTomography3D.norm_profileLeftInverse_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_profileLeftInverse_le

/--
info: 'MathlibExt.Analysis.Scattering.NearFieldSphericalHarmonicTomography3D.nearField_profile_inverseBorn_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nearField_profile_inverseBorn_stability

/--
info: 'MathlibExt.Analysis.Scattering.NearFieldSphericalHarmonicTomography3D.nearField_profile_eventually' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nearField_profile_eventually

/--
info: 'MathlibExt.Analysis.Scattering.NearFieldSphericalHarmonicTomography3D.exists_small_strength' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_small_strength

/--
info: 'MathlibExt.Analysis.Scattering.NearFieldSphericalHarmonicTomography3D.profileBornAmplitude_indicator_forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms profileBornAmplitude_indicator_forward

/--
info: 'MathlibExt.Analysis.Scattering.NearFieldSphericalHarmonicTomography3D.nearField_profile_nonvacuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nearField_profile_nonvacuous

/--
info: 'MathlibExt.Analysis.Scattering.NearFieldSphericalHarmonicTomography3D.nearField_profile_nonvacuous_unitBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nearField_profile_nonvacuous_unitBall

/--
info: 'MathlibExt.Analysis.Scattering.NearFieldSphericalHarmonicTomography3D.hankelCoeff_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hankelCoeff_zero

/--
info: 'MathlibExt.Analysis.Scattering.NearFieldSphericalHarmonicTomography3D.hankelCoeff_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hankelCoeff_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NearFieldSphericalHarmonicTomography3D.transferWeight_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms transferWeight_zero

/--
info: 'MathlibExt.Analysis.Scattering.NearFieldSphericalHarmonicTomography3D.integrable_farField_integrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_farField_integrand

/--
info: 'MathlibExt.Analysis.Scattering.NearFieldSphericalHarmonicTomography3D.farFieldCLM_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldCLM_apply

/--
info: 'MathlibExt.Analysis.Scattering.NearFieldSphericalHarmonicTomography3D.profileSystem_G_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms profileSystem_G_apply

/--
info: 'MathlibExt.Analysis.Scattering.NearFieldSphericalHarmonicTomography3D.profileSystem_M_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms profileSystem_M_apply

end MathlibExtTest.Analysis.Scattering.NearFieldSphericalHarmonicTomography3D
