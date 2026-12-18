/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField

/-!
# Tests for `MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField`

Axiom hygiene checks for the spectral factor of a volume source from its noisy far field
(far-to-near-field estimate, step R2c-2b, and the rotation half of R2c-2c).
-/

namespace MathlibExtTest.Analysis.Scattering.HelmholtzSpectralFactorFarField

open MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField.inner_lift3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_lift3

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField.horiz_lift3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms horiz_lift3

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField.lift3_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lift3_two

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField.norm_lift3_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_lift3_sq

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField.norm_horiz_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_horiz_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField.abs_two_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_two_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField.exists_unit_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_unit_smul

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField.angleTransform_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms angleTransform_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField.norm_lift3_sin_cos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_lift3_sin_cos

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField.differentiable_angleTransform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiable_angleTransform

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField.norm_angleTransform_ofReal_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_angleTransform_ofReal_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField.norm_angleTransform_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_angleTransform_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField.cos_sq_add_sin_sq_spectral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cos_sq_add_sin_sq_spectral

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField.spectralPoint_mul_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spectralPoint_mul_conj

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField.spectralPoint_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spectralPoint_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField.cos_spectralAngle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cos_spectralAngle

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField.sin_spectralAngle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sin_spectralAngle

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField.im_spectralAngle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms im_spectralAngle

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField.abs_im_spectralAngle_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_im_spectralAngle_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField.spectralFactor_eq_angleTransform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spectralFactor_eq_angleTransform

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField.rpow_interp_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rpow_interp_mono

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField.norm_spectralFactor_le_of_farField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_spectralFactor_le_of_farField

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField.norm_integral_helmholtzGreen3D_mul_le_of_farField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_integral_helmholtzGreen3D_mul_le_of_farField

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField.toAxis_apply_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms toAxis_apply_self

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField.toAxis_apply_self_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms toAxis_apply_self_two

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField.toAxis_toAxis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms toAxis_toAxis

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField.inner_toAxis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_toAxis

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField.norm_toAxis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_toAxis

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField.measurePreserving_toAxis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurePreserving_toAxis

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField.measurableEmbedding_toAxis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurableEmbedding_toAxis

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField.integral_comp_toAxis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_comp_toAxis

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField.integral_helmholtzGreen3D_mul_toAxis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_helmholtzGreen3D_mul_toAxis

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField.norm_integral_helmholtzGreen3D_mul_le_of_farField_of_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_integral_helmholtzGreen3D_mul_le_of_farField_of_norm

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField.integrableOn_mul_lInfR3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrableOn_mul_lInfR3

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField.integrable_farFieldSource' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_farFieldSource

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField.farFieldSource_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldSource_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField.integral_farFieldSource_mul_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_farFieldSource_mul_exp

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField.norm_integral_helmholtzGreen3D_farFieldSource_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_integral_helmholtzGreen3D_farFieldSource_le

end MathlibExtTest.Analysis.Scattering.HelmholtzSpectralFactorFarField
