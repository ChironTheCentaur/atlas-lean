/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

public import MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D

/-!
# 2D spectral factor and near field from noisy far-field data: API checks

Every theorem of `HelmholtzSpectralFactorFarField2D` uses only the standard axioms.
-/

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.norm_pt_sin_cos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.norm_pt_sin_cos

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.inner_pt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.inner_pt

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.angleTransform2D_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.angleTransform2D_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.abs_le_norm_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.abs_le_norm_zero

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.abs_le_norm_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.abs_le_norm_one

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.norm_exp_angle_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.norm_exp_angle_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.differentiable_angleTransform2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.differentiable_angleTransform2D

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.norm_angleTransform2D_ofReal_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.norm_angleTransform2D_ofReal_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.norm_angleTransform2D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.norm_angleTransform2D_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.cos_sq_add_sin_sq_spectral2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.cos_sq_add_sin_sq_spectral2D

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.spectralPoint2D_mul_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.spectralPoint2D_mul_conj

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.spectralPoint2D_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.spectralPoint2D_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.cos_spectralAngle2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.cos_spectralAngle2D

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.sin_spectralAngle2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.sin_spectralAngle2D

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.im_spectralAngle2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.im_spectralAngle2D

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.abs_im_spectralAngle2D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.abs_im_spectralAngle2D_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.spectralFactor2D_eq_angleTransform2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.spectralFactor2D_eq_angleTransform2D

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.norm_spectralFactor2D_le_of_farField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.norm_spectralFactor2D_le_of_farField

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.norm_volumePotential2D_le_of_farField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.norm_volumePotential2D_le_of_farField

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.toAxis2D_apply_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.toAxis2D_apply_self

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.toAxis2D_apply_self_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.toAxis2D_apply_self_one

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.toAxis2D_toAxis2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.toAxis2D_toAxis2D

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.inner_toAxis2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.inner_toAxis2D

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.norm_toAxis2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.norm_toAxis2D

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.measurePreserving_toAxis2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.measurePreserving_toAxis2D

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.measurableEmbedding_toAxis2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.measurableEmbedding_toAxis2D

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.integral_comp_toAxis2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.integral_comp_toAxis2D

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.volumePotential2D_toAxis2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.volumePotential2D_toAxis2D

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.norm_volumePotential2D_le_of_farField_of_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D.norm_volumePotential2D_le_of_farField_of_norm
