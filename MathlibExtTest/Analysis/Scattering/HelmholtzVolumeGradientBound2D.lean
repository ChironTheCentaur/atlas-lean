/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

public import MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D

/-!
# 2D volume potential gradient bound from far-field data: API checks

Every declaration of `HelmholtzVolumeGradientBound2D` uses only the standard axioms.
-/

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.norm_rate02_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.norm_rate02_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.integrable_weight_mul_helmholtzBound2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.integrable_weight_mul_helmholtzBound2D

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.helmholtzBound2D_mul_exp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.helmholtzBound2D_mul_exp_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.phase2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.phase2D

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.phase2D_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.phase2D_apply

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.norm_phase2D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.norm_phase2D_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.continuous_phase2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.continuous_phase2D

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.weylIntegrand2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.weylIntegrand2D

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.weylIntegrandDeriv2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.weylIntegrandDeriv2D

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.weylIntegrand2D_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.weylIntegrand2D_eq

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.norm_weylIntegrand2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.norm_weylIntegrand2D

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.hasFDerivAt_weylIntegrand2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.hasFDerivAt_weylIntegrand2D

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.norm_weylIntegrandDeriv2D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.norm_weylIntegrandDeriv2D_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.aestronglyMeasurable_spectralFactor2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.aestronglyMeasurable_spectralFactor2D

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.aestronglyMeasurable_weylIntegrand2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.aestronglyMeasurable_weylIntegrand2D

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.volumePotential2D_eq_weyl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.volumePotential2D_eq_weyl

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.hasFDerivAt_volumePotential2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.hasFDerivAt_volumePotential2D

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.norm_fderiv_volumePotential2D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.norm_fderiv_volumePotential2D_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.volumePotential2D_comp_toAxis2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.volumePotential2D_comp_toAxis2D

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.gradientIntegral2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.gradientIntegral2D

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.valueIntegral2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.valueIntegral2D

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.valueIntegral2D_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.valueIntegral2D_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.gradientIntegral2D_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.gradientIntegral2D_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.norm_fderiv_volumePotential2D_le_of_farField_of_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.norm_fderiv_volumePotential2D_le_of_farField_of_norm

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.farField2D_eq_coeff_mul_raw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.farField2D_eq_coeff_mul_raw

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.norm_rawFarField2D_le_of_farField2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D.norm_rawFarField2D_le_of_farField2D
