/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound

/-!
# Tests for `MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound`

Axiom hygiene checks for the gradient of a Helmholtz volume potential from noisy far-field data
(far-to-near-field estimate, gradient half of step R2c-2c).
-/

namespace MathlibExtTest.Analysis.Scattering.HelmholtzVolumeGradientBound

open MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound.norm_rate0_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_rate0_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound.weight_mul_helmholtzBoundRadial_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weight_mul_helmholtzBoundRadial_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound.integrable_weight_mul_helmholtzBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_weight_mul_helmholtzBound

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound.helmholtzBoundRadial_mul_exp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtzBoundRadial_mul_exp_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound.phase_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phase_apply

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound.norm_phase_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_phase_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound.continuous_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_phase

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound.weylIntegrand_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weylIntegrand_eq

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound.norm_weylIntegrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_weylIntegrand

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound.hasFDerivAt_weylIntegrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_weylIntegrand

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound.norm_weylIntegrandDeriv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_weylIntegrandDeriv_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound.aestronglyMeasurable_spectralFactor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aestronglyMeasurable_spectralFactor

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound.aestronglyMeasurable_weylIntegrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aestronglyMeasurable_weylIntegrand

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound.integral_helmholtzGreen3D_mul_eq_weyl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_helmholtzGreen3D_mul_eq_weyl

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound.hasFDerivAt_integral_helmholtzGreen3D_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_integral_helmholtzGreen3D_mul

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound.norm_fderiv_integral_helmholtzGreen3D_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fderiv_integral_helmholtzGreen3D_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound.integral_helmholtzGreen3D_mul_comp_toAxis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_helmholtzGreen3D_mul_comp_toAxis

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound.norm_fderiv_integral_helmholtzGreen3D_mul_le_of_farField_of_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fderiv_integral_helmholtzGreen3D_mul_le_of_farField_of_norm

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound.norm_fderiv_integral_helmholtzGreen3D_farFieldSource_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fderiv_integral_helmholtzGreen3D_farFieldSource_le

end MathlibExtTest.Analysis.Scattering.HelmholtzVolumeGradientBound
