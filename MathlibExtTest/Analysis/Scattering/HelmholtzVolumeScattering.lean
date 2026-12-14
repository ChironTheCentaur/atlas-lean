/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering

/-!
# Concrete 3D Outgoing Helmholtz Volume Scattering & Super-Resolution: API and soundness checks

Verifies the headline theorems of `MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering` and
confirms they depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.HelmholtzVolumeScattering

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.volume_ball_R3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_ball_R3

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.lintegral_eNorm_sq_helmholtzGreen3D_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_eNorm_sq_helmholtzGreen3D_ball

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.lintegral_eNorm_sq_helmholtzGreen3D_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_eNorm_sq_helmholtzGreen3D_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.norm_helmholtzVolumeBilin_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_helmholtzVolumeBilin_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.helmholtzNonlinearFarField_eq_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtzNonlinearFarField_eq_fourier

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.helmholtzMaskedMeasBilin_incidentPlaneWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtzMaskedMeasBilin_incidentPlaneWave

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.helmholtz3D_closedForm_superResolution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz3D_closedForm_superResolution

end MathlibExtTest.Analysis.Scattering.HelmholtzVolumeScattering
