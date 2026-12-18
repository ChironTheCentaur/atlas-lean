/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum

/-!
# Tests for `MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum`

Axiom hygiene checks for the angular-spectrum representation of a Helmholtz volume potential above
its support (far-to-near-field estimate, step R2c-1).
-/

namespace MathlibExtTest.Analysis.Scattering.HelmholtzVolumeAngularSpectrum

open MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum.horiz_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms horiz_sub

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum.norm_eq_dist3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_eq_dist3

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum.helmholtzGreen3D_eq_helmholtzKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtzGreen3D_eq_helmholtzKernel

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum.helmholtzGreen3D_eq_integral_angularSpectrum0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtzGreen3D_eq_integral_angularSpectrum0

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum.helmholtzBoundRadial_le_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtzBoundRadial_le_of_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum.exp_factor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exp_factor

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum.integral_helmholtzGreen3D_mul_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_helmholtzGreen3D_mul_eq

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum.norm_spectralFactor_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_spectralFactor_le

end MathlibExtTest.Analysis.Scattering.HelmholtzVolumeAngularSpectrum
