/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.HelmholtzPDERadiation

/-!
# Classical & Distributional 3D Helmholtz PDE and Grand Capstone: API & Axiom Checks

Verifies the headline theorems of `MathlibExt.Analysis.Scattering.HelmholtzPDERadiation` and
confirms they depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.HelmholtzPDERadiation

open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzPDERadiation.helmholtz_planeWaveFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_planeWaveFun

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzPDERadiation.helmholtz_green3D_away_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_green3D_away_zero

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzPDERadiation.helmholtz_volumeRaw_exterior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_volumeRaw_exterior

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzPDERadiation.helmholtz_totalWavefield3D_exterior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_totalWavefield3D_exterior

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzPDERadiation.yukawaGreen3D_eq_gaussian_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms yukawaGreen3D_eq_gaussian_integral

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzPDERadiation.fourier_yukawaGreen3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_yukawaGreen3D

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzPDERadiation.helmholtzGreen3D_distributional_fundamental_solution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtzGreen3D_distributional_fundamental_solution

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzPDERadiation.helmholtz_volumeRaw_distributional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_volumeRaw_distributional

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzPDERadiation.helmholtz_lippmannSchwinger_distributional_pde' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_lippmannSchwinger_distributional_pde

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzPDERadiation.closedForm_nonlinear_diffraction_tomography_3D_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms closedForm_nonlinear_diffraction_tomography_3D_capstone

end MathlibExtTest.Analysis.Scattering.HelmholtzPDERadiation
