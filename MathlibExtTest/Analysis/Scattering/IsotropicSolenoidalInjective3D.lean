/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.IsotropicSolenoidalInjective3D

/-!
# Axiom Verification for `IsotropicSolenoidalInjective3D` (AH79B rung 5)
-/

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSolenoidalInjective3D.norm_clm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSolenoidalInjective3D.norm_clm_le

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSolenoidalInjective3D.subCubeSymSolenoidalInjective_isotropic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSolenoidalInjective3D.subCubeSymSolenoidalInjective_isotropic

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSolenoidalInjective3D.subCube_kernel_isotropic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSolenoidalInjective3D.subCube_kernel_isotropic

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSolenoidalInjective3D.exists_nonconstant_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSolenoidalInjective3D.exists_nonconstant_injective
