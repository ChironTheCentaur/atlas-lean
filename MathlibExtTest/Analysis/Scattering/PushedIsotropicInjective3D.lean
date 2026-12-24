/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PushedIsotropicInjective3D

/-!
# Axiom Verification for `PushedIsotropicInjective3D` (AH79B rung 7)
-/

/-- info: 'MathlibExt.Analysis.Scattering.PushedIsotropicInjective3D.contDiff_sq_smul_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PushedIsotropicInjective3D.contDiff_sq_smul_one

/-- info: 'MathlibExt.Analysis.Scattering.PushedIsotropicInjective3D.subCube_kernel_push' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PushedIsotropicInjective3D.subCube_kernel_push

/-- info: 'MathlibExt.Analysis.Scattering.PushedIsotropicInjective3D.subCubeSymSolenoidalInjective_push' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PushedIsotropicInjective3D.subCubeSymSolenoidalInjective_push

/-- info: 'MathlibExt.Analysis.Scattering.PushedIsotropicInjective3D.jac_flowDiffeo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PushedIsotropicInjective3D.jac_flowDiffeo

/-- info: 'MathlibExt.Analysis.Scattering.PushedIsotropicInjective3D.exists_shear_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PushedIsotropicInjective3D.exists_shear_field

/-- info: 'MathlibExt.Analysis.Scattering.PushedIsotropicInjective3D.pushforwardMatAt_shear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PushedIsotropicInjective3D.pushforwardMatAt_shear

/-- info: 'MathlibExt.Analysis.Scattering.PushedIsotropicInjective3D.exists_nonscalar_push' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PushedIsotropicInjective3D.exists_nonscalar_push

/-- info: 'MathlibExt.Analysis.Scattering.PushedIsotropicInjective3D.exists_nonscalar_background' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.PushedIsotropicInjective3D.exists_nonscalar_background
