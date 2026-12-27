/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D

/-!
# Coupled Acoustic–Electromagnetic Tomography in 3D: API & Axiom Checks

Verifies every theorem of `MathlibExt.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D`
and confirms it depends only on the standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D

open MathlibExt.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D.hasDerivAt_modulation_of_hasFDerivAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_modulation_of_hasFDerivAt

/--
info: 'MathlibExt.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D.hasDerivAt_modulation_alessandrini' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_modulation_alessandrini

/--
info: 'MathlibExt.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D.modulatedFunctional_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms modulatedFunctional_eq

/--
info: 'MathlibExt.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D.hasDerivAt_modulatedFunctional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_modulatedFunctional

/--
info: 'MathlibExt.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D.modulationData_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms modulationData_eq

/--
info: 'MathlibExt.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D.integrable_testFunction_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_testFunction_mul

/--
info: 'MathlibExt.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D.internalData_ae_eq_of_modulationData_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms internalData_ae_eq_of_modulationData_eq

/--
info: 'MathlibExt.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D.norm_fourierMode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fourierMode

/--
info: 'MathlibExt.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D.continuous_fourierMode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_fourierMode

/--
info: 'MathlibExt.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D.modulationData_fourierMode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms modulationData_fourierMode

/--
info: 'MathlibExt.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D.internalData_eq_fourierInv_modulationData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms internalData_eq_fourierInv_modulationData

/--
info: 'MathlibExt.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D.uncouple_internalData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms uncouple_internalData

/--
info: 'MathlibExt.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D.norm_uncouple_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_uncouple_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D.norm_uncouple_sub_eq_of_norm_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_uncouple_sub_eq_of_norm_eq_one

/--
info: 'MathlibExt.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D.norm_contrast_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_contrast_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D.norm_uncouple_noisy_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_uncouple_noisy_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D.norm_uncouple_field_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_uncouple_field_error

/--
info: 'MathlibExt.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D.eLpNorm_contrast_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_contrast_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D.cgo_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgo_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D.continuous_cgo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_cgo

/--
info: 'MathlibExt.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D.norm_cgo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cgo

/--
info: 'MathlibExt.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D.cgo_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgo_mul

/--
info: 'MathlibExt.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D.cgo_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgo_line

/--
info: 'MathlibExt.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D.deriv_deriv_exp_affine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms deriv_deriv_exp_affine

/--
info: 'MathlibExt.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D.coordLaplacian_cgo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coordLaplacian_cgo

/--
info: 'MathlibExt.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D.cgo_helmholtz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgo_helmholtz

/--
info: 'MathlibExt.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D.norm_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D.planeWave_eq_cgo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeWave_eq_cgo

/--
info: 'MathlibExt.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D.planeWave_helmholtz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeWave_helmholtz

/--
info: 'MathlibExt.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D.sqrt_sq_add_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sqrt_sq_add_sq

/--
info: 'MathlibExt.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D.cgoPair_fst_helmholtz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoPair_fst_helmholtz

/--
info: 'MathlibExt.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D.cgoPair_snd_helmholtz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoPair_snd_helmholtz

/--
info: 'MathlibExt.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D.norm_cgoPair_fst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cgoPair_fst

/--
info: 'MathlibExt.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D.norm_cgoPair_snd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cgoPair_snd

/--
info: 'MathlibExt.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D.norm_cgoPair_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cgoPair_mul

/--
info: 'MathlibExt.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D.integrable_internalData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_internalData

/--
info: 'MathlibExt.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D.coupledAE_tomography3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coupledAE_tomography3D

/--
info: 'MathlibExt.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D.integrable_ballContrast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_ballContrast

/--
info: 'MathlibExt.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D.not_ballContrast_ae_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_ballContrast_ae_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D.coupledAE_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coupledAE_witness

end MathlibExtTest.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D
