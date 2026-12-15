/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D

/-!
# Axiom-Hygiene Tests for `AnisotropicBirefringentCrystalTomography3D`

Verifies that every theorem of the birefringent crystal module (Maxwell/Fresnel plane-wave
reduction, biaxial dispersion determinant identity, uniaxial closed forms, biaxial and
isotropic + deviatoric tensor inversion, optic-axis sign obstruction, and the tomography
capstones) depends solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D

open MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D

/-- info: 'MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D.vecMulVec_mulVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms vecMulVec_mulVec

/-- info: 'MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D.transProj_mulVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms transProj_mulVec

/-- info: 'MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D.cross_cross_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms cross_cross_self

/-- info: 'MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D.fresnel_mulVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fresnel_mulVec

/-- info: 'MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D.maxwell_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms maxwell_iff

/-- info: 'MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D.maxwell_transverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms maxwell_transverse

/-- info: 'MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D.mem_modeSet_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mem_modeSet_iff

/-- info: 'MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D.index_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms index_iff

/-- info: 'MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D.fresnel_det' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fresnel_det

/-- info: 'MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D.fresnel_det_diagonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fresnel_det_diagonal

/-- info: 'MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D.fresnel_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fresnel_zero

/-- info: 'MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D.Uniaxial.eps_mulVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Uniaxial.eps_mulVec

/-- info: 'MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D.Uniaxial.eps_flip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Uniaxial.eps_flip

/-- info: 'MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D.Uniaxial.eps_isSymm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Uniaxial.eps_isSymm

/-- info: 'MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D.Uniaxial.sq_dot_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Uniaxial.sq_dot_le_one

/-- info: 'MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D.Uniaxial.denom_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Uniaxial.denom_pos

/-- info: 'MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D.Uniaxial.quadForm_eps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Uniaxial.quadForm_eps

/-- info: 'MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D.Uniaxial.uniaxial_fresnel_det' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Uniaxial.uniaxial_fresnel_det

/-- info: 'MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D.Uniaxial.uniaxial_modeSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Uniaxial.uniaxial_modeSet

/-- info: 'MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D.Uniaxial.inv_extra' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Uniaxial.inv_extra

/-- info: 'MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D.Uniaxial.extra_eq_quadForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Uniaxial.extra_eq_quadForm

/-- info: 'MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D.Uniaxial.extra_axis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Uniaxial.extra_axis

/-- info: 'MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D.Uniaxial.extra_of_perp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Uniaxial.extra_of_perp

/-- info: 'MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D.Uniaxial.extra_eq_no_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Uniaxial.extra_eq_no_iff

/-- info: 'MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D.Uniaxial.ordinary_mode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Uniaxial.ordinary_mode

/-- info: 'MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D.quadForm_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms quadForm_smul

/-- info: 'MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D.quadForm_smul_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms quadForm_smul_left

/-- info: 'MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D.quadForm_ext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms quadForm_ext

/-- info: 'MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D.biaxial_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms biaxial_recovery

/-- info: 'MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D.Uniaxial.iso_eps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Uniaxial.iso_eps

/-- info: 'MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D.Uniaxial.dev_eps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Uniaxial.dev_eps

/-- info: 'MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D.Uniaxial.trace_dev_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Uniaxial.trace_dev_sq

/-- info: 'MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D.Uniaxial.trace_dev_cube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Uniaxial.trace_dev_cube

/-- info: 'MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D.Uniaxial.recDelta_eps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Uniaxial.recDelta_eps

/-- info: 'MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D.Uniaxial.no_sq_ne_ne_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Uniaxial.no_sq_ne_ne_sq

/-- info: 'MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D.Uniaxial.recover_uniaxial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Uniaxial.recover_uniaxial

/-- info: 'MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D.Uniaxial.witness_modeSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Uniaxial.witness_modeSet

/-- info: 'MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D.trace_vecMulVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms trace_vecMulVec

/-- info: 'MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D.axis_of_proj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms axis_of_proj

/-- info: 'MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D.birefringent_crystal_tomography' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms birefringent_crystal_tomography

/-- info: 'MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D.fresnelData_flip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fresnelData_flip

/-- info: 'MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D.uniaxial_modeSet_tomography' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms uniaxial_modeSet_tomography

/-- info: 'MathlibExt.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D.pointwise_tomography' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pointwise_tomography

end MathlibExtTest.Analysis.Scattering.AnisotropicBirefringentCrystalTomography3D
