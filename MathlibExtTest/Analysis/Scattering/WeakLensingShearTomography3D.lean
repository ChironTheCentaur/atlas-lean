/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D

/-!
# Weak-Lensing Shear Tomography: API Checks

Verifies every theorem of `MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D` and
confirms each depends only on the standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.WeakLensingShearTomography3D

open MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.sq_add_sq_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_add_sq_pos

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.normSq_ksMult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normSq_ksMult

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.norm_ksMult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_ksMult

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.ksMult_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ksMult_zero

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.ksMult_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ksMult_neg

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.conj_ksMult_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conj_ksMult_mul

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.ksMult_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ksMult_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.ksInv_shearHat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ksInv_shearHat

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.shearHat_ksInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shearHat_ksInv

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.shearHat_zero_freq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shearHat_zero_freq

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.shearHat_update_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shearHat_update_zero

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.shearHat_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shearHat_eq_iff

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.ae_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.shearHat_ae_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shearHat_ae_eq_iff

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.integral_norm_sq_shearHat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_norm_sq_shearHat

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.norm_ksInv_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_ksInv_sub

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.integral_norm_sq_ksInv_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_norm_sq_ksInv_sub

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.deriv_comp_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms deriv_comp_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.hasDerivAt_sheet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_sheet

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.hasDerivAt_sheet'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_sheet'

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.hasDerivAt_const_mul_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_const_mul_id

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.d11_massSheet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms d11_massSheet

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.d22_massSheet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms d22_massSheet

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.d12_massSheet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms d12_massSheet

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.convergence_massSheet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms convergence_massSheet

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.shear_massSheet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shear_massSheet

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.reducedShear_massSheet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms reducedShear_massSheet

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.hasDerivAt_cexp_affine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_cexp_affine

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.hasDerivAt_cexp_affine'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_cexp_affine'

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.d11_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms d11_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.d22_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms d22_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.d12_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms d12_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.shear_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shear_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.eMode_isRealField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eMode_isRealField

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.bMode_isRealField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bMode_isRealField

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.ksInv_eq_eMode_add_bMode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ksInv_eq_eMode_add_bMode

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.shearHat_eMode_add_bMode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shearHat_eMode_add_bMode

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.eMode_bMode_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eMode_bMode_unique

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.bMode_shearHat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bMode_shearHat

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.eMode_shearHat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eMode_shearHat

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.bMode_I_shearHat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bMode_I_shearHat

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.re_integral_EB_orthogonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms re_integral_EB_orthogonal

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.gaussField_isRealField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gaussField_isRealField

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.gaussField_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gaussField_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.tomoShear_zero_freq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tomoShear_zero_freq

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.ksInv_tomoShear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ksInv_tomoShear

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.tomoRecon_tomoShear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tomoRecon_tomoShear

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.tomo_identifiable_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tomo_identifiable_iff

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.not_injective_of_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_injective_of_lt

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.tomo_not_identifiable_of_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tomo_not_identifiable_of_lt

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.norm_tomoRecon_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_tomoRecon_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.effMatrix_isLowerTriangular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms effMatrix_isLowerTriangular

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.effMatrix_det_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms effMatrix_det_pos

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.effMatrix_mulVec_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms effMatrix_mulVec_injective

/--
info: 'MathlibExt.Analysis.Scattering.WeakLensingShearTomography3D.twoPlane_identifiable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twoPlane_identifiable

end MathlibExtTest.Analysis.Scattering.WeakLensingShearTomography3D
