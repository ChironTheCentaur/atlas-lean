/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D`

Axiom hygiene checks: every theorem of the module depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.NovikovKernelFaceDensity3D

open MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D.measurable_weylOut_uncurry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_weylOut_uncurry

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D.norm_face_mul_weyl_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_face_mul_weyl_le

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D.integrable_face_mul_weyl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_face_mul_weyl

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D.integral_face_mul_weyl_swap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_face_mul_weyl_swap

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D.integrableOn_face_mul_weyl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrableOn_face_mul_weyl

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D.integrable_faceKer_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_faceKer_mul

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D.stronglyMeasurable_faceSpectral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stronglyMeasurable_faceSpectral

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D.norm_faceSpectral_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_faceSpectral_le

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D.horiz_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms horiz_add

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D.horiz_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms horiz_smul

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D.facePhase_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms facePhase_apply

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D.faceSpectral_eq_faceWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faceSpectral_eq_faceWave

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D.continuous_faceWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_faceWave

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D.hasFDerivAt_faceWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_faceWave

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D.fderiv_faceWave_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_faceWave_apply

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D.faceSpectral_dirDeriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faceSpectral_dirDeriv

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D.tsupport_dirDeriv_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tsupport_dirDeriv_subset

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D.tsupport_laplacian_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tsupport_laplacian_subset

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D.face_term_swap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms face_term_swap

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D.cutoff_representation_faceKer_of_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutoff_representation_faceKer_of_free

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D.cutoff_representation_faceDensity_of_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutoff_representation_faceDensity_of_free

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D.corr_eq_convolution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms corr_eq_convolution

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D.norm_sub_gt_of_norm_gt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_gt_of_norm_gt

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D.corr_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms corr_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D.eq_zero_of_tsupport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_tsupport

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D.tsupport_corr_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tsupport_corr_subset

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D.hasCompactSupport_corr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasCompactSupport_corr

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D.contDiff_corr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_corr

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D.faceWave_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faceWave_sub

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D.hasCompactSupport_prod_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasCompactSupport_prod_of

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D.faceSpectral_corr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faceSpectral_corr

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D.integral_mul_corr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mul_corr

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D.openCube_subset_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms openCube_subset_ball

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D.kernel_product_form_of_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kernel_product_form_of_free

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D.novikovKernel_faceKer_representation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms novikovKernel_faceKer_representation

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D.novikovKernel_faceDensity_representation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms novikovKernel_faceDensity_representation

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D.novikovKernel_product_form' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms novikovKernel_product_form

end MathlibExtTest.Analysis.Scattering.NovikovKernelFaceDensity3D
