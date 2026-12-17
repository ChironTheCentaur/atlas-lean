/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D`

Axiom hygiene checks: every theorem of the module depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.NovikovKernelL2ProductForm3D

open MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D.norm_rate0_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_rate0_le

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D.norm_horiz_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_horiz_le

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D.norm_facePhase_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_facePhase_le

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D.norm_e3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_e3

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D.norm_faceKer_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_faceKer_le

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D.helmholtzBoundRadial_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtzBoundRadial_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D.norm_faceDensity_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_faceDensity_le

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D.mul_helmholtzBoundRadial_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mul_helmholtzBoundRadial_le

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D.re_facePhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms re_facePhase

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D.norm_faceWave_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_faceWave_le

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D.norm_faceWave_neg_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_faceWave_neg_le

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D.integrable_mul_of_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_mul_of_bound

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D.norm_integral_mul_le_of_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_integral_mul_le_of_bound

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D.continuous_faceWave_uncurry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_faceWave_uncurry

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D.aestronglyMeasurable_wavePairing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aestronglyMeasurable_wavePairing

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D.aestronglyMeasurable_wavePairing_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aestronglyMeasurable_wavePairing_pos

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D.aestronglyMeasurable_wavePairing_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aestronglyMeasurable_wavePairing_neg

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D.integrable_face_term' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_face_term

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D.lintegral_kernel_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_kernel_le

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D.mul_mul_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mul_mul_ne_top

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D.lhsForm_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lhsForm_spec

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D.integral_norm_le_eLpNorm_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_norm_le_eLpNorm_two

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D.integrable_of_memLp_two_of_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_of_memLp_two_of_ball

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D.exists_smooth_approx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_smooth_approx

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D.measurable_weylOut_swap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_weylOut_swap

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D.aestronglyMeasurable_faceKer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aestronglyMeasurable_faceKer

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D.continuous_facePhase_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_facePhase_apply

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D.aestronglyMeasurable_faceDensity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aestronglyMeasurable_faceDensity

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D.integrable_norm_faceDensity_mul_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_norm_faceDensity_mul_exp

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D.rhsForm_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rhsForm_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D.lhsForm_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lhsForm_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D.eLpNorm_toReal_le_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_toReal_le_add

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D.eps_arith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eps_arith

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D.kernel_product_form_L2_of_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kernel_product_form_L2_of_free

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D.novikovKernel_product_form_L2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms novikovKernel_product_form_L2

end MathlibExtTest.Analysis.Scattering.NovikovKernelL2ProductForm3D
