/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NovikovHEquation3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.NovikovHEquation3D`

Axiom hygiene checks: every theorem of the module depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.NovikovHEquation3D

open MathlibExt.Analysis.Scattering.NovikovHEquation3D

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHEquation3D.inner_lift3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_lift3

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHEquation3D.inner_symm_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_symm_apply

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHEquation3D.cgoPlaneWave_faceVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoPlaneWave_faceVec

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHEquation3D.cgoPlaneWave_negVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoPlaneWave_negVec

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHEquation3D.cgoPlaneWave_negVec_faceVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoPlaneWave_negVec_faceVec

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHEquation3D.horiz_lift3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms horiz_lift3

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHEquation3D.lift3_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lift3_two

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHEquation3D.norm_lift3_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_lift3_sq

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHEquation3D.rate0_re_mul_im' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rate0_re_mul_im

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHEquation3D.rate0_re_sq_sub_im_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rate0_re_sq_sub_im_sq

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHEquation3D.cdot_faceVec_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cdot_faceVec_self

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHEquation3D.continuous_toLp_of_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_toLp_of_continuous

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHEquation3D.continuous_cgoPlaneWaveL2_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_cgoPlaneWaveL2_comp

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHEquation3D.continuous_faceVec_wave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_faceVec_wave

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHEquation3D.continuous_negFaceVec_wave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_negFaceVec_wave

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHEquation3D.norm_cgoPlaneWaveL2_faceVec_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cgoPlaneWaveL2_faceVec_le

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHEquation3D.norm_cgoPlaneWaveL2_negFaceVec_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cgoPlaneWaveL2_negFaceVec_le

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHEquation3D.wavePair_eq_pairCLM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wavePair_eq_pairCLM

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHEquation3D.wavePair_eq_pairFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wavePair_eq_pairFun

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHEquation3D.exists_riesz_pairFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_riesz_pairFun

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHEquation3D.ae_integrableOn_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_integrableOn_kernel

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHEquation3D.novikovQ_ae_eq_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms novikovQ_ae_eq_kernel

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHEquation3D.integral_indicator_mk_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_indicator_mk_mul

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHEquation3D.integral_mul_indicator_mk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mul_indicator_mk

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHEquation3D.memLp_indicator_mk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_indicator_mk

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHEquation3D.indicator_eq_zero_of_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms indicator_eq_zero_of_norm

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHEquation3D.integral_conj_mul_novikovQ_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_conj_mul_novikovQ_eq

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHEquation3D.faceK_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faceK_integrable

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHEquation3D.integral_conj_mul_faceWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_conj_mul_faceWave

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHEquation3D.integral_faceWave_neg_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_faceWave_neg_mul

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHEquation3D.wavePair_eq_of_novikovEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wavePair_eq_of_novikovEq

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHEquation3D.hEquation_hSol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hEquation_hSol

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHEquation3D.growthClass_hSol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms growthClass_hSol

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHEquation3D.hSol_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hSol_unique

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHEquation3D.cgoScatteringTransform_eq_hEquation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoScatteringTransform_eq_hEquation

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHEquation3D.physical_diffraction_tomography_hEquation_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physical_diffraction_tomography_hEquation_3D

end MathlibExtTest.Analysis.Scattering.NovikovHEquation3D
