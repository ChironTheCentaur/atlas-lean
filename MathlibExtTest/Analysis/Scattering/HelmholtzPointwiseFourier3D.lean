/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HelmholtzPointwiseFourier3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.HelmholtzPointwiseFourier3D`

Axiom hygiene checks: every theorem depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.HelmholtzPointwiseFourier3D

open MathlibExt.Analysis.Scattering.HelmholtzPointwiseFourier3D

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzPointwiseFourier3D.boxMeasure_univ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boxMeasure_univ

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzPointwiseFourier3D.eLpNorm_one_box_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_one_box_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzPointwiseFourier3D.eLpNorm_comp_box_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_comp_box_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzPointwiseFourier3D.ae_norm_cgoPlaneWave_le_box' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_norm_cgoPlaneWave_le_box

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzPointwiseFourier3D.eLpNorm_cgoWaveR_box_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_cgoWaveR_box_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzPointwiseFourier3D.eLpNorm_cgoWaveRDeriv_box_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_cgoWaveRDeriv_box_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzPointwiseFourier3D.boxH1Norm_le_of_eLpNorm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boxH1Norm_le_of_eLpNorm_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzPointwiseFourier3D.norm_evalR_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_evalR_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzPointwiseFourier3D.remEps_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms remEps_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzPointwiseFourier3D.remEps_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms remEps_mono

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzPointwiseFourier3D.boxH1Norm_cgoBoxH1_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boxH1Norm_cgoBoxH1_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzPointwiseFourier3D.norm_cgoVec2_re_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cgoVec2_re_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzPointwiseFourier3D.norm_cgoVec1Neg_re_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cgoVec1Neg_re_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzPointwiseFourier3D.cgoVec2_im' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoVec2_im

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzPointwiseFourier3D.cgoVec1Neg_im' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoVec1Neg_im

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzPointwiseFourier3D.cgoH1Bound_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoH1Bound_neg

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzPointwiseFourier3D.cgoH1Bound_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoH1Bound_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzPointwiseFourier3D.boxH1Norm_cgoBoxH1_cgoVec2_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boxH1Norm_cgoBoxH1_cgoVec2_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzPointwiseFourier3D.boxH1Norm_cgoBoxH1_cgoVec1Neg_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boxH1Norm_cgoBoxH1_cgoVec1Neg_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzPointwiseFourier3D.cgoProductPairing_eq_integral'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoProductPairing_eq_integral'

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzPointwiseFourier3D.integral_box_potential_sub_mul_eq_pairing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_box_potential_sub_mul_eq_pairing

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzPointwiseFourier3D.norm_fourier_contrast_le_of_dataDist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fourier_contrast_le_of_dataDist

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzPointwiseFourier3D.norm_fourier_contrast_le_of_dataDist_hyps_consistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fourier_contrast_le_of_dataDist_hyps_consistent

end MathlibExtTest.Analysis.Scattering.HelmholtzPointwiseFourier3D
