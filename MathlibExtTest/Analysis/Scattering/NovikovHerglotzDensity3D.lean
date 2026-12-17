/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D`

Axiom hygiene checks: every theorem of the module depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.NovikovHerglotzDensity3D

open MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D.farField_eq_zero_of_orth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farField_eq_zero_of_orth

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D.helmholtzVolumeRaw_eq_zero_of_orth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtzVolumeRaw_eq_zero_of_orth

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D.integral_oneX_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_oneX_mul

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D.integral_mul_cgoPlaneWave_eq_zero_of_orth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mul_cgoPlaneWave_eq_zero_of_orth

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D.integral_mul_faddeevPot_of_modes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mul_faddeevPot_of_modes

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D.integral_mul_physPot_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mul_physPot_eq

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D.memLp_faddeevPot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_faddeevPot

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D.memLp_novikovQ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_novikovQ

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D.integral_mul_novikovQ_eq_zero_of_orth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mul_novikovQ_eq_zero_of_orth

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D.supportedOfRestrict_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms supportedOfRestrict_ae

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D.planeWaveL2_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeWaveL2_ae

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D.inner_L2X_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_L2X_eq

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D.mem_closure_herglotzSpan_of_orth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_closure_herglotzSpan_of_orth

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D.memLp_cgoPlaneWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_cgoPlaneWave

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D.cgoPlaneWaveL2_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoPlaneWaveL2_ae

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D.cgoPlaneWaveL2_mem_closure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoPlaneWaveL2_mem_closure

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D.novikovQL2_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms novikovQL2_ae

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D.novikovQL2_mem_closure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms novikovQL2_mem_closure

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D.novikovSolution_mem_closure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms novikovSolution_mem_closure

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D.etaMulL2_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms etaMulL2_ae

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D.norm_etaMulL2_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_etaMulL2_le

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D.integrable_mul_eta_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_mul_eta_mul

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D.norm_pairL2_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_pairL2_le

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D.pairCLM_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pairCLM_apply

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D.physTotalL2_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physTotalL2_ae

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D.norm_srcOf_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_srcOf_le

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D.norm_physTotalL2_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_physTotalL2_le

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D.physTotalCLM_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physTotalCLM_ae

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D.integral_pairing_eq_pairCLM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_pairing_eq_pairCLM

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D.norm_integral_pairing_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_integral_pairing_le

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D.herglotzL2_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms herglotzL2_ae

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D.exists_herglotzL2_of_mem_span' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_herglotzL2_of_mem_span

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D.herglotz_pairing_eq_farFieldData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms herglotz_pairing_eq_farFieldData

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D.pairing_approx_farFieldData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pairing_approx_farFieldData

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D.cgoScatteringTransform_approx_farFieldData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoScatteringTransform_approx_farFieldData

/--
info: 'MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D.exists_contrastDependent_farFieldSum_approx_cgoTransform_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_contrastDependent_farFieldSum_approx_cgoTransform_3D

end MathlibExtTest.Analysis.Scattering.NovikovHerglotzDensity3D
