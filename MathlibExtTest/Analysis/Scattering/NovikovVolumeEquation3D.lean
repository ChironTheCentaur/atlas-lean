/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D`

Axiom hygiene checks for the Novikov-type volume equation that gives the 3D CGO data in closed form
from the physical scattering operator.
-/

namespace MathlibExtTest.Analysis.Scattering.NovikovVolumeEquation3D

open MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D

/--
info: 'MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D.isFiniteMeasure_restrict_X' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isFiniteMeasure_restrict_X

/--
info: 'MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D.memLp_two_of_lInf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_two_of_lInf

/--
info: 'MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D.memLp_eta_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_eta_mul

/--
info: 'MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D.memLp_indicator_eta_mul'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_indicator_eta_mul'

/--
info: 'MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D.srcOf_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms srcOf_ae

/--
info: 'MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D.physPot_eq_raw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physPot_eq_raw

/--
info: 'MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D.physPot_lInf_eq_raw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physPot_lInf_eq_raw

/--
info: 'MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D.integrable_green_eta_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_green_eta_mul

/--
info: 'MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D.physPot_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physPot_add

/--
info: 'MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D.physPot_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physPot_sub

/--
info: 'MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D.physPot_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physPot_congr

/--
info: 'MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D.physPotLInf_coeFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physPotLInf_coeFn

/--
info: 'MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D.memLp_physPot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_physPot

/--
info: 'MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D.memLp_physTotal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_physTotal

/--
info: 'MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D.physTotal_ls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physTotal_ls

/--
info: 'MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D.physTotal_eq_of_ls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physTotal_eq_of_ls

/--
info: 'MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D.physTotal_planeWaveL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physTotal_planeWaveL2

/--
info: 'MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D.farField_eq_physTotal_pairing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farField_eq_physTotal_pairing

/--
info: 'MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D.cgoPlaneWave_negVec_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoPlaneWave_negVec_mul

/--
info: 'MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D.halfPhase_mul_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms halfPhase_mul_conj

/--
info: 'MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D.memLp_faddeevSrcFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_faddeevSrcFun

/--
info: 'MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D.memLp_faddeevSrcFun_torus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_faddeevSrcFun_torus

/--
info: 'MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D.faddeevSrc_coeFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faddeevSrc_coeFn

/--
info: 'MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D.faddeevSrc_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faddeevSrc_congr

/--
info: 'MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D.faddeevSrc_cgoWaveR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faddeevSrc_cgoWaveR

/--
info: 'MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D.eq_zero_of_eq_apply_of_norm_lt_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_eq_apply_of_norm_lt_one

/--
info: 'MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D.cgoWaveR_eq_add_faddeevPot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoWaveR_eq_add_faddeevPot

/--
info: 'MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D.eq_cgoWaveR_of_faddeev' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_cgoWaveR_of_faddeev

/--
info: 'MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D.novikov_volume_equation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms novikov_volume_equation

/--
info: 'MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D.cgoPlaneWave_cgoVec1Neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoPlaneWave_cgoVec1Neg

/--
info: 'MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D.cgoScatteringTransform_eq_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoScatteringTransform_eq_integral

/--
info: 'MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D.cgoScatteringTransform_eq_novikov' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoScatteringTransform_eq_novikov

/--
info: 'MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D.physical_diffraction_tomography_novikovLimit_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physical_diffraction_tomography_novikovLimit_3D

end MathlibExtTest.Analysis.Scattering.NovikovVolumeEquation3D
