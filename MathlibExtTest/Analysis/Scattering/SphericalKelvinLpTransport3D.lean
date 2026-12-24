/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.kelvin_one_eq_inversion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.kelvin_one_eq_inversion

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.kelvin_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.kelvin_self

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.norm_kelvin_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.norm_kelvin_one

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.kelvin_one_kelvin_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.kelvin_one_kelvin_one

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.abs_det_inversion_fderiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.abs_det_inversion_fderiv

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.inversion_image_compl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.inversion_image_compl

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.compl_singleton_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.compl_singleton_ae

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.ae_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.ae_ne

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.hasFDerivWithinAt_inversion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.hasFDerivWithinAt_inversion

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.injOn_inversion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.injOn_inversion

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.integral_kelvin_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.integral_kelvin_one

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.lintegral_kelvin_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.lintegral_kelvin_one

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.measurable_kelvin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.measurable_kelvin

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.quasiMeasurePreserving_kelvin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.quasiMeasurePreserving_kelvin

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.kelW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.kelW

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.kel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.kel

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.kelPot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.kelPot

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.kAmp_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.kAmp_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.kAmp_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.kAmp_pos

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.kAmp_mul_kAmp_kelvin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.kAmp_mul_kAmp_kelvin

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.kelW_kelW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.kelW_kelW

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.aestronglyMeasurable_kelW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.aestronglyMeasurable_kelW

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.eLpNorm_kelW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.eLpNorm_kelW

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.eLpNorm_kelPot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.eLpNorm_kelPot

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.eLpNorm_kel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.eLpNorm_kel

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.memLp_kelPot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.memLp_kelPot

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.memLp_kel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.memLp_kel

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.kel_zero_near' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.kel_zero_near

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.isTest_kel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.isTest_kel

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.laplacian_kel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.laplacian_kel

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.setIntegral_kel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.setIntegral_kel

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.rigHomeo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.rigHomeo

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.rigHomeo_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.rigHomeo_apply

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.rigHomeo_symm_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.rigHomeo_symm_apply

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.measurePreserving_rig' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.measurePreserving_rig

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.measurePreserving_rig_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.measurePreserving_rig_symm

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.laplacian_rig' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.laplacian_rig

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.isTest_rig' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.isTest_rig

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.isTest_rig_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.isTest_rig_symm

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.setIntegral_rig' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D.setIntegral_rig
