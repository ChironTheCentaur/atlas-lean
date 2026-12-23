/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D

open MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.sphPhase_eq_flatPhase_kelvin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sphPhase_eq_flatPhase_kelvin

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.flatCLM_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms flatCLM_apply

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.flatPhase_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms flatPhase_eq

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.sum_flatCLM_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_flatCLM_sq

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.sum_flatCLM_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_flatCLM_mul

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.flatExp_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms flatExp_eq

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.hasFDerivAt_flatExp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_flatExp

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.fderiv_flatExp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_flatExp

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.contDiff_flatExp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_flatExp

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.laplacian_flatExp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_flatExp

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.laplacian_flatCGO' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_flatCGO

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.sphExp_eq_flatExp_kelvin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sphExp_eq_flatExp_kelvin

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.laplacian_sphCGO' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_sphCGO

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.laplacian_sphCGO_of_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_sphCGO_of_transport

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.flatTransport_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms flatTransport_const

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.laplacian_sphCGO_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_sphCGO_one

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.flatTransport_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms flatTransport_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.isClosed_sphAnnulus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isClosed_sphAnnulus

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.measurableSet_sphAnnulus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurableSet_sphAnnulus

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.sphAnnulusOpen_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sphAnnulusOpen_subset

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.isOpen_sphAnnulusOpen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isOpen_sphAnnulusOpen

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.L2_norm_sq_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms L2_norm_sq_eq

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.L2_inner_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms L2_inner_eq

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.memLp_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_conj

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.integral_norm_sq_toLp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_norm_sq_toLp

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.norm_integral_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_integral_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.kelvinLinWeight_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kelvinLinWeight_le

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.measurable_kelvinLinWeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_kelvinLinWeight

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.contDiffAt_expWeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiffAt_expWeight

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.notMem_tsupport_of_notMem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms notMem_tsupport_of_notMem

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.laplacian_zero_of_notMem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_zero_of_notMem

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.sph_cgo_rem_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sph_cgo_rem_exists

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.measurable_kAmp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_kAmp

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.measurable_kelvin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_kelvin

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.measurable_sphExp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_sphExp

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.measurable_sphAmp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_sphAmp

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.norm_sphExp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sphExp

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.sphExp_eq_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sphExp_eq_mul

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.contDiffAt_sphExp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiffAt_sphExp

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.contDiffAt_sphAmp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiffAt_sphAmp

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.kAmp_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms kAmp_le

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.kelvin_mem_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kelvin_mem_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.integral_sphCGO_mul_laplacian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_sphCGO_mul_laplacian

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.integrable_of_bdd_on' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_of_bdd_on

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.sph_cgo_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sph_cgo_exists
