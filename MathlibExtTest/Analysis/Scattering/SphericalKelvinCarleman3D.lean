/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SphericalKelvinCarleman3D

open MathlibExt.Analysis.Scattering.SphericalKelvinCarleman3D

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCarleman3D.laplacian_comp_linearIsometryEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_comp_linearIsometryEquiv

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCarleman3D.continuous_laplacian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_laplacian

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCarleman3D.laplacian_eq_zero_of_eventuallyEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_eq_zero_of_eventuallyEq

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCarleman3D.eventuallyEq_zero_of_vanish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eventuallyEq_zero_of_vanish

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCarleman3D.integrable_of_vanish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_of_vanish

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCarleman3D.norm_e3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_e3

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCarleman3D.lt_norm_of_abs_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lt_norm_of_abs_inner

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCarleman3D.inner_boxPoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_boxPoint

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCarleman3D.flat_carleman_compact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms flat_carleman_compact

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCarleman3D.norm_ofReal_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_ofReal_exp

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCarleman3D.contDiff_expWeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_expWeight

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCarleman3D.contDiff_inner_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_inner_sub

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCarleman3D.flat_linear_carleman' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms flat_linear_carleman

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCarleman3D.kelvin_one_eq_inversion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kelvin_one_eq_inversion

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCarleman3D.norm_kelvin_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_kelvin_one

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCarleman3D.kAmp_kelvin_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kAmp_kelvin_one

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCarleman3D.kelvinLinWeight_kelvin_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kelvinLinWeight_kelvin_one

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCarleman3D.laplacian_kelvin_complex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_kelvin_complex

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCarleman3D.abs_det_inversion_fderiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_det_inversion_fderiv

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCarleman3D.integral_kelvin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_kelvin

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCarleman3D.sphCarlemanConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sphCarlemanConst_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCarleman3D.eventuallyEq_zero_of_vanish_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eventuallyEq_zero_of_vanish_lt

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCarleman3D.ae_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_ne

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCarleman3D.kelvinLin_carleman_estimate_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kelvinLin_carleman_estimate_free

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinCarleman3D.kelvinLin_carleman_estimate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kelvinLin_carleman_estimate
