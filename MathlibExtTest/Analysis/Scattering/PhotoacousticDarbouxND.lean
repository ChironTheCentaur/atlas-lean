/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.PhotoacousticDarbouxND

/-!
# Axiom-Hygiene Tests for `PhotoacousticDarbouxND`

Verifies that every declaration of the Darboux / Kirchhoff wave-equation module depends solely on
`[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.PhotoacousticDarbouxND

open MathlibExt.Analysis.Scattering.PhotoacousticDarbouxND

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticDarbouxND.deriv_deriv_comp_quad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms deriv_deriv_comp_quad

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticDarbouxND.laplacian_comp_norm_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_comp_norm_sq

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticDarbouxND.integral_volumeIoiPow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_volumeIoiPow

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticDarbouxND.integral_polar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_polar

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticDarbouxND.sphereMeanD' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sphereMeanD

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticDarbouxND.sphereMeanDD' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sphereMeanDD

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticDarbouxND.continuous_sphere_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_sphere_integral

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticDarbouxND.hasDerivAt_sphereMeanD' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_sphereMeanD

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticDarbouxND.continuous_sphereMeanDD' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_sphereMeanDD

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticDarbouxND.continuous_laplacian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_laplacian

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticDarbouxND.continuous_sphereMean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_sphereMean

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticDarbouxND.exists_gap_of_tsupport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_gap_of_tsupport

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticDarbouxND.sqrtComp_eventuallyEq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sqrtComp_eventuallyEq_zero

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticDarbouxND.contDiff_sqrtComp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_sqrtComp

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticDarbouxND.eventuallyEq_zero_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eventuallyEq_zero_values

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticDarbouxND.setIntegral_Ioi_eq_intervalIntegral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setIntegral_Ioi_eq_intervalIntegral

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticDarbouxND.intervalIntegral_radial_parts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms intervalIntegral_radial_parts

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticDarbouxND.convolution_comm_lsmul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms convolution_comm_lsmul

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticDarbouxND.convolution_laplacian_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms convolution_laplacian_comm

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticDarbouxND.norm_smul_sphere_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_smul_sphere_sq

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticDarbouxND.radial_green' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radial_green

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticDarbouxND.darboux_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms darboux_mul

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticDarbouxND.darboux' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms darboux

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticDarbouxND.deriv_sphereMean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms deriv_sphereMean

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticDarbouxND.deriv_deriv_sphereMean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms deriv_deriv_sphereMean

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticDarbouxND.darboux_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms darboux_deriv

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticDarbouxND.deriv_deriv_mul_sphereMean_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms deriv_deriv_mul_sphereMean_three

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticDarbouxND.deriv_deriv_kirchhoffPressure_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms deriv_deriv_kirchhoffPressure_three

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticDarbouxND.hasFDerivAt_sphere_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_sphere_integral

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticDarbouxND.fderiv_apply_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_apply_self

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticDarbouxND.laplacian_sphereMean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_sphereMean

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticDarbouxND.laplacian_const_mul_sphereMean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_const_mul_sphereMean

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticDarbouxND.kirchhoff_wave_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kirchhoff_wave_three

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticDarbouxND.sphereMean_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sphereMean_zero

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticDarbouxND.kirchhoffPressure_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kirchhoffPressure_zero

end MathlibExtTest.Analysis.Scattering.PhotoacousticDarbouxND
