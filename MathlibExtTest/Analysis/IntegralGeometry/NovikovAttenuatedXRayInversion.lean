/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.IntegralGeometry.NovikovAttenuatedXRayInversion

namespace MathlibExtTest.Analysis.IntegralGeometry.NovikovAttenuatedXRayInversion

open MathlibExt.Analysis.IntegralGeometry.NovikovAttenuatedXRayInversion

/-- info: 'MathlibExt.Analysis.IntegralGeometry.NovikovAttenuatedXRayInversion.theta_orthonormal_and_measurePreserving_rayFrame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms theta_orthonormal_and_measurePreserving_rayFrame

/-- info: 'MathlibExt.Analysis.IntegralGeometry.NovikovAttenuatedXRayInversion.beamTransform_shift_and_transport_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms beamTransform_shift_and_transport_deriv

/-- info: 'MathlibExt.Analysis.IntegralGeometry.NovikovAttenuatedXRayInversion.beamTransform_sum_opposite_eq_xray' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms beamTransform_sum_opposite_eq_xray

/-- info: 'MathlibExt.Analysis.IntegralGeometry.NovikovAttenuatedXRayInversion.attenuatedXRay_eq_transport_outgoing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms attenuatedXRay_eq_transport_outgoing

/-- info: 'MathlibExt.Analysis.IntegralGeometry.NovikovAttenuatedXRayInversion.radon_fourier_slice_2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms radon_fourier_slice_2D

/-- info: 'MathlibExt.Analysis.IntegralGeometry.NovikovAttenuatedXRayInversion.integral_R2_eq_polar_full_circle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integral_R2_eq_polar_full_circle

/-- info: 'MathlibExt.Analysis.IntegralGeometry.NovikovAttenuatedXRayInversion.integral_R2_eq_polar_half_circle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integral_R2_eq_polar_half_circle

/-- info: 'MathlibExt.Analysis.IntegralGeometry.NovikovAttenuatedXRayInversion.plancherel_R2_of_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms plancherel_R2_of_integrable

/-- info: 'MathlibExt.Analysis.IntegralGeometry.NovikovAttenuatedXRayInversion.radon_fbp_exact_inversion_2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms radon_fbp_exact_inversion_2D

/-- info: 'MathlibExt.Analysis.IntegralGeometry.NovikovAttenuatedXRayInversion.radon_sobolev_L2_isometry_and_holder_stability_2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms radon_sobolev_L2_isometry_and_holder_stability_2D

/-- info: 'MathlibExt.Analysis.IntegralGeometry.NovikovAttenuatedXRayInversion.expRadon_complex_fourier_slice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms expRadon_complex_fourier_slice

/-- info: 'MathlibExt.Analysis.IntegralGeometry.NovikovAttenuatedXRayInversion.periodic_entire_vertical_shift_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms periodic_entire_vertical_shift_integral

/-- info: 'MathlibExt.Analysis.IntegralGeometry.NovikovAttenuatedXRayInversion.tretiak_metz_angular_kernel_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tretiak_metz_angular_kernel_shift

/-- info: 'MathlibExt.Analysis.IntegralGeometry.NovikovAttenuatedXRayInversion.tretiak_metz_notched_ramp_exact_inversion_2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tretiak_metz_notched_ramp_exact_inversion_2D

/-- info: 'MathlibExt.Analysis.IntegralGeometry.NovikovAttenuatedXRayInversion.hilbertTransform_isometry_and_sq_neg_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hilbertTransform_isometry_and_sq_neg_id

/-- info: 'MathlibExt.Analysis.IntegralGeometry.NovikovAttenuatedXRayInversion.novikov_real_trig_kernel_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms novikov_real_trig_kernel_identity

/-- info: 'MathlibExt.Analysis.IntegralGeometry.NovikovAttenuatedXRayInversion.sin_odd_div_sin_eq_sum_cos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sin_odd_div_sin_eq_sum_cos

/-- info: 'MathlibExt.Analysis.IntegralGeometry.NovikovAttenuatedXRayInversion.sin_mul_div_sin_integral_2pi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sin_mul_div_sin_integral_2pi

/-- info: 'MathlibExt.Analysis.IntegralGeometry.NovikovAttenuatedXRayInversion.bukhgeim_novikov_angular_modes_vanish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bukhgeim_novikov_angular_modes_vanish

/-- info: 'MathlibExt.Analysis.IntegralGeometry.NovikovAttenuatedXRayInversion.novikov_exponential_zero_mode_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms novikov_exponential_zero_mode_eq_one

/-- info: 'MathlibExt.Analysis.IntegralGeometry.NovikovAttenuatedXRayInversion.attenuatedXRay_L1_and_attenuation_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms attenuatedXRay_L1_and_attenuation_stability

/-- info: 'MathlibExt.Analysis.IntegralGeometry.NovikovAttenuatedXRayInversion.novikov_attenuated_xray_inversion_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms novikov_attenuated_xray_inversion_capstone

end MathlibExtTest.Analysis.IntegralGeometry.NovikovAttenuatedXRayInversion
