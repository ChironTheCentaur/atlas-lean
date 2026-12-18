/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D

/-!
# Axiom-Hygiene Tests for `AngularSpectrumEvanescentSuperResolution3D` (Track AA4)

Verifies that every theorem of the angular-spectrum module (propagator and semigroup law,
Helmholtz equation for modes, finite and continuous superpositions, the `L²` propagator and the
Abbe energy limit, `k_eff` cutoff and Tikhonov super-resolution, the two-point minimax bound and
the 3D capstone) depends solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D

open MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.transWave_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms transWave_nonneg

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.evanRate_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms evanRate_eq_zero_iff

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.evanRate_pos_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms evanRate_pos_iff

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.evanRate_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms evanRate_nonneg

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.propRate_mul_evanRate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms propRate_mul_evanRate

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.propRate_sq_sub_evanRate_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms propRate_sq_sub_evanRate_sq

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.axialWave_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms axialWave_sq

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.propagator_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms propagator_eq

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.norm_propagator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_propagator

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.norm_propagator_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_propagator_of_le

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.norm_propagator_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_propagator_le_one

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.norm_propagator_lt_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_propagator_lt_one

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.propagator_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms propagator_ne_zero

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.propagator_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms propagator_add

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.propagator_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms propagator_zero

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.continuous_propagator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms continuous_propagator

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.hasDerivAt_propagator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hasDerivAt_propagator

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.hasDerivAt_deriv_propagator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hasDerivAt_deriv_propagator

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.norm_sq_eq_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_sq_eq_integral

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.memLp_contractive_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms memLp_contractive_mul

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.mulL2_coeFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mulL2_coeFn

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.mulL2_mulL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mulL2_mulL2

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.mulL2_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mulL2_sub

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.norm_sq_mulL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_sq_mulL2

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.norm_mulL2_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_mulL2_le

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.isContractive_propagator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isContractive_propagator

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.fourier_propL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fourier_propL2

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.fourier_propL2_coeFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fourier_propL2_coeFn

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.propL2_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms propL2_add

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.propL2_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms propL2_zero

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.norm_sq_propL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_sq_propL2

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.norm_propL2_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_propL2_sub_le

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.measurableSet_passBand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms measurableSet_passBand

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.tendsto_norm_sq_propL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tendsto_norm_sq_propL2

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.abbe_energy_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms abbe_energy_limit

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.log_div_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms log_div_nonneg

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.le_keff_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms le_keff_iff

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.lt_keff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms lt_keff

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.keff_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms keff_le

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.cutoffRecon_sub_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms cutoffRecon_sub_of_le

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.norm_cutoffRecon_sub_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_cutoffRecon_sub_of_le

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.cutoffRecon_error_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms cutoffRecon_error_le

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.norm_sq_cutoffRecon_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_sq_cutoffRecon_sub_le

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.integral_norm_sq_cutoffRecon_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integral_norm_sq_cutoffRecon_sub_le

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.tikhonovRecon_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tikhonovRecon_sub

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.div_sq_add_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms div_sq_add_le

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.norm_tikhonovRecon_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_tikhonovRecon_sub_le

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.two_point_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms two_point_lower_bound

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.thresholdRecon_error_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms thresholdRecon_error_le

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.minimax_pointwise' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms minimax_pointwise

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.no_resolution_beyond_keff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms no_resolution_beyond_keff

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.norm_mode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_mode

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.tendsto_mode_of_evanescent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tendsto_mode_of_evanescent

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.hasDerivAt_exp_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hasDerivAt_exp_line

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.deriv_deriv_exp_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms deriv_deriv_exp_line

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.mode_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mode_line

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.deriv_deriv_mode_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms deriv_deriv_mode_line

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.deriv_deriv_mode_axial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms deriv_deriv_mode_axial

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.mode_helmholtz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mode_helmholtz

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.deriv_deriv_sum_exp_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms deriv_deriv_sum_exp_line

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.propagator_eq_exp_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms propagator_eq_exp_line

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.wave_helmholtz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms wave_helmholtz

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.integrable_of_le_weight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integrable_of_le_weight

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.one_le_one_add_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms one_le_one_add_norm

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.hasDerivAt_integral_exp_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hasDerivAt_integral_exp_line

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.deriv_deriv_integral_exp_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms deriv_deriv_integral_exp_line

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.continuous_mode_freq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms continuous_mode_freq

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.norm_axialWave_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_axialWave_le

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.field_helmholtz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms field_helmholtz

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.exists_superresolved_frequency' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_superresolved_frequency

/-- info: 'MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D.angularSpectrumEvanescentSuperResolution3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms angularSpectrumEvanescentSuperResolution3D

end MathlibExtTest.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D
