/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

public import MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D

/-!
# Angular-spectrum representation of the damped 2D Green function: API checks

Every theorem of `DampedGreenAngularSpectrum2D` uses only the standard axioms.
-/

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.pt_apply_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.pt_apply_zero

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.pt_apply_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.pt_apply_one

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.norm_pt_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.norm_pt_sq

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.pt_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.pt_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.continuous_pt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.continuous_pt

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.transverseRate2D_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.transverseRate2D_pos

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.transverseRate2D_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.transverseRate2D_sq

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.le_transverseRate2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.le_transverseRate2D

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.two_pi_mul_abs_le_transverseRate2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.two_pi_mul_abs_le_transverseRate2D

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.dampedGreen2D_pt_eq_integral_heat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.dampedGreen2D_pt_eq_integral_heat

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.integrable_rexp_neg_mul_sq_norm_R1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.integrable_rexp_neg_mul_sq_norm_R1

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.integral_rexp_neg_mul_sq_norm_R1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.integral_rexp_neg_mul_sq_norm_R1

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.fourier_gaussian_R1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.fourier_gaussian_R1

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.heatKernel2_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.heatKernel2_eq

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.heatPrefactor2_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.heatPrefactor2_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.heatKernel2_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.heatKernel2_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.inv_mul_sqrt_four_pi_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.inv_mul_sqrt_four_pi_mul

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.integral_heatKernel2_x' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.integral_heatKernel2_x

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.norm_heatIntegrand2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.norm_heatIntegrand2

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.measurable_heatIntegrand2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.measurable_heatIntegrand2

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.integrable_heatIntegrand2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.integrable_heatIntegrand2

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.integral_heatIntegrand2_x' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.integral_heatIntegrand2_x

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.fourier_dampedGreen2D_pt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.fourier_dampedGreen2D_pt

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.integrable_dampedGreen2D_pt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.integrable_dampedGreen2D_pt

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.continuous_dampedGreen2D_pt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.continuous_dampedGreen2D_pt

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.spectrumIntegrand2_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.spectrumIntegrand2_eq

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.measurable_spectrumIntegrand2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.measurable_spectrumIntegrand2

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.integrable_spectrumIntegrand2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.integrable_spectrumIntegrand2

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.integrable_angularSpectrum2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.integrable_angularSpectrum2D

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.dampedGreen2D_pt_eq_integral_angularSpectrum2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.dampedGreen2D_pt_eq_integral_angularSpectrum2D

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.norm_angularSpectrum2D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D.norm_angularSpectrum2D_le
