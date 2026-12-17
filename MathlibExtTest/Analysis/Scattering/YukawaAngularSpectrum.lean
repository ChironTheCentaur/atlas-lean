/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.YukawaAngularSpectrum

/-!
# Tests for `MathlibExt.Analysis.Scattering.YukawaAngularSpectrum`

Axiom hygiene checks for the angular-spectrum (Weyl) representation of the Yukawa kernel
(far-to-near-field estimate, step R2b-2).
-/

namespace MathlibExtTest.Analysis.Scattering.YukawaAngularSpectrum

open MathlibExt.Analysis.Scattering.YukawaAngularSpectrum

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrum.dist3_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dist3_pos

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrum.dist3_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dist3_sq

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrum.transverseRate_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms transverseRate_pos

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrum.transverseRate_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms transverseRate_sq

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrum.integrableOn_inv_sqrt_mul_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrableOn_inv_sqrt_mul_exp

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrum.exp_neg_mul_div_eq_integral_heat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exp_neg_mul_div_eq_integral_heat

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrum.integral_heat1D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_heat1D

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrum.yukawa_eq_integral_heat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms yukawa_eq_integral_heat

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrum.heatKernel3_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms heatKernel3_eq

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrum.heatPrefactor_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms heatPrefactor_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrum.heatKernel3_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms heatKernel3_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrum.integral_heatKernel3_x' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_heatKernel3_x

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrum.norm_heatIntegrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_heatIntegrand

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrum.measurable_heatIntegrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_heatIntegrand

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrum.integrable_heatIntegrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_heatIntegrand

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrum.integral_heatIntegrand_x' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_heatIntegrand_x

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrum.fourier_yukawa' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_yukawa

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrum.integrable_yukawa' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_yukawa

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrum.continuous_yukawa' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_yukawa

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrum.exp_neg_le_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exp_neg_le_inv

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrum.spectrumIntegrand_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spectrumIntegrand_eq

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrum.measurable_spectrumIntegrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_spectrumIntegrand

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrum.integrable_spectrumIntegrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_spectrumIntegrand

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrum.integrable_angularSpectrum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_angularSpectrum

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrum.yukawa_eq_integral_angularSpectrum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms yukawa_eq_integral_angularSpectrum

end MathlibExtTest.Analysis.Scattering.YukawaAngularSpectrum
