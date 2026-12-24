/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MultiScaleCGOLogExponent3D

/-!
# Tests and axiom guards for `MultiScaleCGOLogExponent3D` (AH19)

Verifies that every headline theorem in `MultiScaleCGOLogExponent3D` depends strictly on
the standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.MultiScaleCGOLogExponent3D

/--
info: 'MathlibExt.Analysis.Scattering.MultiScaleCGOLogExponent3D.multiScaleRateExponent_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multiScaleRateExponent_one

/--
info: 'MathlibExt.Analysis.Scattering.MultiScaleCGOLogExponent3D.multiScaleRateExponent_strictMono_m' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multiScaleRateExponent_strictMono_m

/--
info: 'MathlibExt.Analysis.Scattering.MultiScaleCGOLogExponent3D.multiScaleRateExponent_two_six_tenth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multiScaleRateExponent_two_six_tenth

/--
info: 'MathlibExt.Analysis.Scattering.MultiScaleCGOLogExponent3D.multiScaleRateExponent_ceil_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multiScaleRateExponent_ceil_ge

/--
info: 'MathlibExt.Analysis.Scattering.MultiScaleCGOLogExponent3D.multiScaleRateExponent_two_m_add_four_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multiScaleRateExponent_two_m_add_four_ge

/--
info: 'MathlibExt.Analysis.Scattering.MultiScaleCGOLogExponent3D.norm_contrastL2_le_multiscale_log_of_fourier_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_contrastL2_le_multiscale_log_of_fourier_bound

/--
info: 'MathlibExt.Analysis.Scattering.MultiScaleCGOLogExponent3D.norm_cgoProductPairing_le_of_noisy_farField_passive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cgoProductPairing_le_of_noisy_farField_passive

/--
info: 'MathlibExt.Analysis.Scattering.MultiScaleCGOLogExponent3D.norm_fourier_sub_le_multiscale_noisy_farField_passive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fourier_sub_le_multiscale_noisy_farField_passive

/--
info: 'MathlibExt.Analysis.Scattering.MultiScaleCGOLogExponent3D.norm_sub_le_multiscale_rate_of_noisy_farField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_le_multiscale_rate_of_noisy_farField

/--
info: 'MathlibExt.Analysis.Scattering.MultiScaleCGOLogExponent3D.matched_multiscale_linear_in_alpha_bracket_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matched_multiscale_linear_in_alpha_bracket_3D

/--
info: 'MathlibExt.Analysis.Scattering.MultiScaleCGOLogExponent3D.multiscale_cgo_log_exponent_3D_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multiscale_cgo_log_exponent_3D_capstone

#check @multiscale_cgo_log_exponent_3D_capstone
