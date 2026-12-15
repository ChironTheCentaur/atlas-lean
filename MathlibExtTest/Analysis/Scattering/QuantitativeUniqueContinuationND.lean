/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.QuantitativeUniqueContinuationND

/-!
# Axiom & Verification Tests for `QuantitativeUniqueContinuationND`

Verifies that all core Track A Step 12 theorems (horizontal-strip & two-variable Hadamard
Three-Lines interpolation, double-strip Paley–Wiener real-`S^{d-1}` → `S^{d-1}_ℂ` continuation,
spatial `L²(X)` CGO wavefield bounds, explicit real-`S^{d-1}` → `L²(ℝᵈ)` logarithmic stability
rate, and matched upper-and-lower capstone across all `d ≥ 3`) depend solely on standard Lean
axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.QuantitativeUniqueContinuationND

open MathlibExt.Analysis.Scattering.QuantitativeUniqueContinuationND

/-- info: 'MathlibExt.Analysis.Scattering.QuantitativeUniqueContinuationND.hadamard_horizontal_strip_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hadamard_horizontal_strip_nonneg

/-- info: 'MathlibExt.Analysis.Scattering.QuantitativeUniqueContinuationND.hadamard_twoVar_horizontal_strip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hadamard_twoVar_horizontal_strip

/-- info: 'MathlibExt.Analysis.Scattering.QuantitativeUniqueContinuationND.norm_sphereComplexMapND_im_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_sphereComplexMapND_im_le

/-- info: 'MathlibExt.Analysis.Scattering.QuantitativeUniqueContinuationND.scatteringAmp_real_sphere_to_complex_stability_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms scatteringAmp_real_sphere_to_complex_stability_ND

/-- info: 'MathlibExt.Analysis.Scattering.QuantitativeUniqueContinuationND.norm_cgoWavefieldOfRemL2ND_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_cgoWavefieldOfRemL2ND_le

/-- info: 'MathlibExt.Analysis.Scattering.QuantitativeUniqueContinuationND.norm_cgoWavefieldL2ND_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_cgoWavefieldL2ND_le

/-- info: 'MathlibExt.Analysis.Scattering.QuantitativeUniqueContinuationND.real_sphere_farField_to_cgoTransform_stability_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms real_sphere_farField_to_cgoTransform_stability_ND

/-- info: 'MathlibExt.Analysis.Scattering.QuantitativeUniqueContinuationND.real_sphere_farField_to_fourier_stability_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms real_sphere_farField_to_fourier_stability_ND

/-- info: 'MathlibExt.Analysis.Scattering.QuantitativeUniqueContinuationND.real_sphere_farField_to_L2_log_rate_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms real_sphere_farField_to_L2_log_rate_ND

/-- info: 'MathlibExt.Analysis.Scattering.QuantitativeUniqueContinuationND.quantitative_real_sphere_continuation_capstone_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms quantitative_real_sphere_continuation_capstone_ND

end MathlibExtTest.Analysis.Scattering.QuantitativeUniqueContinuationND
