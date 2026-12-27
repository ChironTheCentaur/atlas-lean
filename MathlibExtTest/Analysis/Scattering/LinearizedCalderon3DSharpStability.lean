/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LinearizedCalderon3DSharpStability

/-!
# Tests and axiom guards for `LinearizedCalderon3DSharpStability` (AH20)

Verifies that every headline theorem in `LinearizedCalderon3DSharpStability` depends strictly
on the standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.LinearizedCalderon3DSharpStability

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedCalderon3DSharpStability.harmMode_laplacian_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms harmMode_laplacian_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedCalderon3DSharpStability.harmMode_radial_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms harmMode_radial_deriv

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedCalderon3DSharpStability.dipoleHhalfRatio_eq_integral_ratio' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dipoleHhalfRatio_eq_integral_ratio

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedCalderon3DSharpStability.dipoleHhalfRatio_sharp_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dipoleHhalfRatio_sharp_bounds

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedCalderon3DSharpStability.dipoleHhalfRatioND_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dipoleHhalfRatioND_bounds

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedCalderon3DSharpStability.ball_harmonic_L2_to_L2_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ball_harmonic_L2_to_L2_failure

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedCalderon3DSharpStability.radialHS3D_not_summable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radialHS3D_not_summable

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedCalderon3DSharpStability.tendsto_radialHS3D_atTop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_radialHS3D_atTop

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedCalderon3DSharpStability.radialHS2D_hasSum_zeta_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radialHS2D_hasSum_zeta_two

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedCalderon3DSharpStability.sqrt_eight_div_pi_lt_zeta_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sqrt_eight_div_pi_lt_zeta_two

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedCalderon3DSharpStability.radial_K1_gram_matrix_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radial_K1_gram_matrix_lower_bound

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedCalderon3DSharpStability.divCondOpND_one_cgoExpNeg_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms divCondOpND_one_cgoExpNeg_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedCalderon3DSharpStability.linearized_calderon_fourier_eq_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linearized_calderon_fourier_eq_ND

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedCalderon3DSharpStability.linearized_calderon_3d_opt_log_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linearized_calderon_3d_opt_log_stability

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedCalderon3DSharpStability.linearized_calderon_3d_sharp_stability_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linearized_calderon_3d_sharp_stability_capstone

#check @linearized_calderon_3d_sharp_stability_capstone
