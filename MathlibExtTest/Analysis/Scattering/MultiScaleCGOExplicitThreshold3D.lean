/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MultiScaleCGOExplicitThreshold3D

/-!
# Tests and axiom guards for `MultiScaleCGOExplicitThreshold3D` (AH32)

Verifies that every theorem in `MultiScaleCGOExplicitThreshold3D` depends strictly on the
standard axioms `[propext, Classical.choice, Quot.sound]`, that the explicit threshold unfolds
to its elementary closed form, and the concrete instance `m = 2`, `α = 6`, `γ = 1 / 10`.
-/

@[expose] public section

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.MultiScaleCGOExplicitThreshold3D
open MathlibExt.Analysis.Scattering.MultiScaleCGOLogExponent3D
open MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D

/--
info: 'MathlibExt.Analysis.Scattering.MultiScaleCGOExplicitThreshold3D.le_exp_of_log_max_one_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms le_exp_of_log_max_one_le

/--
info: 'MathlibExt.Analysis.Scattering.MultiScaleCGOExplicitThreshold3D.level_conditions_of_levelBound_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms level_conditions_of_levelBound_le

/--
info: 'MathlibExt.Analysis.Scattering.MultiScaleCGOExplicitThreshold3D.multiScale_rate_conditions_of_logBound_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multiScale_rate_conditions_of_logBound_le

/--
info: 'MathlibExt.Analysis.Scattering.MultiScaleCGOExplicitThreshold3D.multiScaleThreshold_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multiScaleThreshold_pos

/--
info: 'MathlibExt.Analysis.Scattering.MultiScaleCGOExplicitThreshold3D.le_log_dataLevel_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms le_log_dataLevel_of_le

/--
info: 'MathlibExt.Analysis.Scattering.MultiScaleCGOExplicitThreshold3D.logBound_le_log_dataLevel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms logBound_le_log_dataLevel

/--
info: 'MathlibExt.Analysis.Scattering.MultiScaleCGOExplicitThreshold3D.multiScaleClassThreshold_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multiScaleClassThreshold_pos

/--
info: 'MathlibExt.Analysis.Scattering.MultiScaleCGOExplicitThreshold3D.exp_mul_composedModulus_le_level' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exp_mul_composedModulus_le_level

/--
info: 'MathlibExt.Analysis.Scattering.MultiScaleCGOExplicitThreshold3D.norm_sub_le_multiscale_log_at_level' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_le_multiscale_log_at_level

/--
info: 'MathlibExt.Analysis.Scattering.MultiScaleCGOExplicitThreshold3D.norm_sub_le_multiscale_rate_of_noisy_farField_explicit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_le_multiscale_rate_of_noisy_farField_explicit

/--
info: 'MathlibExt.Analysis.Scattering.MultiScaleCGOExplicitThreshold3D.norm_sub_le_multiscale_rate_recovers_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_le_multiscale_rate_recovers_exists

/--
info: 'MathlibExt.Analysis.Scattering.MultiScaleCGOExplicitThreshold3D.matched_multiscale_upper_explicit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matched_multiscale_upper_explicit

/--
info: 'MathlibExt.Analysis.Scattering.MultiScaleCGOExplicitThreshold3D.matched_multiscale_linear_in_alpha_bracket_3D_explicit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matched_multiscale_linear_in_alpha_bracket_3D_explicit

/--
info: 'MathlibExt.Analysis.Scattering.MultiScaleCGOExplicitThreshold3D.norm_sub_le_multiscale_rate_two_six_tenth_explicit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_le_multiscale_rate_two_six_tenth_explicit

/--
info: 'MathlibExt.Analysis.Scattering.MultiScaleCGOExplicitThreshold3D.multiscale_cgo_explicit_threshold_3D_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multiscale_cgo_explicit_threshold_3D_capstone

/-! ### Closed form and concrete instance `m = 2`, `α = 6`, `γ = 1 / 10` -/

example (m : ℕ) (k R L M α γ D₁ D₂ : ℝ) :
    multiScaleThreshold m k R L M α γ D₁ D₂ =
      k ^ 2 / (4 * Real.pi) *
        Real.exp (-(multiScaleInnerBound m α γ (cutDecay k R L γ)
          (cutScale k R ((L - 2 * R) / 8) γ)
          ((2 : ℝ) ^ (m - 1) * (3 * (R + 2 * ((L - 2 * R) / 8))))
          (L * k ^ 2 * M / Real.pi + 1) k D₁ D₂ ^ (1 + γ))) := rfl

example : multiScaleRateExponent 2 6 (1 / 10) = 2400 / 2057 :=
  multiScaleRateExponent_two_six_tenth.1

example : 1 < multiScaleRateExponent 2 6 (1 / 10) :=
  multiScaleRateExponent_two_six_tenth.2

example : (1 : ℝ) < 2400 / 2057 := by norm_num

example : 0 < multiScaleThreshold 2 1 1 3 1 6 (1 / 10) 1 1 :=
  multiScaleThreshold_pos 2 one_pos 1 3 1 6 (1 / 10) 1 1

example (D₁ D₂ : ℝ) : 0 < multiScaleThreshold 2 2 1 3 5 6 (1 / 10) D₁ D₂ :=
  multiScaleThreshold_pos 2 two_pos 1 3 5 6 (1 / 10) D₁ D₂
