/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SobolevH2ToSupNormInterp3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.SobolevH2ToSupNormInterp3D`
-/

open MathlibExt.Analysis.Scattering.SobolevH2ToSupNormInterp3D
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MeasureTheory Real
open scoped FourierTransform SchwartzMap

/--
info: 'MathlibExt.Analysis.Scattering.SobolevH2ToSupNormInterp3D.integral_jw_inv_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_jw_inv_sq

/--
info: 'MathlibExt.Analysis.Scattering.SobolevH2ToSupNormInterp3D.integral_norm_le_pi_mul_sqrt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_norm_le_pi_mul_sqrt

/--
info: 'MathlibExt.Analysis.Scattering.SobolevH2ToSupNormInterp3D.norm_le_pi_mul_sqrt_sobolevTwo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_pi_mul_sqrt_sobolevTwo

/--
info: 'MathlibExt.Analysis.Scattering.SobolevH2ToSupNormInterp3D.integral_rpow_mul_rpow_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_rpow_mul_rpow_le

/--
info: 'MathlibExt.Analysis.Scattering.SobolevH2ToSupNormInterp3D.jw_sq_mul_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jw_sq_mul_eq

/--
info: 'MathlibExt.Analysis.Scattering.SobolevH2ToSupNormInterp3D.integral_sq_le_interp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_sq_le_interp

/--
info: 'MathlibExt.Analysis.Scattering.SobolevH2ToSupNormInterp3D.norm_le_interp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_interp

/--
info: 'MathlibExt.Analysis.Scattering.SobolevH2ToSupNormInterp3D.norm_le_Hminushalf_interp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_Hminushalf_interp

/--
info: 'MathlibExt.Analysis.Scattering.SobolevH2ToSupNormInterp3D.norm_le_Hminusone_interp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_Hminusone_interp

/--
info: 'MathlibExt.Analysis.Scattering.SobolevH2ToSupNormInterp3D.integral_div_sqrt_jw_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_div_sqrt_jw_le

/--
info: 'MathlibExt.Analysis.Scattering.SobolevH2ToSupNormInterp3D.norm_le_halfWeight_interp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_halfWeight_interp

/--
info: 'MathlibExt.Analysis.Scattering.SobolevH2ToSupNormInterp3D.norm_le_interp_of_cutoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_interp_of_cutoff

/-! ## Smoke tests and controls -/

/-- The exponents of the two instances. -/
example : interpExp (1 / 2) 4 = 4 / 9 := by norm_num [interpExp]

example : interpExp 1 4 = 2 / 5 := by norm_num [interpExp]

/-- Control: at `k = 2` the exponent is `0`, which the theorems exclude (`2 < k`). -/
example (a : ℝ) : interpExp a 2 = 0 := by simp [interpExp]

/-- Control: the value is `π²`, not `π` (so the constant in the sup bound is `π`, not `√π`). -/
example : ∫ ξ : E3, (jw ξ ^ 2)⁻¹ ≠ π := by
  rw [integral_jw_inv_sq.2]
  intro h
  have h1 : π * (π - 1) = 0 := by linarith [h]
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact pi_ne_zero h2
  · linarith [pi_gt_three]

/-- Control: the identity `jw_sq_mul_eq` needs the matched `θ = (k−2)/(k+a)`. For `a = 0`,
`k = 6` that is `2/3`; with `θ = 1/2` instead it fails at `‖ξ‖ = 1`, `z = 1`
(left side `2² = 4`, right side `(2⁶)^{1/2} = 8`). -/
example : ¬ ∀ (ξ : E3) (z : ℝ), 0 ≤ z →
    jw ξ ^ 2 * z = (z / jw ξ ^ (0 : ℝ)) ^ (1 / 2 : ℝ) * (jw ξ ^ (6 : ℝ) * z) ^ (1 / 2 : ℝ) := by
  intro h
  set e : E3 := EuclideanSpace.single 0 1
  have he : jw e = 2 := by simp [jw, e]; norm_num
  have := h e 1 zero_le_one
  rw [he] at this
  have h8 : ((2:ℝ) ^ (6:ℝ)) ^ (1 / 2 : ℝ) = 8 := by
    rw [← Real.rpow_mul (by norm_num)]; norm_num
  simp only [Real.rpow_zero, div_one, Real.one_rpow, mul_one, one_mul, h8] at this
  norm_num at this

/-- Smoke: the headline at a generic Schwartz function. -/
example (u : 𝓢(E3, ℂ)) (x : E3) :
    ‖u x‖ ≤ π * √(∫ ξ, jw ξ ^ 2 * ‖𝓕 (u : E3 → ℂ) ξ‖ ^ 2) :=
  norm_le_pi_mul_sqrt_sobolevTwo u x

example (u : 𝓢(E3, ℂ)) (x : E3) :
    ‖u x‖ ≤ π * (∫ ξ, ‖𝓕 (u : E3 → ℂ) ξ‖ ^ 2 / jw ξ ^ (1 : ℝ)) ^ (1 / 5 : ℝ) *
      (∫ ξ, jw ξ ^ (4 : ℝ) * ‖𝓕 (u : E3 → ℂ) ξ‖ ^ 2) ^ (3 / 10 : ℝ) :=
  norm_le_Hminusone_interp u x
