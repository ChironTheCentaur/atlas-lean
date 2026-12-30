/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CkToFourierHkBound3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.CkToFourierHkBound3D`
-/

open MathlibExt.Analysis.Scattering.CkToFourierHkBound3D
open MathlibExt.Analysis.Scattering.SobolevH2ToSupNormInterp3D
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MeasureTheory Real
open scoped FourierTransform SchwartzMap Laplacian

/--
info: 'MathlibExt.Analysis.Scattering.CkToFourierHkBound3D.fourier_laplacian_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_laplacian_apply

/--
info: 'MathlibExt.Analysis.Scattering.CkToFourierHkBound3D.fourier_Lop_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_Lop_apply

/--
info: 'MathlibExt.Analysis.Scattering.CkToFourierHkBound3D.fourier_Lop_iter_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_Lop_iter_apply

/--
info: 'MathlibExt.Analysis.Scattering.CkToFourierHkBound3D.integral_jw_pow_mul_sq_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_jw_pow_mul_sq_eq

/--
info: 'MathlibExt.Analysis.Scattering.CkToFourierHkBound3D.norm_iteratedLineDerivOp_Lop_iter_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_iteratedLineDerivOp_Lop_iter_le

/--
info: 'MathlibExt.Analysis.Scattering.CkToFourierHkBound3D.Lop_iter_apply_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Lop_iter_apply_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CkToFourierHkBound3D.integral_jw_pow_mul_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_jw_pow_mul_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.CkToFourierHkBound3D.norm_le_interp_Ck' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_interp_Ck

/--
info: 'MathlibExt.Analysis.Scattering.CkToFourierHkBound3D.norm_le_Hminushalf_interp_C4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_Hminushalf_interp_C4

/--
info: 'MathlibExt.Analysis.Scattering.CkToFourierHkBound3D.norm_le_Hminusone_interp_C4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_Hminusone_interp_C4

/--
info: 'MathlibExt.Analysis.Scattering.CkToFourierHkBound3D.norm_le_Hminushalf_interp_C6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_Hminushalf_interp_C6

/-! ## Controls -/

/-- The normalisation: `(4π²)⁻¹ (2π)² = 1`, so `Lop` has multiplier exactly `1 + ‖ξ‖²`. -/
example : lapC * (2 * π) ^ 2 = 1 := by
  unfold lapC; field_simp; ring

/-- The constant is not `1`: the Laplacian term costs `3/(4π²) > 0` per step. -/
example : 1 < 1 + 3 * lapC := by
  have : 0 < lapC := by unfold lapC; positivity
  linarith

/-- `m = 1` would give `θ = 0` (no `H^{-a}` information): hence `2 ≤ m`. -/
example (a : ℝ) : interpExp a (2 * ((1 : ℕ) : ℝ)) = 0 := by norm_num [interpExp]

example : interpExp (1 / 2) (2 * ((2 : ℕ) : ℝ)) = 4 / 9 := by norm_num [interpExp]
example : interpExp 1 (2 * ((2 : ℕ) : ℝ)) = 2 / 5 := by norm_num [interpExp]
/-- `θ → 1` as `m → ∞`: at `m = 10`, `a = 1/2`, `θ = 36/41`. -/
example : interpExp (1 / 2) (2 * ((10 : ℕ) : ℝ)) = 36 / 41 := by norm_num [interpExp]

/-- Smoke: `𝓕 (Lop u) = (1 + ‖ξ‖²) 𝓕u` at `ξ = 0` reads `𝓕 (Lop u) 0 = 𝓕 u 0`. -/
example (u : 𝓢(E3, ℂ)) : 𝓕 (Lop u) 0 = 𝓕 u 0 := by
  rw [fourier_Lop_apply]; simp [jw]

/-- Smoke: the zero function meets every hypothesis of headline 1 with `M = 0`. -/
example (R : ℝ) (j : ℕ) :
    ∫ ξ, jw ξ ^ (2 * j) * ‖𝓕 ((0 : 𝓢(E3, ℂ)) : E3 → ℂ) ξ‖ ^ 2 ≤
      volume.real (Metric.closedBall (0 : E3) R) * ((1 + 3 * lapC) ^ j * 0) ^ 2 :=
  integral_jw_pow_mul_sq_le 0 (by simp) (fun k _ x => by simp)
