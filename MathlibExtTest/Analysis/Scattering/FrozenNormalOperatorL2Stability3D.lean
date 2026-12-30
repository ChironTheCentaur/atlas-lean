/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.FrozenNormalOperatorL2Stability3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.FrozenNormalOperatorL2Stability3D`
-/

open MathlibExt.Analysis.Scattering.FrozenNormalOperatorL2Stability3D
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D
open MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D
open MathlibExt.Analysis.Scattering.SobolevH2ToSupNormInterp3D
open MeasureTheory Real
open scoped FourierTransform SchwartzMap

/--
info: 'MathlibExt.Analysis.Scattering.FrozenNormalOperatorL2Stability3D.integrable_genKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_genKernel

/--
info: 'MathlibExt.Analysis.Scattering.FrozenNormalOperatorL2Stability3D.fourier_genOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_genOp

/--
info: 'MathlibExt.Analysis.Scattering.FrozenNormalOperatorL2Stability3D.fourier_launchOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_launchOp

/--
info: 'MathlibExt.Analysis.Scattering.FrozenNormalOperatorL2Stability3D.integrable_launchOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_launchOp

/--
info: 'MathlibExt.Analysis.Scattering.FrozenNormalOperatorL2Stability3D.stabConst_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stabConst_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.FrozenNormalOperatorL2Stability3D.launchOp_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms launchOp_stability

/--
info: 'MathlibExt.Analysis.Scattering.FrozenNormalOperatorL2Stability3D.launchOp_add_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms launchOp_add_stability

/--
info: 'MathlibExt.Analysis.Scattering.FrozenNormalOperatorL2Stability3D.launchOp_sup_interp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms launchOp_sup_interp

/--
info: 'MathlibExt.Analysis.Scattering.FrozenNormalOperatorL2Stability3D.launchOp_sup_interp_five' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms launchOp_sup_interp_five

/--
info: 'MathlibExt.Analysis.Scattering.FrozenNormalOperatorL2Stability3D.exists_launch_cutoff_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_launch_cutoff_stability

/-! ## Exponents -/

/-- For `k = 5` the exponent of `‖N f‖_{H^{1/2}}` is above `1/2`. -/
example : (1 / 2 : ℝ) < interpExp (1 / 2) 5 := by rw [interpExp_half_five]; norm_num

/-- Negative control: for `k = 4` it is `4/9`, below `1/2`. -/
example : interpExp (1 / 2) 4 < 1 / 2 := by norm_num [interpExp]

/-! ## The constant -/

/-- With the zero frame, `c₀ = gaussConst α₀ / 2`. -/
example (α₀ : ℝ) : stabConst α₀ 0 = gaussConst α₀ / 2 := by
  simp [stabConst, frobSq]

example : 0 < stabConst 1 1 := stabConst_pos one_pos 1

/-! ## The zero perturbation recovers headline 1 with the constant `2/c₀` -/

example {α₀ α₁ S M : ℝ} {α ψ : ℝ → ℝ} (hα : BendBounds α₀ α₁ α) (h : SlopeCutoff S M ψ)
    (hS : 0 ≤ S)
    (hsmall : tailConst α₀ α₁ S M * decayConst (1 / (4 * α₁)) ≤ gaussConst α₀ / 2)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (f : 𝓢(E3, ℂ)) :
    ∫ ξ, ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / jw ξ ^ (1 / 2 : ℝ) ≤
      (2 / stabConst α₀ A) ^ 2 *
        ∫ ξ, jw ξ ^ (1 / 2 : ℝ) * ‖𝓕 (launchOp α ψ A f + 0) ξ‖ ^ 2 := by
  have h0 : 𝓕 (0 : E3 → ℂ) = 0 := by
    funext ξ; simp [Real.fourier_eq]
  refine launchOp_add_stability hα h hS hsmall A f (integrable_zero _ _ _) ?_ ?_
  · simp [h0]
  · simp only [h0, Pi.zero_apply, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      MeasureTheory.integral_zero]
    refine mul_nonneg (sq_nonneg _) (integral_nonneg fun ξ => ?_)
    exact div_nonneg (by positivity) (Real.rpow_nonneg (jw_pos ξ).le _)
