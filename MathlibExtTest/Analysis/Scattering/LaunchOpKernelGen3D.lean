/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import Mathlib
import MathlibExt.Analysis.Scattering.LaunchOpKernelGen3D

/-!
# Tests for `LaunchOpKernelGen3D`
-/

open MeasureTheory Real
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D
open MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D
open MathlibExt.Analysis.Scattering.LaunchFormL2Localization3D
open MathlibExt.Analysis.Scattering.LaunchOpKernelGen3D

/-! ## A non-constant bend, `α(θ) = 1 + cos θ / 2 = β(cos θ, sin θ)`, and a shear frame -/

theorem bendBounds_test : BendBounds (1 / 2) (3 / 2) fun θ => 1 + Real.cos θ / 2 where
  pos := by norm_num
  cont := by fun_prop
  lo θ := by linarith [Real.neg_one_le_cos θ]
  hi θ := by linarith [Real.cos_le_one θ]

/-- The shear frame `[[1, 1], [0, 1]]`, determinant `1`. -/
def shear : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]

theorem det_shear : shear.det = 1 := by simp [shear, Matrix.det_fin_two]

/-- The kernel identity applies to a non-constant bend and a non-diagonal frame. -/
example {S M : ℝ} {ψ : ℝ → ℝ} (hψ : SlopeCutoff S M ψ) (f : SchwartzMap E3 ℂ) (z : E3) :
    launchOp (fun θ => 1 + Real.cos θ / 2) ψ shear f z =
      ∫ y, ((launchKer (fun d => 1 + d.1 / 2) ψ shear (z, y) : ℝ) : ℂ) * f y :=
  launchOp_eq_kernel_gen_schwartz bendBounds_test (fun _ => rfl) (by fun_prop) hψ
    (by rw [det_shear]; norm_num) f z

/-! ## The kernel is not identically zero -/

/-- At `v = (1, 0, 1/2)` with `β ≡ 1/2` and `ψ ≡ 1`, the forward slope is `0` and the forward
half of the kernel is `e^{-1/2}`. -/
theorem halfK_test : halfK (fun _ => 1 / 2) (fun _ => 1) (!₂[1, 0, 1 / 2] : E3) =
    Real.exp (-(1 / 2)) := by
  have ht : tanSq (!₂[1, 0, 1 / 2] : E3) = 1 := by simp [tanSq]
  have hs : slopeG (fun _ => 1 / 2) (!₂[1, 0, 1 / 2] : E3) = 0 := by
    rw [slopeG, ht]; simp
  rw [halfK, hs]; simp

theorem kerOne_test_pos : 0 < kerOne (fun _ => 1 / 2) (fun _ => 1) (!₂[1, 0, 1 / 2] : E3) := by
  have ht : tanSq (!₂[1, 0, 1 / 2] : E3) = 1 := by simp [tanSq]
  rw [kerOne, ht, div_one, halfK_test]
  have : 0 ≤ halfK (negDir fun _ => 1 / 2) (fun _ => 1) (!₂[1, 0, 1 / 2] : E3) := by
    unfold halfK; positivity
  have := Real.exp_pos (-(1 / 2))
  linarith

theorem launchKer_test_ne : launchKer (fun _ => 1 / 2) (fun _ => 1) 1 (0, !₂[1, 0, 1 / 2]) ≠ 0 := by
  have e : frame (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ ((!₂[1, 0, 1 / 2] : E3) - 0) =
      !₂[1, 0, 1 / 2] := by rw [inv_one, sub_zero, frame_one]
  rw [launchKer, e]
  exact mul_ne_zero (by simp) kerOne_test_pos.ne'

/-! ## The cone constant on the shear -/

/-- With `S = 1`, `b = 3/2`, `T = 1` and the shear, `s = 1 + 3 (5/2)²`. -/
example {ψ : ℝ → ℝ} (hS : ∀ l, 1 ≤ |l| → ψ l = 0) {z y : E3}
    (hT : tanSq (frame shear⁻¹ (y - z)) ≤ 1 ^ 2)
    (h : launchKer (fun d => 1 + d.1 / 2) ψ shear (z, y) ≠ 0) :
    InCone (1 + 3 * (1 + 3 / 2 * 1) ^ 2) (y - z) := by
  have hb : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 → |(fun d : ℝ × ℝ => 1 + d.1 / 2) (x, y)| ≤ 3 / 2 := by
    intro x y hxy
    have : |x| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg y]
    simp only
    rw [abs_le] at this ⊢; constructor <;> linarith
  have hf : frobSq shear⁻¹ = 3 := by
    rw [Matrix.inv_def, det_shear]; simp [frobSq, shear, Matrix.adjugate_fin_two]; norm_num
  have := launchKer_inCone hS hb hT zero_le_one h
  rwa [hf] at this

/-! ## Axiom guards -/

/-- info: 'MathlibExt.Analysis.Scattering.LaunchOpKernelGen3D.launchOp_eq_kernel_gen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms launchOp_eq_kernel_gen

/-- info: 'MathlibExt.Analysis.Scattering.LaunchOpKernelGen3D.launchOp_eq_kernel_gen_schwartz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms launchOp_eq_kernel_gen_schwartz

/-- info: 'MathlibExt.Analysis.Scattering.LaunchOpKernelGen3D.launchKer_inCone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms launchKer_inCone

/-- info: 'MathlibExt.Analysis.Scattering.LaunchOpKernelGen3D.map_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms map_frame
