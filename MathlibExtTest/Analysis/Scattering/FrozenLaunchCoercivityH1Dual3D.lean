/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import Mathlib
import MathlibExt.Analysis.Scattering.FrozenLaunchCoercivityH1Dual3D

/-!
# Tests for `FrozenLaunchCoercivityH1Dual3D`
-/

open MeasureTheory Real
open scoped FourierTransform SchwartzMap ComplexConjugate ContDiff
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D
open MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D
open MathlibExt.Analysis.Scattering.FrozenLaunchCoercivityH1Dual3D

/-! ## Smoke tests -/

/-- `φ = f`: the `L²` mass squared is controlled by the `H^{-1/2}` and `H¹` energies. -/
example (f : 𝓢(E3, ℂ)) :
    ‖∫ x, conj (f x) * f x‖ ^ 2 ≤
      (∫ ξ, ‖𝓕 f ξ‖ ^ 2 / jbr ξ) * ((∫ x, ‖f x‖ ^ 2) + ∫ x, ‖fderiv ℝ f x‖ ^ 2) :=
  norm_integral_conj_mul_sq_le f f

/-- The square-root trick on numbers: `X = 2`, `A = 1`, `B = 4`. -/
example : (2 : ℝ) ^ 2 ≤ 1 * 4 :=
  sq_le_mul_of_forall_le (by norm_num) (by norm_num) (by norm_num) fun t ht => by
    rw [le_div_iff₀ two_pos, ← sub_nonneg]
    have : t * 1 + 4 / t - 2 * 2 = (t - 2) ^ 2 / t := by field_simp; ring
    nlinarith [this, div_nonneg (sq_nonneg (t - 2)) ht.le]

/-- The frozen corollary at one frame and bending. -/
example {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (h01 : α₀ ≤ α₁) : ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧
    ∀ α : ℝ → ℝ, BendBounds α₀ α₁ α → ∀ (f φ : 𝓢(E3, ℂ)),
      gaussConst α₀ / 2 / √(1 + frobSq 1) * ‖∫ x, conj (φ x) * f x‖ ^ 2 ≤
        ((∫ x, ‖φ x‖ ^ 2) + ∫ x, ‖fderiv ℝ φ x‖ ^ 2) *
          (∫ z, conj (f z) * launchOp α ψ 1 f z).re := by
  obtain ⟨S₀, hS₀⟩ := exists_launch_cutoff_coercive hα₀ h01
  obtain ⟨ψ, h1, -, -, -, h5⟩ := hS₀ S₀ le_rfl
  exact ⟨ψ, h1, fun α hα f φ => h5 α hα 1 f φ⟩

/-! ## Controls -/

/-- Without its hypothesis the square-root trick is false: `X = 1`, `A = 0`. -/
example : ¬ ∀ X A B : ℝ, 0 ≤ X → 0 ≤ A → 0 ≤ B → X ^ 2 ≤ A * B := by
  intro h
  have := h 1 0 0 (by norm_num) le_rfl le_rfl
  norm_num at this

/-- Each hypothesis of the square-root trick is used. -/
example {X A B : ℝ} (hX : 0 ≤ X) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ t : ℝ, 0 < t → X ≤ (t * A + B / t) / 2) : X ^ 2 ≤ A * B := by
  fail_if_success (clear h; exact sq_le_mul_of_forall_le hX hA hB ‹_›)
  fail_if_success (clear hA; exact sq_le_mul_of_forall_le hX ‹_› hB h)
  exact sq_le_mul_of_forall_le hX hA hB h

/-! ## Axioms -/

/-- info: 'MathlibExt.Analysis.Scattering.FrozenLaunchCoercivityH1Dual3D.integral_norm_sq_mul_fourier_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_norm_sq_mul_fourier_le

/-- info: 'MathlibExt.Analysis.Scattering.FrozenLaunchCoercivityH1Dual3D.norm_integral_conj_mul_sq_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_integral_conj_mul_sq_le

/-- info: 'MathlibExt.Analysis.Scattering.FrozenLaunchCoercivityH1Dual3D.sq_le_mul_of_forall_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sq_le_mul_of_forall_le

/-- info: 'MathlibExt.Analysis.Scattering.FrozenLaunchCoercivityH1Dual3D.exists_launch_cutoff_coercive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_launch_cutoff_coercive
