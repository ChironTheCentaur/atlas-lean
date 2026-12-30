/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import Mathlib
import MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D

/-!
# Tests for `BasePointCutoffFrozenEllipticity3D`
-/

open MeasureTheory Real
open scoped FourierTransform SchwartzMap ComplexConjugate ContDiff
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D
open MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D

/-! ## Controls: each hypothesis is used -/

example {α₀ α₁ S M : ℝ} {α ψ : ℝ → ℝ} (hα : BendBounds α₀ α₁ α) (h : SlopeCutoff S M ψ)
    (hS : 0 ≤ S)
    (hsmall : tailConst α₀ α₁ S M * decayConst (1 / (4 * α₁)) ≤ gaussConst α₀ / 2)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (f : 𝓢(E3, ℂ)) :
    gaussConst α₀ / 2 / √(1 + frobSq A) * ∫ ξ, ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / √(1 + ‖ξ‖ ^ 2) ≤
      (∫ z, conj (f z) * launchOp α ψ A f z).re := by
  fail_if_success
    (clear hsmall
     refine launchOp_elliptic (α₀ := α₀) (α₁ := α₁) (S := S) (M := M) ?_ ?_ ?_ ?_ A f <;>
      assumption)
  fail_if_success
    (clear hα
     refine launchOp_elliptic (α₀ := α₀) (α₁ := α₁) (S := S) (M := M) ?_ ?_ ?_ ?_ A f <;>
      assumption)
  fail_if_success
    (clear h
     refine launchOp_elliptic (α₀ := α₀) (α₁ := α₁) (S := S) (M := M) ?_ ?_ ?_ ?_ A f <;>
      assumption)
  fail_if_success
    (clear hS
     refine launchOp_elliptic (α₀ := α₀) (α₁ := α₁) (S := S) (M := M) ?_ ?_ ?_ ?_ A f <;>
      assumption)
  refine launchOp_elliptic (α₀ := α₀) (α₁ := α₁) (S := S) (M := M) ?_ ?_ ?_ ?_ A f <;>
    assumption

/-- The cut-off must keep some launches: with `ψ = 0` the operator vanishes. -/
example (α : ℝ → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (f : E3 → ℂ) (z : E3) :
    launchOp α (fun _ => 0) A f z = 0 := by simp [launchOp]

/-- So the lower bound is false without `ψ = 1` near `0`, already for one non-zero function. -/
example {α₀ : ℝ} (h0 : 0 < α₀) (α : ℝ → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (f : 𝓢(E3, ℂ))
    (hf : 0 < ∫ ξ, ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / √(1 + ‖ξ‖ ^ 2)) :
    ¬ gaussConst α₀ / 2 / √(1 + frobSq A) * ∫ ξ, ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / √(1 + ‖ξ‖ ^ 2) ≤
      (∫ z, conj (f z) * launchOp α (fun _ => 0) A f z).re := by
  have h1 : (∫ z, conj (f z) * launchOp α (fun _ => 0) A f z) = 0 := by simp [launchOp]
  have h2 := gaussConst_pos h0
  have h3 : 0 ≤ frobSq A := by unfold frobSq; positivity
  rw [h1, Complex.zero_re, not_le]
  positivity

/-! ## The Gaussian is forced -/

/-- For a launch weight `e^{-c l²}` the straightened exponent has the cross term
`(1 - 2 c a) s t`, so `c = 1 / (2 a)` is needed for the line-family form. -/
example (c a s t : ℝ) : c * (s - a * t) ^ 2 + ((s - a * t) * t + a * t ^ 2) =
    c * s ^ 2 + (1 - 2 * c * a) * (s * t) + c * a ^ 2 * t ^ 2 := by ring

/-! ## A bending that depends on the direction -/

theorem bendBounds_example : BendBounds (1 / 2) (3 / 2) fun θ => 1 + Real.cos θ / 2 where
  pos := by norm_num
  cont := by fun_prop
  lo θ := by linarith [Real.neg_one_le_cos θ]
  hi θ := by linarith [Real.cos_le_one θ]

example : ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ ψ 0 = 1 ∧
    ∀ f : 𝓢(E3, ℂ), gaussConst (1 / 2) / 2 / √(1 + frobSq 1) *
        ∫ ξ, ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / √(1 + ‖ξ‖ ^ 2) ≤
      (∫ z, conj (f z) * launchOp (fun θ => 1 + Real.cos θ / 2) ψ 1 f z).re := by
  obtain ⟨S₀, h⟩ := exists_launch_cutoff_elliptic (α₀ := 1 / 2) (α₁ := 3 / 2) (by norm_num)
    (by norm_num)
  obtain ⟨ψ, h1, -, h3, h4, h5⟩ := h (max S₀ 1) (le_max_left _ _)
  refine ⟨ψ, h1, ?_, h3 0 ?_, fun f => h5 _ bendBounds_example 1 f⟩
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (2 * max S₀ 1)) fun l hl => h4 l ?_
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, not_le] at hl
    exact hl.le
  · rw [abs_zero]; exact zero_le_one.trans (le_max_right _ _)

/-! ## Axioms -/

/-- info: 'MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D.norm_fourier_integral_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_fourier_integral_le

/-- info: 'MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D.integral_decayProfile_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_decayProfile_le

/-- info: 'MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D.norm_tail_integral_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_tail_integral_le

/-- info: 'MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D.BendBounds.norm_bpSymbol_sub_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BendBounds.norm_bpSymbol_sub_le

/-- info: 'MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D.BendBounds.gauss_symbol_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BendBounds.gauss_symbol_bounds

/-- info: 'MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D.BendBounds.bpSymbol_re_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BendBounds.bpSymbol_re_lower

/-- info: 'MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D.BendBounds.norm_bpSymbol_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BendBounds.norm_bpSymbol_le

/-- info: 'MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D.launchOp_eq_genOp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms launchOp_eq_genOp

/-- info: 'MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D.launchOp_quadratic_form' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms launchOp_quadratic_form

/-- info: 'MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D.launchOp_elliptic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms launchOp_elliptic

/-- info: 'MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D.exists_slopeCutoff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_slopeCutoff

/-- info: 'MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D.exists_launch_cutoff_elliptic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_launch_cutoff_elliptic
