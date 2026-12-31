/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import Mathlib
import MathlibExt.Analysis.Scattering.LaunchFormL2Localization3D

/-!
# Tests for `LaunchFormL2Localization3D`
-/

open MeasureTheory Real
open scoped FourierTransform SchwartzMap ComplexConjugate ContDiff
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D
open MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D
open MathlibExt.Analysis.Scattering.FrozenLaunchCoercivityH1Dual3D
open MathlibExt.Analysis.Scattering.LaunchFormL2Localization3D

/-! ## Smoke tests -/

/-- The coercivity applies to the indicator of the unit ball, which is not Schwartz. -/
example {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (h01 : α₀ ≤ α₁) : ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧
    ∀ α : ℝ → ℝ, BendBounds α₀ α₁ α → ∀ φ : 𝓢(E3, ℂ),
      gaussConst α₀ / 2 / √(1 + frobSq 1) *
          ‖∫ x, conj (φ x) * (Metric.ball (0 : E3) 1).indicator (fun _ => (1 : ℂ)) x‖ ^ 2 ≤
        ((∫ x, ‖φ x‖ ^ 2) + ∫ x, ‖fderiv ℝ φ x‖ ^ 2) *
          (∫ z, conj ((Metric.ball (0 : E3) 1).indicator (fun _ => (1 : ℂ)) z) *
            launchOp α ψ 1 ((Metric.ball (0 : E3) 1).indicator fun _ => (1 : ℂ)) z).re := by
  obtain ⟨S₀, hS₀⟩ := exists_launch_cutoff_coercive_L2 hα₀ h01
  obtain ⟨ψ, h1, -, -, -, h5⟩ := hS₀ S₀ le_rfl
  refine ⟨ψ, h1, fun α hα φ => h5 α hα 1 φ _ ?_⟩
  exact memLp_indicator_const 2
    (measurableSet_ball (x := (0 : E3)) (ε := 1)).nullMeasurableSet (1 : ℂ)
    (Or.inr (measure_ball_lt_top (μ := volume)).ne)

/-- The trivial partition `χ = 1` has no commutator: `L = 0`. -/
example {α₀ α₁ : ℝ} {α ψ : ℝ → ℝ} (hα : BendBounds α₀ α₁ α) (hψ : Continuous ψ)
    (h0 : ∀ l, 0 ≤ ψ l) (h1 : ∀ l, ψ l ≤ 1) {u : E3 → ℂ} (hu : MemLp u 2) :
    ∃ C : ℂ, (∫ z, conj (u z) * launchOp α ψ 1 u z) =
        ∑ _j : Unit, (∫ z, conj (((1 : ℝ) : ℂ) * u z) *
          launchOp α ψ 1 (fun y => ((1 : ℝ) : ℂ) * u y) z) + C ∧ ‖C‖ ≤ 0 := by
  obtain ⟨C, hC, hb⟩ := launch_box_localization hα hψ h0 h1 1 hu (ι := Unit)
    (χ := fun _ _ => (1 : ℝ))
    (fun _ => measurable_const) (fun _ => by simp) (L := 0) (fun x y => by simp)
  exact ⟨C, hC, by simpa using hb⟩

/-! ## Controls -/

/-- Without `Σ χ_j² = 1` the partition identity is false: `χ = 2`. -/
example : ¬ ∀ x y : E3,
    1 - ∑ _j : Unit, (2 : ℝ) * 2 = boxDefect (fun (_ : Unit) (_ : E3) => (2 : ℝ)) x y := by
  intro h
  have := h 0 0
  simp [boxDefect] at this
  norm_num at this

/-- Each hypothesis of the identity is used. -/
example {ι : Type*} [Fintype ι] {χ : ι → E3 → ℝ} (hχ : ∀ x, ∑ j, χ j x ^ 2 = 1) (x y : E3) :
    1 - ∑ j, χ j x * χ j y = boxDefect χ x y := by
  fail_if_success (clear hχ; exact one_sub_sum_mul ‹_› x y)
  exact one_sub_sum_mul hχ x y

/-! ## Axioms -/

/-- info: 'MathlibExt.Analysis.Scattering.LaunchFormL2Localization3D.norm_lineForm_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_lineForm_le

/-- info: 'MathlibExt.Analysis.Scattering.LaunchFormL2Localization3D.le_of_forall_schwartz' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms le_of_forall_schwartz

/-- info: 'MathlibExt.Analysis.Scattering.LaunchFormL2Localization3D.exists_launch_cutoff_coercive_L2' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_launch_cutoff_coercive_L2

/-- info: 'MathlibExt.Analysis.Scattering.LaunchFormL2Localization3D.lineForm_eq_sum_add_boxComm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lineForm_eq_sum_add_boxComm

/-- info: 'MathlibExt.Analysis.Scattering.LaunchFormL2Localization3D.norm_boxComm_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_boxComm_le

/-- info: 'MathlibExt.Analysis.Scattering.LaunchFormL2Localization3D.integrable_moment_launch' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integrable_moment_launch

/-- info: 'MathlibExt.Analysis.Scattering.LaunchFormL2Localization3D.launch_box_localization' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms launch_box_localization
