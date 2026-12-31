/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import Mathlib
import MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D

/-!
# Tests for `FlatCapRescalingToLaunchOp3D`
-/

open MeasureTheory Set
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D

/-! ## Smoke tests -/

/-- The hypotheses of `exists_capForm_box_coercive` can all hold with `F` not zero, for every
`S ≥ 0`: `r₀ = 1/4`, `r = d = 1`, `η = 1/2`, `x₀ = z₀ = e₂`, `M = ρ₁ = 1`, `h = (8 (S + 1))⁻²`, and
`F` the indicator of the box in the cap. -/
example (S : ℝ) (hS : 0 ≤ S) :
    let x₀ : E3 := EuclideanSpace.single 2 1
    let h : ℝ := (1 / (8 * (S + 1))) ^ 2
    let F : E3 → ℝ := (lensCap x₀ 1 1 (1 / 2) ∩ Metric.closedBall x₀ (1 * √h)).indicator 1
    (1 / 4 + 1 * 1) ^ 2 + (2 * S) ^ 2 * h ≤ ((1 + 1) * 1 - 1 / 2 : ℝ) ^ 2 ∧ 0 < h ∧
      ((2 * S + 2 * 1) / 1) ^ 2 * h ≤ 1 / 2 ∧ 1 + 1 * √h ≤ ‖x₀ + (1 : ℝ) • x₀‖ ∧
      (∀ z ∉ lensCap x₀ 1 1 (1 / 2), F z = 0) ∧ (∀ z, 1 * √h < ‖z - x₀‖ → F z = 0) ∧
      Measurable F ∧ (∀ z, |F z| ≤ 1) ∧ F x₀ = 1 := by
  intro x₀ h F
  have hs : 0 < S + 1 := by linarith
  have hq : √h = 1 / (8 * (S + 1)) := Real.sqrt_sq (by positivity)
  have hq1 : 1 / (8 * (S + 1)) ≤ 1 / 8 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have e1 : (2 * S + 2 * 1) ^ 2 * h = 1 / 16 := by simp only [h]; field_simp; norm_num
  have hh : 0 < h := by positivity
  have e2 : (2 * S) ^ 2 * h ≤ 1 / 16 := by
    rw [← e1]; exact mul_le_mul_of_nonneg_right (by nlinarith) hh.le
  have hn : ‖x₀ + (1 : ℝ) • x₀‖ = 2 := by
    rw [one_smul, ← two_smul ℝ, norm_smul]; simp [x₀]
  have hmem : x₀ ∈ lensCap x₀ 1 1 (1 / 2) ∩ Metric.closedBall x₀ (1 * √h) :=
    ⟨⟨by simp [x₀], by rw [hn]; norm_num⟩, Metric.mem_closedBall_self (by positivity)⟩
  have hcap : MeasurableSet (lensCap x₀ 1 1 (1 / 2)) :=
    (measurableSet_le (f := fun z : E3 => ‖z‖) (g := fun _ => (1 : ℝ)) (by fun_prop)
      (by fun_prop)).inter (measurableSet_lt (f := fun _ => ((1 + 1) * 1 - 1 / 2 : ℝ))
        (g := fun z : E3 => ‖z + (1 : ℝ) • x₀‖) (by fun_prop) (by fun_prop))
  have h0 : ∀ z, z ∉ lensCap x₀ 1 1 (1 / 2) ∩ Metric.closedBall x₀ (1 * √h) → F z = 0 :=
    fun z hz => indicator_of_notMem hz _
  have h1 : ∀ z, z ∈ lensCap x₀ 1 1 (1 / 2) ∩ Metric.closedBall x₀ (1 * √h) → F z = 1 :=
    fun z hz => indicator_of_mem hz _
  refine ⟨by linarith, hh, by rw [div_one, e1]; norm_num, by rw [hn, hq]; linarith,
    fun z hz => h0 z fun hc => hz hc.1,
    fun z hz => h0 z fun hc => absurd (mem_closedBall_iff_norm.1 hc.2) (not_le.2 hz),
    measurable_one.indicator (hcap.inter Metric.isClosed_closedBall.measurableSet),
    fun z => ?_, h1 _ hmem⟩
  by_cases hz : z ∈ lensCap x₀ 1 1 (1 / 2) ∩ Metric.closedBall x₀ (1 * √h)
  · rw [h1 z hz, abs_one]
  · rw [h0 z hz, abs_zero]; exact zero_le_one

/-- The model kernel is not zero, even with a cut-off: at `r = 1`, `X = 1/2` the slope is `0`. -/
example (ψ : ℝ → ℝ) (h0 : ψ 0 = 1) : 0 < wK ψ 1 (1 / 2) := by
  have e : slopeAt 1 (1 / 2) = 0 := by norm_num [slopeAt]
  rw [wK, e, neg_zero, h0]
  positivity

/-! ## Controls -/

/-- The chart is not injective without `0 < p₂`: it does not see the sign of `p₂`. -/
example (h c : ℝ) : chart h c !₂[0, 0, 1] = chart h c !₂[0, 0, -1] ∧
    (!₂[0, 0, 1] : E3) ≠ !₂[0, 0, -1] := by
  refine ⟨by simp [chart, EuclideanSpace.norm_eq, Fin.sum_univ_three], fun hc => ?_⟩
  have := congrArg (fun p : E3 => p 2) hc
  norm_num at this

/-- The full distance of the cap kernel and the tangential distance of the model kernel differ, so
the two kernels are not the same by definition: for `p = e₂`, `p' = 2 e₂` they are `1` and `0`. -/
example : ‖(!₂[0, 0, 2] : E3) - !₂[0, 0, 1]‖ = 1 ∧
    tanSq ((!₂[0, 0, 2] : E3) - !₂[0, 0, 1]) = 0 := by
  constructor
  · rw [EuclideanSpace.norm_eq]; norm_num [Fin.sum_univ_three]
  · simp [tanSq]

/-! ## Axioms -/

/-- info: 'MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D.launchOp_eq_kernel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms launchOp_eq_kernel

/-- info: 'MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D.capK_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms capK_eq

/-- info: 'MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D.capForm_eq_framed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms capForm_eq_framed

/-- info: 'MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D.framed_eq_scaled' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms framed_eq_scaled

/-- info: 'MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D.abs_scaledK_sub_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms abs_scaledK_sub_le

/-- info: 'MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D.integrable_profE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integrable_profE

/-- info: 'MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D.form_eq_launch_add' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms form_eq_launch_add

/-- info: 'MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D.capForm_eq_launchOp_add' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms capForm_eq_launchOp_add

/-- info: 'MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D.integral_scaled_sq_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_scaled_sq_le

/-- info: 'MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D.exists_frame' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_frame

/-- info: 'MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D.inBox_of_ball' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inBox_of_ball

/-- info: 'MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D.exists_capForm_box_coercive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_capForm_box_coercive
