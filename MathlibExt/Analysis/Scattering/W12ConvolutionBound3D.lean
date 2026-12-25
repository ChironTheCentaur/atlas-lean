/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib

/-!
# RC1 rung 2: elementary pieces of the convolution bound (3.10) of arXiv 2612.17170v3, n = 3

Paper proof: `board-1215-sidework/RC1-w12-calderon/r2/CONVOLUTION_PROOF.md` (Steps 1-8).
This file holds
Steps 1 and 5 (the latter in a Jensen-formula form that replaces the sublevel estimate):

* `w12_symbol_lower`: at unit scale,
  `|p(y)|² = (t² + w² - 1)² + 4t² ≥ (t² + (w - 1)²)/3 = dist(y, S)²/3`,
  where `t = a·y`, `w = |y - (a·y)a| ≥ 0` and `S` is the zero circle of `p(y) = |y|² - 1 - 2i a·y`.
* `w12_symbol_lower_re`: `|p(y)| ≥ |y|² - 1` in the same coordinates.
* `norm_quad_circleMap`: `‖e^{iθ}² - ρ e^{iθ} + 1‖ = |2cos θ - ρ|` for real `ρ`.
* `circleAverage_log_norm_quad_nonneg`: Jensen's formula gives `0 ≤ ⨍ log ‖z² - ρz + 1‖`
  on the unit circle.
* `circleAverage_posLog_inv_quad_le`: `⨍ log⁺ ‖z² - ρz + 1‖⁻¹ ≤ log (2 + |ρ|)`, uniformly in `ρ`.
* `intervalIntegral_posLog_inv_two_cos_sub_le`: the same as an integral over `θ ∈ [0, 2π]`:
  `∫ log⁺ |2cos θ - ρ|⁻¹ ≤ 2π log (2 + |ρ|)`. This is the input of Step 6.
-/

open Real MeasureTheory Metric

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12ConvolutionBound3D

/-- Step 1: `dist(y, S)² ≤ 3 |p(y)|²` at unit scale, in coordinates `t = a·y`, `w = |y_⊥| ≥ 0`. -/
theorem w12_symbol_lower (t w : ℝ) (hw : 0 ≤ w) :
    t ^ 2 + (w - 1) ^ 2 ≤ 3 * ((t ^ 2 + w ^ 2 - 1) ^ 2 + 4 * t ^ 2) := by
  nlinarith [sq_nonneg (t ^ 2 + w ^ 2 - 1), sq_nonneg t, sq_nonneg (w - 1),
    mul_nonneg hw (sq_nonneg (w - 1)),
    mul_nonneg hw hw, mul_nonneg (mul_nonneg hw hw) (sq_nonneg (w - 1)), sq_nonneg (t * (w - 1)),
    mul_nonneg (sq_nonneg t) hw]

/-- Step 1, second half: `(|y|² - 1)² ≤ |p(y)|²`. -/
theorem w12_symbol_lower_re (t w : ℝ) :
    (t ^ 2 + w ^ 2 - 1) ^ 2 ≤ (t ^ 2 + w ^ 2 - 1) ^ 2 + 4 * t ^ 2 := by
  nlinarith [sq_nonneg t]

/-- The quadratic `z² - ρ z + 1`. On the unit circle its norm is `|2cos θ - ρ|`. -/
noncomputable def quad (ρ : ℝ) (z : ℂ) : ℂ := z ^ 2 - (ρ : ℂ) * z + 1

theorem quad_differentiable (ρ : ℝ) : Differentiable ℂ (quad ρ) := by
  unfold quad; fun_prop

theorem norm_quad_circleMap (ρ θ : ℝ) : ‖quad ρ (circleMap 0 1 θ)‖ = |2 * Real.cos θ - ρ| := by
  -- z² - ρ z + 1 = z (z + z⁻¹ - ρ) = z (2cos θ - ρ), |z| = 1
  have hz : circleMap 0 1 θ = Complex.exp (θ * Complex.I) := by simp [circleMap]
  have key : quad ρ (circleMap 0 1 θ) = circleMap 0 1 θ * ((2 * Real.cos θ - ρ : ℝ) : ℂ) := by
    rw [hz]
    unfold quad
    have e1 : Complex.exp (θ * Complex.I) * Complex.exp (-(θ * Complex.I)) = 1 := by
      rw [← Complex.exp_add]; simp
    have hc : ((2 * Real.cos θ - ρ : ℝ) : ℂ)
        = Complex.exp (θ * Complex.I) + Complex.exp (-(θ * Complex.I)) - ρ := by
      push_cast
      rw [Complex.cos]
      ring_nf
    rw [hc]
    linear_combination (-1 : ℂ) * e1
  rw [key, norm_mul, norm_circleMap_zero, abs_one, one_mul, Complex.norm_real, Real.norm_eq_abs]

theorem norm_quad_le (ρ : ℝ) {z : ℂ} (hz : ‖z‖ = 1) : ‖quad ρ z‖ ≤ 2 + |ρ| := by
  unfold quad
  calc ‖z ^ 2 - (ρ : ℂ) * z + 1‖ ≤ ‖z ^ 2‖ + ‖(ρ : ℂ) * z‖ + ‖(1 : ℂ)‖ := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact norm_sub_le _ _
    _ = 2 + |ρ| := by
        rw [norm_pow, norm_mul, hz, Complex.norm_real, Real.norm_eq_abs, norm_one]; ring

theorem circleIntegrable_log_norm_quad (ρ : ℝ) :
    CircleIntegrable (fun z => Real.log ‖quad ρ z‖) 0 1 :=
  MeromorphicOn.circleIntegrable_log_norm
    (fun z _ => ((quad_differentiable ρ).analyticAt z).meromorphicAt)

theorem circleIntegrable_posLog_norm_quad (ρ : ℝ) :
    CircleIntegrable (fun z => log⁺ ‖quad ρ z‖) 0 1 := by
  apply ContinuousOn.circleIntegrable zero_le_one
  apply Continuous.continuousOn
  exact continuous_posLog.comp (quad_differentiable ρ).continuous.norm

/-- Jensen's formula: the circle average of `log ‖z² - ρz + 1‖` is nonnegative (`quad ρ 0 = 1`). -/
theorem circleAverage_log_norm_quad_nonneg (ρ : ℝ) :
    0 ≤ circleAverage (fun z => Real.log ‖quad ρ z‖) 0 1 := by
  have h0 : quad ρ 0 = 1 := by simp [quad]
  rw [AnalyticOnNhd.circleAverage_log_norm (fun z _ => (quad_differentiable ρ).analyticAt z)
    (by rw [h0]; exact one_ne_zero), h0, norm_one, Real.log_one, add_zero]
  apply finsum_nonneg
  intro u
  by_cases hu : u ∈ closedBall (0 : ℂ) |(1 : ℝ)|
  · apply mul_nonneg
    · exact_mod_cast
        (MeromorphicOn.AnalyticOnNhd.divisor_nonneg
          (fun z _ => (quad_differentiable ρ).analyticAt z)) u
    · rw [mem_closedBall, dist_zero_right, abs_one] at hu
      rw [one_mul, zero_sub, norm_neg]
      rcases eq_or_lt_of_le (norm_nonneg u) with h | h
      · rw [← h, inv_zero, Real.log_zero]
      · exact Real.log_nonneg (one_le_inv_iff₀.mpr ⟨h, hu⟩)
  · have : MeromorphicOn.divisor (quad ρ) (closedBall (0 : ℂ) |(1 : ℝ)|) u = 0 :=
      Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu
    simp [this]

/-- `⨍ log⁺ ‖z² - ρz + 1‖⁻¹ ≤ log (2 + |ρ|)` on the unit circle, uniformly in real `ρ`. -/
theorem circleAverage_posLog_inv_quad_le (ρ : ℝ) :
    circleAverage (fun z => log⁺ ‖quad ρ z‖⁻¹) 0 1 ≤ Real.log (2 + |ρ|) := by
  have hfun : (fun z => log⁺ ‖quad ρ z‖⁻¹)
      = (fun z => log⁺ ‖quad ρ z‖) - (fun z => Real.log ‖quad ρ z‖) := by
    funext z; simp only [Pi.sub_apply]; linarith [Real.posLog_sub_posLog_inv (x := ‖quad ρ z‖)]
  rw [hfun, circleAverage_sub (circleIntegrable_posLog_norm_quad ρ)
    (circleIntegrable_log_norm_quad ρ)]
  have h1 : circleAverage (fun z => log⁺ ‖quad ρ z‖) 0 1 ≤ Real.log (2 + |ρ|) := by
    apply circleAverage_mono_on_of_le_circle (circleIntegrable_posLog_norm_quad ρ)
    intro z hz
    rw [mem_sphere_iff_norm, sub_zero, abs_one] at hz
    rw [Real.posLog_eq_log_max_one (norm_nonneg _)]
    apply Real.log_le_log (by positivity)
    exact max_le (by linarith [abs_nonneg ρ]) (norm_quad_le ρ hz)
  linarith [circleAverage_log_norm_quad_nonneg ρ]

/-- Step 5/6 input as an interval integral: `∫₀^{2π} log⁺ |2cos θ - ρ|⁻¹ dθ ≤ 2π log (2 + |ρ|)`. -/
theorem intervalIntegral_posLog_inv_two_cos_sub_le (ρ : ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, log⁺ |2 * Real.cos θ - ρ|⁻¹ ≤ 2 * π * Real.log (2 + |ρ|) := by
  have h := circleAverage_posLog_inv_quad_le ρ
  rw [circleAverage_def] at h
  simp only [norm_quad_circleMap, smul_eq_mul] at h
  have hpi : 0 < 2 * π := by positivity
  rw [← inv_mul_le_iff₀ hpi]
  simpa [mul_inv] using h

end MathlibExt.Analysis.Scattering.W12ConvolutionBound3D

end
