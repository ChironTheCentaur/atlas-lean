/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.CKMRVContourTools

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Complex-analysis tools for the CKMRV interpolation constructions

Dimension-free tools shared by the `d = 8` and `d = 24` CKMRV modules: dominated parametric
holomorphy of (interval) integrals, rectangle boundary integrals of `(w - p)⁻¹` and the simple-pole
residue formula, primitives on half-strips, and the `q`-expansion of a `1`-periodic holomorphic
function on `ℍ` that vanishes at the cusp.
-/

open Complex Real Filter Topology MeasureTheory
open UpperHalfPlane hiding I
open MathlibExt.Analysis.Fourier.CKMRVContourTools
open scoped Real Topology UpperHalfPlane

noncomputable section

namespace MathlibExt.Analysis.Fourier.CKMRVComplexTools

@[expose] public section

/-! ### Section 1: Universal complex-analysis and parametric-integral tools -/

section ComplexTools

/-- Universal dominated parametric holomorphy via the Cauchy derivative estimate: if `w ↦ f w t`
is holomorphic on `Metric.ball w₀ (2 * r)` and uniformly bounded by an integrable `B t`, then
`w ↦ ∫ t in s, f w t` is complex differentiable at `w₀`. -/
lemma differentiableAt_integral_of_holomorphic_dominated
    {s : Set ℝ} (hs : MeasurableSet s) {w₀ : ℂ} {r : ℝ} (hr : 0 < r)
    {f : ℂ → ℝ → ℂ} {B : ℝ → ℝ}
    (hf_meas : ∀ w ∈ Metric.ball w₀ (2 * r), AEStronglyMeasurable (f w) (volume.restrict s))
    (hf_diff : ∀ t ∈ s, DifferentiableOn ℂ (fun w => f w t) (Metric.ball w₀ (2 * r)))
    (hB_int : IntegrableOn B s volume)
    (hB_le : ∀ w ∈ Metric.ball w₀ (2 * r), ∀ t ∈ s, ‖f w t‖ ≤ B t) :
    DifferentiableAt ℂ (fun w => ∫ t in s, f w t) w₀ := by
  have hB0 : ∀ t ∈ s, 0 ≤ B t := fun t ht =>
    le_trans (norm_nonneg (f w₀ t)) (hB_le w₀ (Metric.mem_ball_self (by linarith)) t ht)
  have hsub : ∀ w ∈ Metric.ball w₀ r, Metric.closedBall w (r / 2) ⊆ Metric.ball w₀ (2 * r) := by
    intro w hw z hz
    rw [Metric.mem_ball] at hw ⊢
    rw [Metric.mem_closedBall] at hz
    calc dist z w₀ ≤ dist z w + dist w w₀ := dist_triangle z w w₀
      _ < r / 2 + r := by linarith
      _ < 2 * r := by linarith
  have hhd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict s) (F := f) (F' := fun w t => deriv (fun z => f z t) w)
    (x₀ := w₀) (s := Metric.ball w₀ r) (bound := fun t => (2 / r) * B t)
    (Metric.ball_mem_nhds w₀ hr)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds w₀ hr) fun w hw =>
      hf_meas w (Metric.ball_subset_ball (by linarith) hw))
    (by
      refine Integrable.mono' hB_int (hf_meas w₀ (Metric.mem_ball_self (by linarith))) ?_
      filter_upwards [ae_restrict_mem hs] with t ht
      exact hB_le w₀ (Metric.mem_ball_self (by linarith)) t ht)
    (by
      have hmeas_deriv : AEStronglyMeasurable
          (fun t => limUnder (𝓝[≠] (0 : ℂ)) (fun h : ℂ => h⁻¹ * (f (w₀ + h) t - f w₀ t)))
          (volume.restrict s) := by
        let seq : ℕ → ℝ → ℂ := fun n t =>
          (((r / ((n : ℝ) + 2) : ℝ) : ℂ))⁻¹ *
            (f (w₀ + ((r / ((n : ℝ) + 2) : ℝ) : ℂ)) t - f w₀ t)
        have hseq_meas : ∀ n, AEStronglyMeasurable (seq n) (volume.restrict s) := by
          intro n
          have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have hmem : w₀ + ((r / ((n : ℝ) + 2) : ℝ) : ℂ) ∈ Metric.ball w₀ (2 * r) := by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
              Real.norm_of_nonneg (by positivity), div_lt_iff₀ hpos]
            nlinarith
          exact aestronglyMeasurable_const.mul
            ((hf_meas _ hmem).sub (hf_meas w₀ (Metric.mem_ball_self (by linarith))))
        refine aestronglyMeasurable_of_tendsto_ae atTop hseq_meas ?_
        filter_upwards [ae_restrict_mem hs] with t ht
        have hd : HasDerivAt (fun z => f z t) (deriv (fun z => f z t) w₀) w₀ :=
          ((hf_diff t ht).differentiableAt
            (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by linarith)))).hasDerivAt
        have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hd
        have hseq_tend : Tendsto (fun n : ℕ => ((r / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
              tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
            have h2 : Tendsto (fun n : ℕ => r / ((n : ℝ) + 2)) atTop (𝓝 0) := by
              simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h1).const_mul r
            simpa only [Function.comp_def, Complex.ofReal_zero] using
              (Complex.continuous_ofReal.tendsto 0).comp h2
          · refine Eventually.of_forall fun n => ?_
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
            positivity
        have hlim := hslope.comp hseq_tend
        have hlim_eq : limUnder (𝓝[≠] (0 : ℂ)) (fun h : ℂ => h⁻¹ * (f (w₀ + h) t - f w₀ t)) =
            deriv (fun z => f z t) w₀ := by
          simpa [smul_eq_mul] using hslope.limUnder_eq
        rw [hlim_eq]
        simpa [seq, Function.comp_def, smul_eq_mul] using hlim
      refine hmeas_deriv.congr ?_
      filter_upwards [ae_restrict_mem hs] with t ht
      have hd : HasDerivAt (fun z => f z t) (deriv (fun z => f z t) w₀) w₀ :=
        ((hf_diff t ht).differentiableAt
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by linarith)))).hasDerivAt
      simpa [smul_eq_mul] using (hasDerivAt_iff_tendsto_slope_zero.mp hd).limUnder_eq)
    (by
      filter_upwards [ae_restrict_mem hs] with t ht w hw
      have hcb : Metric.closedBall w (r / 2) ⊆ Metric.ball w₀ (2 * r) := hsub w hw
      have hdiff_cb : DiffContOnCl ℂ (fun z => f z t) (Metric.ball w (r / 2)) :=
        ((hf_diff t ht).mono (Metric.closure_ball_subset_closedBall.trans hcb)).diffContOnCl
      have hbd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := w) (R := r / 2)
        (C := B t) (by linarith) hdiff_cb fun z hz =>
          hB_le z (hcb (Metric.sphere_subset_closedBall hz)) t ht
      have heq : B t / (r / 2) = (2 / r) * B t := by field_simp
      rwa [heq] at hbd)
    (hB_int.const_mul (2 / r))
    (by
      filter_upwards [ae_restrict_mem hs] with t ht w hw
      exact ((hf_diff t ht).differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) hw))).hasDerivAt)
  exact hhd.2.differentiableAt

/-- Interval-integral corollary of `differentiableAt_integral_of_holomorphic_dominated`. -/
lemma differentiableAt_intervalIntegral_of_holomorphic_dominated
    {a b : ℝ} (hab : a ≤ b) {w₀ : ℂ} {r : ℝ} (hr : 0 < r)
    {f : ℂ → ℝ → ℂ} {C : ℝ}
    (hf_meas : ∀ w ∈ Metric.ball w₀ (2 * r),
      AEStronglyMeasurable (f w) (volume.restrict (Set.Ioc a b)))
    (hf_diff : ∀ t ∈ Set.Ioc a b, DifferentiableOn ℂ (fun w => f w t) (Metric.ball w₀ (2 * r)))
    (hC_le : ∀ w ∈ Metric.ball w₀ (2 * r), ∀ t ∈ Set.Ioc a b, ‖f w t‖ ≤ C) :
    DifferentiableAt ℂ (fun w => ∫ t in a..b, f w t) w₀ := by
  have heq : (fun w => ∫ t in a..b, f w t) = fun w => ∫ t in Set.Ioc a b, f w t := by
    ext w; exact intervalIntegral.integral_of_le hab
  rw [heq]
  exact differentiableAt_integral_of_holomorphic_dominated measurableSet_Ioc hr hf_meas hf_diff
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hC_le

/-- For any `u` in the open first quadrant (`0 < u.re`, `0 < u.im`),
`Complex.log u - Complex.log (-I * u) = π * I / 2`. -/
lemma log_sub_log_neg_I_mul {u : ℂ} (hre : 0 < u.re) (him : 0 < u.im) :
    Complex.log u - Complex.log (-I * u) = π * I / 2 := by
  have hu : u ≠ 0 := fun h => by rw [h, Complex.zero_re] at hre; exact lt_irrefl 0 hre
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hnorm : ‖-I * u‖ = ‖u‖ := by simp
  have harg_u_nonneg : 0 ≤ u.arg := Complex.arg_nonneg_iff.mpr him.le
  have harg_u_ne0 : u.arg ≠ 0 := fun h0 => by
    have hsin := Complex.sin_arg u
    rw [h0, Real.sin_zero] at hsin
    have hpos : 0 < u.im / ‖u‖ := div_pos him hnorm_pos
    linarith
  have harg_u_pos : 0 < u.arg := lt_of_le_of_ne harg_u_nonneg harg_u_ne0.symm
  have harg_u_lt : u.arg < π / 2 := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have harg_ni : (-I * u).arg = u.arg - π / 2 := by
    have heq : -I * u = (‖u‖ : ℂ) *
        (Complex.cos ((u.arg - π / 2 : ℝ) : ℂ) + Complex.sin ((u.arg - π / 2 : ℝ) : ℂ) * I) := by
      have hpol := Complex.norm_mul_cos_add_sin_mul_I u
      have hcos : Complex.cos ((u.arg - π / 2 : ℝ) : ℂ) = Complex.sin (u.arg : ℂ) := by
        rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_sub_pi_div_two]
      have hsin : Complex.sin ((u.arg - π / 2 : ℝ) : ℂ) = -Complex.cos (u.arg : ℂ) := by
        rw [← Complex.ofReal_sin, ← Complex.ofReal_cos, Real.sin_sub_pi_div_two,
          Complex.ofReal_neg]
      rw [hcos, hsin]
      calc -I * u = -I * ((‖u‖ : ℂ) * (Complex.cos (u.arg : ℂ) + Complex.sin (u.arg : ℂ) * I)) := by
            rw [hpol]
        _ = (‖u‖ : ℂ) * (Complex.sin (u.arg : ℂ) + -Complex.cos (u.arg : ℂ) * I) := by
            ring_nf; rw [Complex.I_sq]; ring
    rw [heq]
    exact Complex.arg_mul_cos_add_sin_mul_I hnorm_pos ⟨by linarith, by linarith⟩
  rw [Complex.log, Complex.log, hnorm, harg_ni]
  push_cast
  ring

/-- Counterclockwise boundary rectangle integral of `(w - p)⁻¹` around `[a, b] × [y₁, y₂]`
containing `p` in its open interior equals `2 * π * I`. -/
lemma integral_boundary_rect_inv_sub {a b y₁ y₂ : ℝ} {p : ℂ}
    (ha : a < p.re) (hb : p.re < b) (hy₁ : y₁ < p.im) (hy₂ : p.im < y₂) :
    ((∫ x : ℝ in a..b, ((x : ℂ) + (y₁ : ℂ) * I - p)⁻¹) -
      (∫ x : ℝ in a..b, ((x : ℂ) + (y₂ : ℂ) * I - p)⁻¹) +
      I * (∫ y : ℝ in y₁..y₂, ((b : ℂ) + (y : ℂ) * I - p)⁻¹) -
      I * (∫ y : ℝ in y₁..y₂, ((a : ℂ) + (y : ℂ) * I - p)⁻¹)) = 2 * π * I := by
  have hbot : (∫ x : ℝ in a..b, ((x : ℂ) + (y₁ : ℂ) * I - p)⁻¹) =
      Complex.log (I * ((b : ℂ) + (y₁ : ℂ) * I - p)) -
      Complex.log (I * ((a : ℂ) + (y₁ : ℂ) * I - p)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ =>
        Complex.log (I * ((x : ℂ) + (y₁ : ℂ) * I - p))) (fun x _ => ?_) ?_
    · have hre : 0 < (I * ((x : ℂ) + (y₁ : ℂ) * I - p)).re := by
        simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
          Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          zero_add, mul_zero, add_zero]
        linarith
      have hslit : I * ((x : ℂ) + (y₁ : ℂ) * I - p) ∈ Complex.slitPlane := Or.inl hre
      have hinner : HasDerivAt (fun x : ℝ => I * ((x : ℂ) + (y₁ : ℂ) * I - p)) I x := by
        have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
        simpa using ((h1.add_const ((y₁ : ℂ) * I)).sub_const p).const_mul I
      have hne : (x : ℂ) + (y₁ : ℂ) * I - p ≠ 0 := fun h => by
        have := congrArg Complex.im h; simp at this; linarith
      have hd_eq : ((x : ℂ) + (y₁ : ℂ) * I - p)⁻¹ = (I * ((x : ℂ) + (y₁ : ℂ) * I - p))⁻¹ * I := by
        field_simp [Complex.I_ne_zero, hne]
      rw [hd_eq]
      exact (Complex.hasDerivAt_log hslit).comp x hinner
    · refine ContinuousOn.intervalIntegrable ?_
      refine ((continuous_ofReal.add continuous_const).sub continuous_const).continuousOn.inv₀
        fun x _ h => ?_
      have := congrArg Complex.im h; simp at this; linarith
  have htop : (∫ x : ℝ in a..b, ((x : ℂ) + (y₂ : ℂ) * I - p)⁻¹) =
      Complex.log (-I * ((b : ℂ) + (y₂ : ℂ) * I - p)) -
      Complex.log (-I * ((a : ℂ) + (y₂ : ℂ) * I - p)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ =>
        Complex.log (-I * ((x : ℂ) + (y₂ : ℂ) * I - p))) (fun x _ => ?_) ?_
    · have hre : 0 < (-I * ((x : ℂ) + (y₂ : ℂ) * I - p)).re := by
        simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul,
          one_mul, zero_sub, neg_neg, Complex.sub_im, Complex.add_im, Complex.ofReal_im,
          Complex.mul_im, Complex.ofReal_re, zero_add, mul_zero, add_zero]
        linarith
      have hslit : -I * ((x : ℂ) + (y₂ : ℂ) * I - p) ∈ Complex.slitPlane := Or.inl hre
      have hinner : HasDerivAt (fun x : ℝ => -I * ((x : ℂ) + (y₂ : ℂ) * I - p)) (-I) x := by
        have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
        simpa using ((h1.add_const ((y₂ : ℂ) * I)).sub_const p).const_mul (-I)
      have hne : (x : ℂ) + (y₂ : ℂ) * I - p ≠ 0 := fun h => by
        have := congrArg Complex.im h; simp at this; linarith
      have hd_eq : ((x : ℂ) + (y₂ : ℂ) * I - p)⁻¹ =
          (-I * ((x : ℂ) + (y₂ : ℂ) * I - p))⁻¹ * (-I) := by
        field_simp [Complex.I_ne_zero, hne]
      rw [hd_eq]
      exact (Complex.hasDerivAt_log hslit).comp x hinner
    · refine ContinuousOn.intervalIntegrable ?_
      refine ((continuous_ofReal.add continuous_const).sub continuous_const).continuousOn.inv₀
        fun x _ h => ?_
      have := congrArg Complex.im h; simp at this; linarith
  have hright : I * (∫ y : ℝ in y₁..y₂, ((b : ℂ) + (y : ℂ) * I - p)⁻¹) =
      Complex.log ((b : ℂ) + (y₂ : ℂ) * I - p) -
      Complex.log ((b : ℂ) + (y₁ : ℂ) * I - p) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y : ℝ =>
        Complex.log ((b : ℂ) + (y : ℂ) * I - p)) (fun y _ => ?_) ?_
    · have hre : 0 < ((b : ℂ) + (y : ℂ) * I - p).re := by simp; linarith
      have hslit : (b : ℂ) + (y : ℂ) * I - p ∈ Complex.slitPlane := Or.inl hre
      have hinner : HasDerivAt (fun y : ℝ => (b : ℂ) + (y : ℂ) * I - p) I y := by
        have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
        simpa using ((h1.mul_const I).const_add (b : ℂ)).sub_const p
      rw [mul_comm I]
      exact (Complex.hasDerivAt_log hslit).comp y hinner
    · refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.mul
        (((continuous_const.add (continuous_ofReal.mul continuous_const)).sub
          continuous_const).continuousOn.inv₀ fun y _ h => ?_)
      have := congrArg Complex.re h; simp at this; linarith
  have hleft : I * (∫ y : ℝ in y₁..y₂, ((a : ℂ) + (y : ℂ) * I - p)⁻¹) =
      Complex.log (-((a : ℂ) + (y₂ : ℂ) * I - p)) -
      Complex.log (-((a : ℂ) + (y₁ : ℂ) * I - p)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y : ℝ =>
        Complex.log (-((a : ℂ) + (y : ℂ) * I - p))) (fun y _ => ?_) ?_
    · have hre : 0 < (-((a : ℂ) + (y : ℂ) * I - p)).re := by simp; linarith
      have hslit : -((a : ℂ) + (y : ℂ) * I - p) ∈ Complex.slitPlane := Or.inl hre
      have hinner : HasDerivAt (fun y : ℝ => -((a : ℂ) + (y : ℂ) * I - p)) (-I) y := by
        have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
        have h2 : HasDerivAt (fun y : ℝ => (a : ℂ) + (y : ℂ) * I - p) I y := by
          simpa using ((h1.mul_const I).const_add (a : ℂ)).sub_const p
        have heq : (fun y : ℝ => -((a : ℂ) + (y : ℂ) * I - p)) =
            fun y : ℝ => (-1 : ℂ) * ((a : ℂ) + (y : ℂ) * I - p) := by ext y; ring
        rw [heq]
        simpa using h2.const_mul (-1 : ℂ)
      have hne : (a : ℂ) + (y : ℂ) * I - p ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp at this; linarith
      have hd_eq : I * ((a : ℂ) + (y : ℂ) * I - p)⁻¹ =
          (-((a : ℂ) + (y : ℂ) * I - p))⁻¹ * (-I) := by
        field_simp [hne]
      rw [hd_eq]
      exact (Complex.hasDerivAt_log hslit).comp y hinner
    · refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.mul
        (((continuous_const.add (continuous_ofReal.mul continuous_const)).sub
          continuous_const).continuousOn.inv₀ fun y _ h => ?_)
      have := congrArg Complex.re h; simp at this; linarith
  rw [hbot, htop, hright, hleft]
  set z₁ : ℂ := (b : ℂ) + (y₁ : ℂ) * I - p
  set z₂ : ℂ := (b : ℂ) + (y₂ : ℂ) * I - p
  set z₃ : ℂ := (a : ℂ) + (y₂ : ℂ) * I - p
  set z₄ : ℂ := (a : ℂ) + (y₁ : ℂ) * I - p
  have hc1 : Complex.log (I * z₁) - Complex.log z₁ = π * I / 2 := by
    have h := log_sub_log_neg_I_mul (u := I * z₁) (by simp [z₁]; linarith) (by simp [z₁]; linarith)
    simpa [← mul_assoc, Complex.I_sq] using h
  have hc2 : Complex.log z₂ - Complex.log (-I * z₂) = π * I / 2 :=
    log_sub_log_neg_I_mul (u := z₂) (by simp [z₂]; linarith) (by simp [z₂]; linarith)
  have hc3 : Complex.log (-I * z₃) - Complex.log (-z₃) = π * I / 2 := by
    have h := log_sub_log_neg_I_mul (u := -I * z₃) (by simp [z₃]; linarith) (by simp [z₃]; linarith)
    simpa [← mul_assoc, Complex.I_sq] using h
  have hc4 : Complex.log (-z₄) - Complex.log (I * z₄) = π * I / 2 := by
    have h := log_sub_log_neg_I_mul (u := -z₄) (by simp [z₄]; linarith) (by simp [z₄]; linarith)
    simpa [← mul_assoc, Complex.I_sq] using h
  linear_combination hc1 + hc2 + hc3 + hc4

/-- Counterclockwise boundary rectangle integral of a function `f` with a single simple pole at
`p` inside `(a, b) × (y₁, y₂)` with residue `c` equals `2 * π * I * c`. -/
lemma integral_boundary_rect_eq_residue_of_simple_pole
    {a b y₁ y₂ : ℝ} {V : Set ℂ} {p c : ℂ} {f : ℂ → ℂ}
    (ha : a < p.re) (hb : p.re < b) (hy₁ : y₁ < p.im) (hy₂ : p.im < y₂)
    (hV_open : IsOpen V) (hR_sub : Set.Icc a b ×ℂ Set.Icc y₁ y₂ ⊆ V)
    (hf_diff : DifferentiableOn ℂ f (V \ {p}))
    (hres : ∃ L : ℂ, Tendsto (fun w => f w - c / (w - p)) (𝓝[≠] p) (𝓝 L)) :
    ((∫ x : ℝ in a..b, f ((x : ℂ) + (y₁ : ℂ) * I)) -
      (∫ x : ℝ in a..b, f ((x : ℂ) + (y₂ : ℂ) * I)) +
      I * (∫ y : ℝ in y₁..y₂, f ((b : ℂ) + (y : ℂ) * I)) -
      I * (∫ y : ℝ in y₁..y₂, f ((a : ℂ) + (y : ℂ) * I))) = 2 * π * I * c := by
  obtain ⟨L, hL⟩ := hres
  let g₀ : ℂ → ℂ := fun w => f w - c / (w - p)
  let g : ℂ → ℂ := Function.update g₀ p L
  have hpV : p ∈ V := hR_sub ⟨⟨ha.le, hb.le⟩, ⟨hy₁.le, hy₂.le⟩⟩
  have hg₀_diff : DifferentiableOn ℂ g₀ (V \ {p}) := fun w hw =>
    (hf_diff w hw).sub ((differentiableWithinAt_const c).div
      (differentiableWithinAt_id.sub (differentiableWithinAt_const p)) (sub_ne_zero.mpr hw.2))
  have hg_diff : DifferentiableOn ℂ g V := by
    rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff (hV_open.mem_nhds hpV)]
    exact ⟨hg₀_diff.congr fun w hw => Function.update_of_ne hw.2 L g₀,
      continuousAt_update_same.mpr hL⟩
  have hab : a ≤ b := (ha.trans hb).le
  have hy : y₁ ≤ y₂ := (hy₁.trans hy₂).le
  have hrect_sub : Set.uIcc ((a : ℂ) + (y₁ : ℂ) * I).re ((b : ℂ) + (y₂ : ℂ) * I).re ×ℂ
      Set.uIcc ((a : ℂ) + (y₁ : ℂ) * I).im ((b : ℂ) + (y₂ : ℂ) * I).im ⊆ V := by
    have hre : Set.uIcc ((a : ℂ) + (y₁ : ℂ) * I).re ((b : ℂ) + (y₂ : ℂ) * I).re = Set.Icc a b := by
      simp [Set.uIcc_of_le hab]
    have him :
        Set.uIcc ((a : ℂ) + (y₁ : ℂ) * I).im ((b : ℂ) + (y₂ : ℂ) * I).im = Set.Icc y₁ y₂ := by
      simp [Set.uIcc_of_le hy]
    rw [hre, him]; exact hR_sub
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g
    ((a : ℂ) + (y₁ : ℂ) * I) ((b : ℂ) + (y₂ : ℂ) * I) (hg_diff.mono hrect_sub)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one,
    zero_add, smul_eq_mul] at hcauchy
  have hbot : (∫ x : ℝ in a..b, g ((x : ℂ) + (y₁ : ℂ) * I)) =
      (∫ x : ℝ in a..b, f ((x : ℂ) + (y₁ : ℂ) * I)) -
      c * (∫ x : ℝ in a..b, ((x : ℂ) + (y₁ : ℂ) * I - p)⁻¹) := by
    have hne : ∀ x ∈ Set.uIcc a b, (x : ℂ) + (y₁ : ℂ) * I ≠ p := fun x _ h => by
      have := congrArg Complex.im h; simp at this; linarith
    have hcongr : (∫ x : ℝ in a..b, g ((x : ℂ) + (y₁ : ℂ) * I)) =
        ∫ x : ℝ in a..b, (f ((x : ℂ) + (y₁ : ℂ) * I) - c * ((x : ℂ) + (y₁ : ℂ) * I - p)⁻¹) :=
      intervalIntegral.integral_congr fun x hx => by
        simp only [g, Function.update_of_ne (hne x hx), g₀, div_eq_mul_inv]
    rw [hcongr, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
    · refine ContinuousOn.intervalIntegrable ?_
      refine (hf_diff.continuousOn.comp
        (continuous_ofReal.add continuous_const).continuousOn fun x hx => ?_)
      rw [Set.uIcc_of_le hab] at hx
      exact ⟨hR_sub ⟨by simpa using hx, by simp [hy]⟩, hne x (by rwa [Set.uIcc_of_le hab])⟩
    · refine ContinuousOn.intervalIntegrable ?_
      exact continuousOn_const.mul
        (((continuous_ofReal.add continuous_const).sub continuous_const).continuousOn.inv₀
          fun x hx h => hne x hx (sub_eq_zero.mp h))
  have htop : (∫ x : ℝ in a..b, g ((x : ℂ) + (y₂ : ℂ) * I)) =
      (∫ x : ℝ in a..b, f ((x : ℂ) + (y₂ : ℂ) * I)) -
      c * (∫ x : ℝ in a..b, ((x : ℂ) + (y₂ : ℂ) * I - p)⁻¹) := by
    have hne : ∀ x ∈ Set.uIcc a b, (x : ℂ) + (y₂ : ℂ) * I ≠ p := fun x _ h => by
      have := congrArg Complex.im h; simp at this; linarith
    have hcongr : (∫ x : ℝ in a..b, g ((x : ℂ) + (y₂ : ℂ) * I)) =
        ∫ x : ℝ in a..b, (f ((x : ℂ) + (y₂ : ℂ) * I) - c * ((x : ℂ) + (y₂ : ℂ) * I - p)⁻¹) :=
      intervalIntegral.integral_congr fun x hx => by
        simp only [g, Function.update_of_ne (hne x hx), g₀, div_eq_mul_inv]
    rw [hcongr, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
    · refine ContinuousOn.intervalIntegrable ?_
      refine (hf_diff.continuousOn.comp
        (continuous_ofReal.add continuous_const).continuousOn fun x hx => ?_)
      rw [Set.uIcc_of_le hab] at hx
      exact ⟨hR_sub ⟨by simpa using hx, by simp [hy]⟩, hne x (by rwa [Set.uIcc_of_le hab])⟩
    · refine ContinuousOn.intervalIntegrable ?_
      exact continuousOn_const.mul
        (((continuous_ofReal.add continuous_const).sub continuous_const).continuousOn.inv₀
          fun x hx h => hne x hx (sub_eq_zero.mp h))
  have hright : (∫ y : ℝ in y₁..y₂, g ((b : ℂ) + (y : ℂ) * I)) =
      (∫ y : ℝ in y₁..y₂, f ((b : ℂ) + (y : ℂ) * I)) -
      c * (∫ y : ℝ in y₁..y₂, ((b : ℂ) + (y : ℂ) * I - p)⁻¹) := by
    have hne : ∀ y ∈ Set.uIcc y₁ y₂, (b : ℂ) + (y : ℂ) * I ≠ p := fun y _ h => by
      have := congrArg Complex.re h; simp at this; linarith
    have hcongr : (∫ y : ℝ in y₁..y₂, g ((b : ℂ) + (y : ℂ) * I)) =
        ∫ y : ℝ in y₁..y₂, (f ((b : ℂ) + (y : ℂ) * I) - c * ((b : ℂ) + (y : ℂ) * I - p)⁻¹) :=
      intervalIntegral.integral_congr fun y hy' => by
        simp only [g, Function.update_of_ne (hne y hy'), g₀, div_eq_mul_inv]
    rw [hcongr, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
    · refine ContinuousOn.intervalIntegrable ?_
      refine (hf_diff.continuousOn.comp
        (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn
        fun y hy' => ?_)
      rw [Set.uIcc_of_le hy] at hy'
      exact ⟨hR_sub ⟨by simp [hab], by simpa using hy'⟩, hne y (by rwa [Set.uIcc_of_le hy])⟩
    · refine ContinuousOn.intervalIntegrable ?_
      exact continuousOn_const.mul
        (((continuous_const.add (continuous_ofReal.mul continuous_const)).sub
          continuous_const).continuousOn.inv₀ fun y hy' h => hne y hy' (sub_eq_zero.mp h))
  have hleft : (∫ y : ℝ in y₁..y₂, g ((a : ℂ) + (y : ℂ) * I)) =
      (∫ y : ℝ in y₁..y₂, f ((a : ℂ) + (y : ℂ) * I)) -
      c * (∫ y : ℝ in y₁..y₂, ((a : ℂ) + (y : ℂ) * I - p)⁻¹) := by
    have hne : ∀ y ∈ Set.uIcc y₁ y₂, (a : ℂ) + (y : ℂ) * I ≠ p := fun y _ h => by
      have := congrArg Complex.re h; simp at this; linarith
    have hcongr : (∫ y : ℝ in y₁..y₂, g ((a : ℂ) + (y : ℂ) * I)) =
        ∫ y : ℝ in y₁..y₂, (f ((a : ℂ) + (y : ℂ) * I) - c * ((a : ℂ) + (y : ℂ) * I - p)⁻¹) :=
      intervalIntegral.integral_congr fun y hy' => by
        simp only [g, Function.update_of_ne (hne y hy'), g₀, div_eq_mul_inv]
    rw [hcongr, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
    · refine ContinuousOn.intervalIntegrable ?_
      refine (hf_diff.continuousOn.comp
        (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn
        fun y hy' => ?_)
      rw [Set.uIcc_of_le hy] at hy'
      exact ⟨hR_sub ⟨by simp [hab], by simpa using hy'⟩, hne y (by rwa [Set.uIcc_of_le hy])⟩
    · refine ContinuousOn.intervalIntegrable ?_
      exact continuousOn_const.mul
        (((continuous_const.add (continuous_ofReal.mul continuous_const)).sub
          continuous_const).continuousOn.inv₀ fun y hy' h => hne y hy' (sub_eq_zero.mp h))
  have hinv := integral_boundary_rect_inv_sub ha hb hy₁ hy₂
  rw [hbot, htop, hright, hleft] at hcauchy
  linear_combination hcauchy + c * hinv

/-- Existence of a holomorphic antiderivative on an open half-strip `Ioo a b ×ℂ Ioi y₀`. -/
lemma exists_primitive_on_halfStrip {a b y₀ : ℝ} (hab : a < b) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Set.Ioo a b ×ℂ Set.Ioi y₀)) :
    ∃ H : ℂ → ℂ, ∀ z ∈ Set.Ioo a b ×ℂ Set.Ioi y₀, HasDerivAt H (h z) z := by
  let x₀ : ℝ := (a + b) / 2
  let y₁ : ℝ := y₀ + 1
  have hx₀a : a < x₀ := by simp only [x₀]; linarith
  have hx₀b : x₀ < b := by simp only [x₀]; linarith
  let H : ℂ → ℂ := fun z =>
    (∫ x : ℝ in x₀..z.re, h ((x : ℂ) + (y₁ : ℂ) * I)) +
      I * (∫ y : ℝ in y₁..z.im, h ((z.re : ℂ) + (y : ℂ) * I))
  refine ⟨H, fun z₀ hz₀ => ?_⟩
  have hopen : IsOpen (Set.Ioo a b ×ℂ Set.Ioi y₀) := isOpen_Ioo.reProdIm isOpen_Ioi
  have hcont : ContinuousAt h z₀ := (hh.differentiableAt (hopen.mem_nhds hz₀)).continuousAt
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hopen z₀ hz₀
  have hdiff_eq : ∀ w ∈ Metric.ball z₀ ρ,
      H w - H z₀ = (∫ x : ℝ in z₀.re..w.re, h ((x : ℂ) + (z₀.im : ℂ) * I)) +
        I * (∫ y : ℝ in z₀.im..w.im, h ((w.re : ℂ) + (y : ℂ) * I)) := by
    intro w hw
    have hwΩ : w ∈ Set.Ioo a b ×ℂ Set.Ioi y₀ := hball hw
    have hrect1 : Set.uIcc z₀.re w.re ×ℂ Set.uIcc y₁ z₀.im ⊆ Set.Ioo a b ×ℂ Set.Ioi y₀ := by
      rintro u ⟨hux, huy⟩
      refine ⟨⟨lt_of_lt_of_le (lt_min hz₀.1.1 hwΩ.1.1) hux.1,
          lt_of_le_of_lt hux.2 (max_lt hz₀.1.2 hwΩ.1.2)⟩,
        lt_of_lt_of_le (lt_min (by linarith : y₀ < y₁) hz₀.2) huy.1⟩
    have hc1 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn h
      ((z₀.re : ℂ) + (y₁ : ℂ) * I) ((w.re : ℂ) + (z₀.im : ℂ) * I)
      (hh.mono (by simpa using hrect1))
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
      mul_one, zero_add, smul_eq_mul] at hc1
    have hsplit_x : (∫ x : ℝ in x₀..w.re, h ((x : ℂ) + (y₁ : ℂ) * I)) =
        (∫ x : ℝ in x₀..z₀.re, h ((x : ℂ) + (y₁ : ℂ) * I)) +
        (∫ x : ℝ in z₀.re..w.re, h ((x : ℂ) + (y₁ : ℂ) * I)) := by
      refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
      · refine ContinuousOn.intervalIntegrable ?_
        refine hh.continuousOn.comp (continuous_ofReal.add continuous_const).continuousOn
          fun x (hx : x ∈ Set.uIcc x₀ z₀.re) => ?_
        have hre : ((x : ℂ) + (y₁ : ℂ) * I).re = x := by simp
        exact ⟨⟨hre.symm ▸ lt_of_lt_of_le (lt_min hx₀a hz₀.1.1) hx.1,
          hre.symm ▸ lt_of_le_of_lt hx.2 (max_lt hx₀b hz₀.1.2)⟩, by simp [y₁]⟩
      · refine ContinuousOn.intervalIntegrable ?_
        refine hh.continuousOn.comp (continuous_ofReal.add continuous_const).continuousOn
          fun x (hx : x ∈ Set.uIcc z₀.re w.re) => ?_
        have hre : ((x : ℂ) + (y₁ : ℂ) * I).re = x := by simp
        exact ⟨⟨hre.symm ▸ lt_of_lt_of_le (lt_min hz₀.1.1 hwΩ.1.1) hx.1,
          hre.symm ▸ lt_of_le_of_lt hx.2 (max_lt hz₀.1.2 hwΩ.1.2)⟩, by simp [y₁]⟩
    have hsplit_y : (∫ y : ℝ in y₁..w.im, h ((w.re : ℂ) + (y : ℂ) * I)) =
        (∫ y : ℝ in y₁..z₀.im, h ((w.re : ℂ) + (y : ℂ) * I)) +
        (∫ y : ℝ in z₀.im..w.im, h ((w.re : ℂ) + (y : ℂ) * I)) := by
      refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
      · refine ContinuousOn.intervalIntegrable ?_
        refine hh.continuousOn.comp
          (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn
          fun y (hy : y ∈ Set.uIcc y₁ z₀.im) => ?_
        have him : ((w.re : ℂ) + (y : ℂ) * I).im = y := by simp
        refine ⟨by simpa using hwΩ.1, ?_⟩
        change y₀ < ((w.re : ℂ) + (y : ℂ) * I).im
        rw [him]
        exact lt_of_lt_of_le (lt_min (show y₀ < y₁ by dsimp only [y₁]; linarith) hz₀.2) hy.1
      · refine ContinuousOn.intervalIntegrable ?_
        refine hh.continuousOn.comp
          (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn
          fun y (hy : y ∈ Set.uIcc z₀.im w.im) => ?_
        have him : ((w.re : ℂ) + (y : ℂ) * I).im = y := by simp
        refine ⟨by simpa using hwΩ.1, ?_⟩
        change y₀ < ((w.re : ℂ) + (y : ℂ) * I).im
        rw [him]; exact lt_of_lt_of_le (lt_min hz₀.2 hwΩ.2) hy.1
    simp only [H, hsplit_x, hsplit_y]
    linear_combination hc1
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ_le⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (by linarith)
  refine Metric.eventually_nhds_iff.mpr ⟨min ρ (δ / 2), lt_min hρ (by linarith), fun w hw => ?_⟩
  have hw_ball : w ∈ Metric.ball z₀ ρ := lt_of_lt_of_le hw (min_le_left _ _)
  have hw_d : dist w z₀ < δ / 2 := lt_of_lt_of_le hw (min_le_right _ _)
  have hre_le : |w.re - z₀.re| ≤ ‖w - z₀‖ := by
    simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z₀)
  have him_le : |w.im - z₀.im| ≤ ‖w - z₀‖ := by
    simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - z₀)
  have hlin : h z₀ * (w - z₀) =
      (∫ _x : ℝ in z₀.re..w.re, h z₀) + I * (∫ _y : ℝ in z₀.im..w.im, h z₀) := by
    simp only [intervalIntegral.integral_const, Complex.real_smul]
    have hwz : w - z₀ = ((w.re - z₀.re : ℝ) : ℂ) + I * ((w.im - z₀.im : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [hwz]; ring
  have hsub : H w - H z₀ - h z₀ * (w - z₀) =
      (∫ x : ℝ in z₀.re..w.re, (h ((x : ℂ) + (z₀.im : ℂ) * I) - h z₀)) +
      I * (∫ y : ℝ in z₀.im..w.im, (h ((w.re : ℂ) + (y : ℂ) * I) - h z₀)) := by
    rw [hdiff_eq w hw_ball, hlin]
    have hi1 : IntervalIntegrable (fun x : ℝ => h ((x : ℂ) + (z₀.im : ℂ) * I))
        volume z₀.re w.re := by
      refine ContinuousOn.intervalIntegrable ?_
      refine hh.continuousOn.comp (continuous_ofReal.add continuous_const).continuousOn
        fun x (hx : x ∈ Set.uIcc z₀.re w.re) => ?_
      have hre : ((x : ℂ) + (z₀.im : ℂ) * I).re = x := by simp
      exact ⟨⟨hre.symm ▸ lt_of_lt_of_le (lt_min hz₀.1.1 (hball hw_ball).1.1) hx.1,
        hre.symm ▸ lt_of_le_of_lt hx.2 (max_lt hz₀.1.2 (hball hw_ball).1.2)⟩,
        by simpa using hz₀.2⟩
    have hi2 : IntervalIntegrable (fun y : ℝ => h ((w.re : ℂ) + (y : ℂ) * I))
        volume z₀.im w.im := by
      refine ContinuousOn.intervalIntegrable ?_
      refine hh.continuousOn.comp
        (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn
        fun y (hy : y ∈ Set.uIcc z₀.im w.im) => ?_
      have him : ((w.re : ℂ) + (y : ℂ) * I).im = y := by simp
      refine ⟨by simpa using (hball hw_ball).1, ?_⟩
      change y₀ < ((w.re : ℂ) + (y : ℂ) * I).im
      rw [him]; exact lt_of_lt_of_le (lt_min hz₀.2 (hball hw_ball).2) hy.1
    rw [intervalIntegral.integral_sub hi1 intervalIntegrable_const,
      intervalIntegral.integral_sub hi2 intervalIntegrable_const]
    ring
  rw [smul_eq_mul, mul_comm (w - z₀), hsub]
  have hb1 : ‖∫ x : ℝ in z₀.re..w.re, (h ((x : ℂ) + (z₀.im : ℂ) * I) - h z₀)‖ ≤
      (ε / 2) * |w.re - z₀.re| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    have hdist : dist ((x : ℂ) + (z₀.im : ℂ) * I) z₀ < δ := by
      rw [Complex.dist_eq]
      have hsub' : (x : ℂ) + (z₀.im : ℂ) * I - z₀ = ((x - z₀.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      rw [hsub', Complex.norm_real, Real.norm_eq_abs]
      have hx' : |x - z₀.re| ≤ |w.re - z₀.re| := by
        rw [abs_le]
        rcases le_total z₀.re w.re with hle | hle
        · rw [Set.uIoc_of_le hle] at hx; rcases hx with ⟨hx1, hx2⟩
          rw [abs_of_nonneg (by linarith)]; constructor <;> linarith
        · rw [Set.uIoc_of_ge hle] at hx; rcases hx with ⟨hx1, hx2⟩
          rw [abs_of_nonpos (by linarith)]; constructor <;> linarith
      calc |x - z₀.re| ≤ |w.re - z₀.re| := hx'
        _ ≤ ‖w - z₀‖ := hre_le
        _ = dist w z₀ := (Complex.dist_eq w z₀).symm
        _ < δ / 2 := hw_d
        _ < δ := by linarith
    simpa [Complex.dist_eq] using (hδ_le hdist).le
  have hb2 : ‖∫ y : ℝ in z₀.im..w.im, (h ((w.re : ℂ) + (y : ℂ) * I) - h z₀)‖ ≤
      (ε / 2) * |w.im - z₀.im| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
    have hdist : dist ((w.re : ℂ) + (y : ℂ) * I) z₀ < δ := by
      rw [Complex.dist_eq]
      have hsub' : (w.re : ℂ) + (y : ℂ) * I - z₀ =
          ((w.re - z₀.re : ℝ) : ℂ) + ((y - z₀.im : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp
      rw [hsub']
      have hy' : |y - z₀.im| ≤ |w.im - z₀.im| := by
        rw [abs_le]
        rcases le_total z₀.im w.im with hle | hle
        · rw [Set.uIoc_of_le hle] at hy; rcases hy with ⟨hy1, hy2⟩
          rw [abs_of_nonneg (by linarith)]; constructor <;> linarith
        · rw [Set.uIoc_of_ge hle] at hy; rcases hy with ⟨hy1, hy2⟩
          rw [abs_of_nonpos (by linarith)]; constructor <;> linarith
      calc ‖((w.re - z₀.re : ℝ) : ℂ) + ((y - z₀.im : ℝ) : ℂ) * I‖
          ≤ ‖((w.re - z₀.re : ℝ) : ℂ)‖ + ‖((y - z₀.im : ℝ) : ℂ) * I‖ := norm_add_le _ _
        _ = |w.re - z₀.re| + |y - z₀.im| := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ |w.re - z₀.re| + |w.im - z₀.im| := by linarith
        _ ≤ ‖w - z₀‖ + ‖w - z₀‖ := by linarith
        _ = 2 * dist w z₀ := by rw [Complex.dist_eq]; ring
        _ < δ := by linarith
    simpa [Complex.dist_eq] using (hδ_le hdist).le
  calc ‖(∫ x : ℝ in z₀.re..w.re, (h ((x : ℂ) + (z₀.im : ℂ) * I) - h z₀)) +
        I * (∫ y : ℝ in z₀.im..w.im, (h ((w.re : ℂ) + (y : ℂ) * I) - h z₀))‖
      ≤ ‖∫ x : ℝ in z₀.re..w.re, (h ((x : ℂ) + (z₀.im : ℂ) * I) - h z₀)‖ +
        ‖I * (∫ y : ℝ in z₀.im..w.im, (h ((w.re : ℂ) + (y : ℂ) * I) - h z₀))‖ := norm_add_le _ _
    _ = ‖∫ x : ℝ in z₀.re..w.re, (h ((x : ℂ) + (z₀.im : ℂ) * I) - h z₀)‖ +
        ‖∫ y : ℝ in z₀.im..w.im, (h ((w.re : ℂ) + (y : ℂ) * I) - h z₀)‖ := by
          rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ (ε / 2) * |w.re - z₀.re| + (ε / 2) * |w.im - z₀.im| := by linarith
    _ ≤ (ε / 2) * ‖w - z₀‖ + (ε / 2) * ‖w - z₀‖ := by nlinarith
    _ = ε * ‖w - z₀‖ := by ring

/-- **Global `q`-expansion of a `1`-periodic holomorphic function on `ℍ` vanishing at `i∞`:**
if `g : ℍ → ℂ` is `1`-periodic, holomorphic on `ℍ`, bounded on `{Im τ ≥ 2}`, and satisfies
`g (1/4 + i Y) → 0` as `Y → ∞`, then for every `τ : ℍ`,
`g τ = ∑' n : Set.Ici 1, fourierCoeffAt g 2 _ n.1 * cexp (2 * π * I * n.1 * τ)`. -/
lemma eq_tsum_fourierCoeffAt_of_periodic_vanishing {g : ℍ → ℂ}
    (hg_diff : DifferentiableOn ℂ (g ∘ ofComplex) upperHalfPlaneSet)
    (hg_per : ∀ τ : ℍ, g ((1 : ℝ) +ᵥ τ) = g τ)
    (hg_bdd : ∃ M : ℝ, ∀ τ : ℍ, 2 ≤ τ.im → ‖g τ‖ ≤ M)
    (hg_zero : Tendsto (fun Y : ℝ => g (ofComplex ((1 / 4 : ℂ) + (Y : ℂ) * I))) atTop (𝓝 0))
    (τ : ℍ) :
    g τ = ∑' n : Set.Ici 1,
      fourierCoeffAt g 2 (by norm_num) n.1 * cexp (2 * π * I * (n.1 : ℂ) * (τ : ℂ)) := by
  have hg_perZ : ∀ (m : ℤ) (z : ℍ), g ((m : ℝ) +ᵥ z) = g z := by
    intro m
    induction m using Int.induction_on with
    | zero => intro z; simp
    | succ k ih =>
      intro z
      have h : ((((k : ℤ) + 1 : ℤ) : ℝ) +ᵥ z : ℍ) = (1 : ℝ) +ᵥ (((k : ℤ) : ℝ) +ᵥ z) := by
        apply UpperHalfPlane.ext; simp [UpperHalfPlane.coe_vadd]; ring
      rw [h, hg_per, ih]
    | pred k ih =>
      intro z
      have h : (1 : ℝ) +ᵥ (((-(k : ℤ) - 1 : ℤ) : ℝ) +ᵥ z : ℍ) = ((-(k : ℤ) : ℤ) : ℝ) +ᵥ z := by
        apply UpperHalfPlane.ext; simp [UpperHalfPlane.coe_vadd]; ring
      rw [← hg_per, h, ih]
  have hlog_im : ∀ {q : ℂ}, q ≠ 0 → ‖q‖ < 1 → 0 < (Complex.log q / (2 * π * I)).im := by
    intro q hq hq1
    have hdiv : Complex.log q / (2 * π * I) =
        ((Complex.arg q / (2 * π) : ℝ) : ℂ) + ((-Real.log ‖q‖ / (2 * π) : ℝ) : ℂ) * I := by
      rw [Complex.log]
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp [hpi, Complex.I_ne_zero]; ring_nf; rw [Complex.I_sq]; ring
    rw [hdiv]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
    have hlog_neg : Real.log ‖q‖ < 0 := Real.log_neg (norm_pos_iff.mpr hq) hq1
    exact div_pos (neg_pos.mpr hlog_neg) Real.two_pi_pos
  have hG_cexp : ∀ z : ℍ, g (ofComplex (Complex.log (cexp (2 * π * I * (z : ℂ))) /
      (2 * π * I))) = g z := by
    intro z
    have hnorm : ‖cexp (2 * π * I * (z : ℂ))‖ < 1 := by
      rw [Complex.norm_exp]
      have hre : (2 * (π : ℂ) * I * (z : ℂ)).re = -2 * π * z.im := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [hre, Real.exp_lt_one_iff]
      nlinarith [Real.pi_pos, z.im_pos]
    have him := hlog_im (Complex.exp_ne_zero _) hnorm
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp
      (Complex.exp_log (Complex.exp_ne_zero (2 * π * I * (z : ℂ))))
    have hpt : ofComplex (Complex.log (cexp (2 * π * I * (z : ℂ))) / (2 * π * I)) =
        (m : ℝ) +ᵥ z := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos him, UpperHalfPlane.coe_mk,
        UpperHalfPlane.coe_vadd, hm]
      have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      push_cast; field_simp [h2pi]; ring
    rw [hpt, hg_perZ]
  let G : ℂ → ℂ := fun q =>
    if q = 0 then 0 else g (ofComplex (Complex.log q / (2 * π * I)))
  have hG_diff_punct : DifferentiableOn ℂ G (Metric.ball 0 1 \ {0}) := by
    intro q₀ ⟨hq₀_ball, hq₀_ne⟩
    have hq₀_ne' : q₀ ≠ 0 := hq₀_ne
    have hq₀_lt : ‖q₀‖ < 1 := by simpa using hq₀_ball
    by_cases hslit : q₀ ∈ Complex.slitPlane
    · have hopen_slit : IsOpen (Metric.ball (0 : ℂ) 1 ∩ Complex.slitPlane) :=
        Metric.isOpen_ball.inter Complex.isOpen_slitPlane
      have hmem : q₀ ∈ Metric.ball (0 : ℂ) 1 ∩ Complex.slitPlane := ⟨hq₀_ball, hslit⟩
      have hd1 : DifferentiableAt ℂ (fun q => Complex.log q / (2 * π * I)) q₀ :=
        (Complex.differentiableAt_log hslit).div_const _
      have hd2 : DifferentiableAt ℂ (g ∘ ofComplex) (Complex.log q₀ / (2 * π * I)) :=
        hg_diff.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds (hlog_im hq₀_ne' hq₀_lt))
      have hev : G =ᶠ[𝓝 q₀] fun q => (g ∘ ofComplex) (Complex.log q / (2 * π * I)) := by
        filter_upwards [hopen_slit.mem_nhds hmem] with q hq
        have hq0 : q ≠ 0 := Complex.slitPlane_ne_zero hq.2
        simp [G, hq0]
      exact ((hd2.comp q₀ hd1).congr_of_eventuallyEq hev).differentiableWithinAt
    · have hneg_slit : -q₀ ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff] at hslit ⊢
        push Not at hslit
        left
        have hre_neg : q₀.re < 0 := lt_of_le_of_ne hslit.1 fun h0 =>
          hq₀_ne' (Complex.ext h0 hslit.2)
        simpa using hre_neg
      have hopen_neg : IsOpen (Metric.ball (0 : ℂ) 1 ∩ {q : ℂ | -q ∈ Complex.slitPlane}) :=
        Metric.isOpen_ball.inter (Complex.isOpen_slitPlane.preimage continuous_neg)
      have hmem : q₀ ∈ Metric.ball (0 : ℂ) 1 ∩ {q : ℂ | -q ∈ Complex.slitPlane} :=
        ⟨hq₀_ball, hneg_slit⟩
      have him_neg : 0 < ((Complex.log (-q₀) + π * I) / (2 * π * I)).im := by
        have heq_im : ((Complex.log (-q₀) + π * I) / (2 * π * I)).im =
            (Complex.log (-q₀) / (2 * π * I)).im := by
          have h1 : (Complex.log (-q₀) + π * I) / (2 * π * I) =
              Complex.log (-q₀) / (2 * π * I) + (1 / 2 : ℝ) := by
            have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
            field_simp [h2pi]; push_cast; ring
          rw [h1]; simp
        rw [heq_im]
        exact hlog_im (neg_ne_zero.mpr hq₀_ne') (by simpa using hq₀_lt)
      have hd1 : DifferentiableAt ℂ (fun q => (Complex.log (-q) + π * I) / (2 * π * I)) q₀ :=
        (((Complex.differentiableAt_log hneg_slit).comp q₀ differentiableAt_id.neg).add_const
          _).div_const _
      have hd2 : DifferentiableAt ℂ (g ∘ ofComplex)
          ((Complex.log (-q₀) + π * I) / (2 * π * I)) :=
        hg_diff.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds him_neg)
      have hev : G =ᶠ[𝓝 q₀] fun q =>
          (g ∘ ofComplex) ((Complex.log (-q) + π * I) / (2 * π * I)) := by
        filter_upwards [hopen_neg.mem_nhds hmem] with q hq
        have hq0 : q ≠ 0 := neg_ne_zero.mp (Complex.slitPlane_ne_zero hq.2)
        have hq_lt : ‖q‖ < 1 := by simpa using hq.1
        have hcexp_eq : cexp (2 * π * I * ((Complex.log (-q) + π * I) / (2 * π * I))) = q := by
          have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
          rw [mul_div_cancel₀ _ h2pi, Complex.exp_add, Complex.exp_log (neg_ne_zero.mpr hq0),
            Complex.exp_pi_mul_I]
          ring
        have him_q : 0 < ((Complex.log (-q) + π * I) / (2 * π * I)).im := by
          have h1 : (Complex.log (-q) + π * I) / (2 * π * I) =
              Complex.log (-q) / (2 * π * I) + (1 / 2 : ℝ) := by
            have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
            field_simp [h2pi]; push_cast; ring
          rw [h1]; simp only [Complex.add_im, Complex.ofReal_im, add_zero]
          exact hlog_im (neg_ne_zero.mpr hq0) (by simpa using hq_lt)
        let zq : ℍ := ⟨(Complex.log (-q) + π * I) / (2 * π * I), him_q⟩
        have hof_zq : ofComplex ((Complex.log (-q) + π * I) / (2 * π * I)) = zq :=
          UpperHalfPlane.ofComplex_apply_of_im_pos him_q
        simp only [G, hq0, ↓reduceIte, Function.comp_apply, hof_zq]
        have := hG_cexp zq
        simpa [zq, hcexp_eq] using this
      exact ((hd2.comp q₀ hd1).congr_of_eventuallyEq hev).differentiableWithinAt
  obtain ⟨M, hM⟩ := hg_bdd
  have hG_tend0 : Tendsto G (𝓝[≠] 0) (𝓝 0) := by
    have hrad : (0 : ℝ) < Real.exp (-4 * π) := Real.exp_pos _
    have hrad_lt : Real.exp (-4 * π) < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
    have hd_ev : ∀ᶠ q in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ G q := by
      have hopen : IsOpen (Metric.ball (0 : ℂ) 1 \ {0}) :=
        Metric.isOpen_ball.sdiff isClosed_singleton
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one),
        self_mem_nhdsWithin] with q hq hne
      exact hG_diff_punct.differentiableAt (hopen.mem_nhds ⟨hq, hne⟩)
    have hbdd_ev : IsBoundedUnder (· ≤ ·) (𝓝[≠] (0 : ℂ)) fun q => ‖G q - G 0‖ := by
      refine ⟨max M 0, ?_⟩
      rw [Filter.eventually_map]
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hrad),
        self_mem_nhdsWithin] with q hq hne
      have hq_ne : q ≠ 0 := hne
      have hq_lt : ‖q‖ < Real.exp (-4 * π) := by simpa using hq
      have hq_lt1 : ‖q‖ < 1 := hq_lt.trans hrad_lt
      have him2 : 2 ≤ (Complex.log q / (2 * π * I)).im := by
        have hdiv : (Complex.log q / (2 * π * I)).im = -Real.log ‖q‖ / (2 * π) := by
          have h1 : Complex.log q / (2 * π * I) =
              ((Complex.arg q / (2 * π) : ℝ) : ℂ) + ((-Real.log ‖q‖ / (2 * π) : ℝ) : ℂ) * I := by
            rw [Complex.log]
            have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
            push_cast; field_simp [hpi, Complex.I_ne_zero]; ring_nf; rw [Complex.I_sq]; ring
          rw [h1]
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
        rw [hdiv, le_div_iff₀ Real.two_pi_pos]
        have hlog_lt : Real.log ‖q‖ < -4 * π := by
          have := Real.log_lt_log (norm_pos_iff.mpr hq_ne) hq_lt
          rwa [Real.log_exp] at this
        linarith
      have hG0 : G 0 = 0 := by simp [G]
      rw [hG0, sub_zero]
      simp only [G, hq_ne, ↓reduceIte]
      have hof := UpperHalfPlane.ofComplex_apply_of_im_pos (hlog_im hq_ne hq_lt1)
      rw [hof]
      exact (hM _ (by simpa using him2)).trans (le_max_left _ _)
    have htend_L := Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under
      hd_ev hbdd_ev
    have hL0 : limUnder (𝓝[≠] (0 : ℂ)) G = 0 := by
      let seq : ℝ → ℂ := fun Y => cexp (2 * π * I * ((1 / 4 : ℂ) + (Y : ℂ) * I))
      have hseq_tend : Tendsto seq atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall fun Y => Complex.exp_ne_zero _)
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hnorm_eq : (fun Y : ℝ => ‖seq Y‖) = fun Y : ℝ => Real.exp (-2 * π * Y) := by
          ext Y
          simp only [seq, Complex.norm_exp]
          congr 1
          have h1 : 2 * (π : ℂ) * I * ((1 / 4 : ℂ) + (Y : ℂ) * I) =
              ((-2 * π * Y : ℝ) : ℂ) + ((π / 2 : ℝ) : ℂ) * I := by
            push_cast; ring_nf; rw [Complex.I_sq]; ring
          rw [h1]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
        rw [hnorm_eq]
        have hneg : Tendsto (fun Y : ℝ => -2 * π * Y) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (by linarith [Real.pi_pos]) tendsto_id
        exact Real.tendsto_exp_atBot.comp hneg
      have hcomp := htend_L.comp hseq_tend
      have hcomp_eq : (G ∘ seq) =ᶠ[atTop]
          fun Y : ℝ => g (ofComplex ((1 / 4 : ℂ) + (Y : ℂ) * I)) := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with Y hY
        have him : 0 < ((1 / 4 : ℂ) + (Y : ℂ) * I).im := by simpa using hY
        let zY : ℍ := ⟨(1 / 4 : ℂ) + (Y : ℂ) * I, him⟩
        have hofY : ofComplex ((1 / 4 : ℂ) + (Y : ℂ) * I) = zY :=
          UpperHalfPlane.ofComplex_apply_of_im_pos him
        simp only [Function.comp_apply, G, seq, Complex.exp_ne_zero, ↓reduceIte, hofY]
        exact hG_cexp zY
      exact tendsto_nhds_unique (hcomp.congr' hcomp_eq) hg_zero
    rwa [hL0] at htend_L
  have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 1) := by
    rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)]
    exact ⟨hG_diff_punct, by
      rw [continuousAt_iff_punctured_nhds]
      simpa [G] using hG_tend0⟩
  let Y : ℝ := τ.im / 2
  have hY : 0 < Y := half_pos τ.im_pos
  let R : NNReal := ⟨Real.exp (-2 * π * Y), (Real.exp_pos _).le⟩
  have hR_pos : (0 : NNReal) < R := Real.exp_pos _
  have hR_lt1 : (R : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, hY])
  have hcb_sub : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball 0 1 :=
    Metric.closedBall_subset_ball hR_lt1
  have hfps := (hG_diff.mono hcb_sub).hasFPowerSeriesOnBall hR_pos
  let qτ : ℂ := cexp (2 * π * I * (τ : ℂ))
  have hqτ_norm : ‖qτ‖ = Real.exp (-2 * π * τ.im) := by
    simp only [qτ, Complex.norm_exp]
    congr 1; simp [Complex.mul_re, Complex.mul_im]
  have hqτ_lt : ‖qτ‖ < (R : ℝ) := by
    rw [hqτ_norm]; exact Real.exp_lt_exp.mpr (by simp only [Y]; nlinarith [Real.pi_pos, τ.im_pos])
  have hsum := hfps.hasSum (by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    exact_mod_cast hqτ_lt)
  have hG_qτ : G qτ = g τ := by
    simp only [G, qτ, Complex.exp_ne_zero, ↓reduceIte]
    exact hG_cexp τ
  have hterm : ∀ n : ℕ, cauchyPowerSeries G 0 R n (fun _ => qτ) =
      fourierCoeffAt g 2 (by norm_num) n * cexp (2 * π * I * (n : ℂ) * (τ : ℂ)) := by
    intro n
    rw [cauchyPowerSeries_apply, fourierCoeffAt_eq_of_periodic hg_diff hg_per (by norm_num) hY n]
    have hpow : qτ ^ n = cexp (2 * π * I * (n : ℂ) * (τ : ℂ)) := by
      simp only [qτ, ← Complex.exp_nat_mul]; congr 1; ring
    rw [← hpow, fourierCoeffAt, circleIntegral, smul_eq_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
    have h2pi_ne : (2 * π : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    have hscale := intervalIntegral.integral_comp_mul_left
      (f := fun θ : ℝ => (2 * π * I : ℂ)⁻¹ * (deriv (circleMap 0 R) θ •
        ((qτ / (circleMap 0 R θ - 0)) ^ n •
          ((circleMap 0 R θ - 0)⁻¹ • G (circleMap 0 R θ)))))
      (a := (0 : ℝ)) (b := (1 : ℝ)) (c := (2 * π : ℝ)) h2pi_ne
    rw [mul_zero, mul_one] at hscale
    have hsc2 : (∫ θ : ℝ in (0 : ℝ)..2 * π,
        (2 * π * I : ℂ)⁻¹ * (deriv (circleMap 0 R) θ •
          ((qτ / (circleMap 0 R θ - 0)) ^ n •
            ((circleMap 0 R θ - 0)⁻¹ • G (circleMap 0 R θ))))) =
        (2 * π : ℝ) • ∫ x : ℝ in (0 : ℝ)..1,
          (2 * π * I : ℂ)⁻¹ * (deriv (circleMap 0 R) (2 * π * x) •
            ((qτ / (circleMap 0 R (2 * π * x) - 0)) ^ n •
              ((circleMap 0 R (2 * π * x) - 0)⁻¹ • G (circleMap 0 R (2 * π * x))))) := by
      rw [hscale, smul_smul, mul_inv_cancel₀ h2pi_ne, one_smul]
    rw [hsc2, Complex.real_smul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have hcmap : circleMap 0 R (2 * π * x) =
        cexp (2 * π * I * ((x : ℂ) + I * (Y : ℂ))) := by
      have hR_coe : ((R : ℝ) : ℂ) = cexp ((-2 * π * Y : ℝ) : ℂ) := by
        rw [← Complex.ofReal_exp]; rfl
      rw [circleMap, zero_add, hR_coe, ← Complex.exp_add]
      congr 1; push_cast; ring_nf; rw [Complex.I_sq]; ring
    have hderiv : deriv (circleMap 0 R) (2 * π * x) =
        circleMap 0 R (2 * π * x) * I := by
      simp [deriv_circleMap, circleMap]
    let z : ℍ := ⟨(x : ℂ) + I * Y, by simpa using hY⟩
    have hGz : G (circleMap 0 R (2 * π * x)) = g z := by
      rw [hcmap]
      simp only [G, Complex.exp_ne_zero, ↓reduceIte]
      exact hG_cexp z
    rw [hderiv, hGz, sub_zero, hcmap, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hexp_ne : cexp (2 * π * I * ((x : ℂ) + I * (Y : ℂ))) ≠ 0 := Complex.exp_ne_zero _
    have h2piC : (2 * π : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hinv_pow : (cexp (2 * π * I * ((x : ℂ) + I * (Y : ℂ))) ^ n)⁻¹ =
        cexp (-2 * π * I * (n : ℂ) * ((x : ℂ) + I * (Y : ℂ))) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 1; ring
    rw [div_pow, div_eq_mul_inv, hinv_pow]
    push_cast
    field_simp [h2piC, Complex.I_ne_zero, hexp_ne]
    rfl
  have hsum' : HasSum (fun n : ℕ =>
      fourierCoeffAt g 2 (by norm_num) n * cexp (2 * π * I * (n : ℂ) * (τ : ℂ))) (g τ) := by
    rw [← hG_qτ]
    simpa only [zero_add, hterm] using hsum
  have h0 : fourierCoeffAt g 2 (by norm_num) 0 = 0 := by
    have h0' := hterm 0
    have hfps0 := hfps.coeff_zero (fun _ => qτ)
    have hG0 : G 0 = 0 := by simp [G]
    rw [hG0] at hfps0
    simp only [Nat.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one] at h0'
    rw [← h0', hfps0]
  rw [← hsum'.tsum_eq]
  have hs_nat : Summable (fun n : ℕ =>
      fourierCoeffAt g 2 (by norm_num) n * cexp (2 * π * I * (n : ℂ) * (τ : ℂ))) := hsum'.summable
  rw [hs_nat.tsum_eq_zero_add]
  simp only [Nat.cast_zero, h0, zero_mul, zero_add]
  let e : Set.Ici (1 : ℕ) ≃ ℕ :=
    { toFun := fun k => k.1 - 1
      invFun := fun n => ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n)⟩
      left_inv := fun k => Subtype.ext (Nat.sub_add_cancel k.2)
      right_inv := fun n => Nat.add_sub_cancel n 1 }
  rw [← e.tsum_eq]
  refine tsum_congr fun k => ?_
  have hk : k.1 - 1 + 1 = k.1 := Nat.sub_add_cancel k.2
  simp [e, hk]

end ComplexTools

end

end MathlibExt.Analysis.Fourier.CKMRVComplexTools
