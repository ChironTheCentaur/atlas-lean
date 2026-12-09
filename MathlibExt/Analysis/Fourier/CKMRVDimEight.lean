/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.CKMRVDimEightKernels
public import MathlibExt.Analysis.Fourier.RadialGaussianDensity

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# CKMRV radial Fourier interpolation in dimension 8

This module proves `ckmrv_dimEight : CKMRV 8 1`, constructing the `+1` and `-1` radial Schwartz
Fourier eigenfunction interpolation bases `(a_{±, n}, b_{±, n})_{n ≥ 1}` on `ℝ⁸` with polynomial
Schwartz seminorm growth and establishing pointwise reproduction of every real Gaussian
`gaussianSchwartz 8 t ht` (`t > 0`), then closing `CKMRV 8 1` via
`RadialGaussianDensity.ckmrv_of_eigen_bases_and_gaussian_reproduction`.
-/

open Complex Real Filter Topology MeasureTheory
open UpperHalfPlane hiding I
open ModularForm EisensteinSeries ModularGroup SlashInvariantForm
open MathlibExt.Analysis.Fourier.ViazovskaDimEight hiding imPt imPt_im
open MathlibExt.Analysis.Fourier.RadialSchwartzInterpPrelim
open MathlibExt.Analysis.Fourier.CKMRVInterpReduction
open MathlibExt.Analysis.Fourier.RadialGaussianDensity
open MathlibExt.Analysis.Fourier.CKMRVContourTools
open MathlibExt.Analysis.Fourier.CKMRVModularTools
open MathlibExt.Analysis.Fourier.CKMRVDimEightKernels
open scoped Real Topology MatrixGroups Manifold UpperHalfPlane FourierTransform SchwartzMap
open scoped ContDiff

noncomputable section

namespace MathlibExt.Analysis.Fourier.CKMRVDimEight

@[expose] public section

private abbrev E8 := EuclideanSpace ℝ (Fin 8)

/-! ### Section 1: Universal complex-analysis and parametric-integral tools -/

section ComplexTools

/-- Universal dominated parametric holomorphy via the Cauchy derivative estimate: if `w ↦ f w t`
is holomorphic on `Metric.ball w₀ (2 * r)` and uniformly bounded by an integrable `B t`, then
`w ↦ ∫ t in s, f w t` is complex differentiable at `w₀`. -/
private lemma differentiableAt_integral_of_holomorphic_dominated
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
private lemma differentiableAt_intervalIntegral_of_holomorphic_dominated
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
private lemma log_sub_log_neg_I_mul {u : ℂ} (hre : 0 < u.re) (him : 0 < u.im) :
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
private lemma integral_boundary_rect_inv_sub {a b y₁ y₂ : ℝ} {p : ℂ}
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
private lemma integral_boundary_rect_eq_residue_of_simple_pole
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
private lemma exists_primitive_on_halfStrip {a b y₀ : ℝ} (hab : a < b) {h : ℂ → ℂ}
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
private lemma eq_tsum_fourierCoeffAt_of_periodic_vanishing {g : ℍ → ℂ}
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

/-! ### Section 2: Unified `+1`/`-1` sector kernel interface -/

section SectorInterface

/-- Tag for the `+1` and `-1` Fourier eigenfunction sectors in dimension 8. -/
private inductive Sector
  | plus
  | minus
  deriving DecidableEq

private def Sector.sign : Sector → ℂ
  | .plus => 1
  | .minus => -1

private lemma Sector.sign_sq (s : Sector) : s.sign ^ 2 = 1 := by
  cases s <;> norm_num [Sector.sign]

private lemma Sector.sign_cases (s : Sector) : s.sign = 1 ∨ s.sign = -1 := by
  cases s <;> simp [Sector.sign]

private def Sector.phi : Sector → ℍ → ℍ → ℂ
  | .plus => PhiPlus
  | .minus => PhiMinus

private def Sector.Aker : Sector → ℍ → ℍ → ℂ
  | .plus => APlusKer
  | .minus => AMinusKer

private def Sector.Bker : Sector → ℍ → ℍ → ℂ
  | .plus => BPlusKer
  | .minus => BMinusKer

private def Sector.g3 : Sector → ℍ → ℍ → ℂ
  | .plus => g3Plus
  | .minus => g3Minus

private def Sector.g3B : Sector → ℍ → ℍ → ℂ
  | .plus => g3BPlus
  | .minus => g3BMinus

private def Sector.g3A (s : Sector) (τ z : ℍ) : ℂ :=
  s.sign * (z : ℂ) ^ 2 * s.Aker τ (ModularGroup.S • z)

private lemma Sector.g3_def (s : Sector) (τ z : ℍ) :
    s.g3 τ z = s.sign * (z : ℂ) ^ 2 * s.phi τ (ModularGroup.S • z) := by
  cases s <;> simp [Sector.g3, Sector.sign, Sector.phi, g3Plus, g3Minus]

private lemma Sector.g3B_def (s : Sector) (τ z : ℍ) :
    s.g3B τ z = s.sign * (z : ℂ) ^ 2 * s.Bker τ (ModularGroup.S • z) := by
  cases s <;> simp [Sector.g3B, Sector.sign, Sector.Bker, g3BPlus, g3BMinus]

private lemma Sector.phi_eq (s : Sector) (τ z : ℍ) :
    s.phi τ z = s.Aker τ z + π * I * (τ : ℂ) * s.Bker τ z := by
  cases s <;> rfl

private lemma Sector.g3_eq (s : Sector) (τ z : ℍ) :
    s.g3 τ z = s.g3A τ z + π * I * (τ : ℂ) * s.g3B τ z := by
  rw [s.g3_def, s.g3B_def, Sector.g3A, s.phi_eq]; ring

private lemma Sector.Aker_tau_vadd_one (s : Sector) (τ z : ℍ) (hdisj : ∀ γ : SL(2, ℤ), z ≠ γ • τ) :
    s.Aker ((1 : ℝ) +ᵥ τ) z = s.Aker τ z := by
  cases s
  · exact APlusKer_tau_vadd_one τ z
  · exact AMinusKer_tau_vadd_one τ z hdisj

private lemma Sector.Bker_tau_vadd_one (s : Sector) (τ z : ℍ) :
    s.Bker ((1 : ℝ) +ᵥ τ) z = s.Bker τ z := by
  cases s
  · exact BPlusKer_tau_vadd_one τ z
  · exact BMinusKer_tau_vadd_one τ z

private lemma Sector.phi_tau_vadd_one (s : Sector) (τ z : ℍ) (hdisj : ∀ γ : SL(2, ℤ), z ≠ γ • τ) :
    s.phi ((1 : ℝ) +ᵥ τ) z = s.phi τ z + π * I * s.Bker τ z := by
  cases s
  · exact PhiPlus_tau_vadd_one τ z
  · exact PhiMinus_tau_vadd_one τ z hdisj

private lemma Sector.phi_tau_S_smul (s : Sector) (τ z : ℍ) :
    s.phi (ModularGroup.S • τ) z = -s.sign * (τ : ℂ) ^ 4 * s.phi τ z := by
  cases s
  · simpa [Sector.phi, Sector.sign] using PhiPlus_tau_S_smul τ z
  · simpa [Sector.phi, Sector.sign] using PhiMinus_tau_S_smul τ z

private lemma Sector.g3_tau_S_smul (s : Sector) (τ z : ℍ) :
    s.g3 (ModularGroup.S • τ) z = -s.sign * (τ : ℂ) ^ 4 * s.g3 τ z := by
  cases s
  · simpa [Sector.g3, Sector.sign] using g3Plus_tau_S_smul τ z
  · simpa [Sector.g3, Sector.sign] using g3Minus_tau_S_smul τ z

private lemma Sector.phi_z_vadd_one (s : Sector) (τ z : ℍ) :
    s.phi τ ((1 : ℝ) +ᵥ z) = s.sign * s.phi τ z := by
  cases s
  · simpa [Sector.phi, Sector.sign] using PhiPlus_z_vadd_one τ z
  · simpa [Sector.phi, Sector.sign] using PhiMinus_z_vadd_one τ z

private lemma Sector.g3_second_diff (s : Sector) (τ w : ℍ) :
    s.g3 τ ((1 : ℝ) +ᵥ w) + s.g3 τ ((-1 : ℝ) +ᵥ w) - 2 * s.g3 τ w = 2 * s.phi τ w := by
  cases s
  · exact g3Plus_second_diff τ w
  · exact g3Minus_second_diff τ w

private lemma Sector.g3B_second_diff (s : Sector) (τ w : ℍ) :
    s.g3B τ ((1 : ℝ) +ᵥ w) + s.g3B τ ((-1 : ℝ) +ᵥ w) - 2 * s.g3B τ w = 2 * s.Bker τ w := by
  cases s
  · exact g3BPlus_second_diff τ w
  · exact g3BMinus_second_diff τ w

private lemma Sector.g3A_second_diff (s : Sector) (τ w : ℍ) :
    s.g3A τ ((1 : ℝ) +ᵥ w) + s.g3A τ ((-1 : ℝ) +ᵥ w) - 2 * s.g3A τ w = 2 * s.Aker τ w := by
  have h1 := s.g3_second_diff τ w
  have h2 := s.g3B_second_diff τ w
  rw [s.g3_eq, s.g3_eq, s.g3_eq, s.phi_eq] at h1
  linear_combination h1 - π * I * (τ : ℂ) * h2

private lemma Sector.exists_tendsto_phi_at_self (s : Sector) {τ : ℍ}
    (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => s.phi τ (ofComplex w)) (𝓝[≠] (τ : ℂ)) (𝓝 L) := by
  cases s
  · exact exists_tendsto_PhiPlus_at_self h4 h6
  · exact exists_tendsto_PhiMinus_at_self h4 h6

private lemma Sector.exists_tendsto_phi_at_S (s : Sector) {τ : ℍ}
    (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => s.phi τ (ofComplex w))
      (𝓝[≠] ((ModularGroup.S • τ : ℍ) : ℂ)) (𝓝 L) := by
  cases s
  · exact exists_tendsto_PhiPlus_at_S h4 h6
  · exact exists_tendsto_PhiMinus_at_S h4 h6

private lemma Sector.exists_tendsto_Aker_at_self (s : Sector) {τ : ℍ}
    (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => s.Aker τ (ofComplex w)) (𝓝[≠] (τ : ℂ)) (𝓝 L) := by
  cases s
  · exact exists_tendsto_APlusKer_at_self h4 h6
  · exact exists_tendsto_AMinusKer_at_self h4 h6

private lemma Sector.exists_tendsto_Bker_at_self (s : Sector) {τ : ℍ}
    (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => s.Bker τ (ofComplex w)) (𝓝[≠] (τ : ℂ)) (𝓝 L) := by
  cases s
  · exact exists_tendsto_BPlusKer_at_self h4 h6
  · exact exists_tendsto_BMinusKer_at_self h4 h6

private lemma Sector.exists_tendsto_g3_at_self (s : Sector) {τ : ℍ}
    (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => s.g3 τ (ofComplex w)) (𝓝[≠] (τ : ℂ)) (𝓝 L) := by
  cases s
  · simpa [Sector.g3] using exists_tendsto_g3Plus_sub_pole h4 h6 0
  · exact exists_tendsto_g3Minus_at_self h4 h6

private lemma Sector.exists_tendsto_g3_at_S (s : Sector) {τ : ℍ}
    (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => s.g3 τ (ofComplex w))
      (𝓝[≠] ((ModularGroup.S • τ : ℍ) : ℂ)) (𝓝 L) := by
  cases s
  · exact exists_tendsto_g3Plus_at_S h4 h6
  · exact exists_tendsto_g3Minus_at_S h4 h6

private lemma Sector.exists_tendsto_g3_sub_pole_pm_one (s : Sector) {τ : ℍ}
    (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) (m : ℤ) (hm : m = 1 ∨ m = -1) :
    ∃ L : ℂ, Tendsto (fun w => s.g3 τ (ofComplex w) -
        ((m : ℂ) / (π * I)) / (w - ((τ : ℂ) + (m : ℂ))))
      (𝓝[≠] ((τ : ℂ) + (m : ℂ))) (𝓝 L) := by
  cases s
  · exact exists_tendsto_g3Plus_sub_pole h4 h6 m
  · exact exists_tendsto_g3Minus_sub_pole_pm_one h4 h6 m hm

private lemma Sector.differentiableAt_kernels_z (s : Sector) {τ z : ℍ}
    (hdisj : ∀ γ : SL(2, ℤ), z ≠ γ • τ) :
    DifferentiableAt ℂ (fun w => s.Aker τ (ofComplex w)) (z : ℂ) ∧
    DifferentiableAt ℂ (fun w => s.Bker τ (ofComplex w)) (z : ℂ) ∧
    DifferentiableAt ℂ (fun w => s.phi τ (ofComplex w)) (z : ℂ) := by
  have hd := differentiableAt_kernels_z_of_orbit_disjoint hdisj
  cases s
  · exact ⟨hd.1, hd.2.1, hd.2.2.1⟩
  · exact ⟨hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2⟩

private lemma Sector.differentiableAt_kernels_tau (s : Sector) {τ z : ℍ}
    (hdisj : ∀ γ : SL(2, ℤ), z ≠ γ • τ) :
    DifferentiableAt ℂ (fun w => s.Aker (ofComplex w) z) (τ : ℂ) ∧
    DifferentiableAt ℂ (fun w => s.Bker (ofComplex w) z) (τ : ℂ) ∧
    DifferentiableAt ℂ (fun w => s.phi (ofComplex w) z) (τ : ℂ) := by
  have hd := differentiableAt_kernels_tau_of_orbit_disjoint hdisj
  cases s
  · exact ⟨hd.1, hd.2.1, hd.2.2.1⟩
  · exact ⟨hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2⟩

end SectorInterface

/-! ### Section 3: Complex Gaussians and rectangular / left-detour Schwartz operators -/

section ContourOperators

/-- Uniform polynomial-in-`z` Schwartz bound on `x ↦ cexp (π i z ‖x‖^2)` for `Im z > 0`. -/
private lemma exists_gaussianComplex_poly_bound (p q : ℕ) :
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧ ∀ (z : ℂ), 0 < z.im → ∀ x : E8,
      ‖x‖ ^ p * ‖iteratedFDeriv ℝ q
          (fun y : E8 => cexp (π * I * z * ((‖y‖ ^ 2 : ℝ) : ℂ))) x‖ ≤
        C * (1 + ‖z‖) ^ d * (1 + z.im⁻¹) ^ d := by
  obtain ⟨d₀, K, hK, hbd⟩ := norm_iteratedFDeriv_gaussian_le 8 q
  let m : ℕ := p + d₀ * q
  let d : ℕ := max q m
  let C : ℝ := K * (1 + π) ^ q *
    ((2 : ℝ) ^ m * (1 + (m.factorial : ℝ) * π⁻¹ ^ m))
  refine ⟨C, d, by positivity, fun z hz x => ?_⟩
  have h1 := hbd z hz x
  have h2 := poly_mul_exp_neg_quad_le m (mul_pos Real.pi_pos hz) (norm_nonneg x)
  have hxp : ‖x‖ ^ p ≤ (1 + ‖x‖) ^ p := pow_le_pow_left₀ (norm_nonneg x) (by linarith) p
  have hpi_z : 1 + π * ‖z‖ ≤ (1 + π) * (1 + ‖z‖) := by nlinarith [Real.pi_pos, norm_nonneg z]
  have hpi_z_pow : (1 + π * ‖z‖) ^ q ≤ (1 + π) ^ q * (1 + ‖z‖) ^ q := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hpi_z q
  have hinv : 1 + (m.factorial : ℝ) * (π * z.im)⁻¹ ^ m ≤
      (1 + (m.factorial : ℝ) * π⁻¹ ^ m) * (1 + z.im⁻¹) ^ m := by
    rw [mul_inv, mul_pow]
    have hpow_le : z.im⁻¹ ^ m ≤ (1 + z.im⁻¹) ^ m :=
      pow_le_pow_left₀ (inv_nonneg.mpr hz.le) (by linarith) m
    have h1_le : (1 : ℝ) ≤ (1 + z.im⁻¹) ^ m := one_le_pow₀ (by linarith [inv_pos.mpr hz])
    have hfac : (0 : ℝ) ≤ (m.factorial : ℝ) * π⁻¹ ^ m := by positivity
    nlinarith
  have hd1 : (1 + ‖z‖) ^ q ≤ (1 + ‖z‖) ^ d :=
    pow_le_pow_right₀ (by linarith [norm_nonneg z]) (le_max_left q m)
  have hd2 : (1 + z.im⁻¹) ^ m ≤ (1 + z.im⁻¹) ^ d :=
    pow_le_pow_right₀ (by linarith [inv_pos.mpr hz]) (le_max_right q m)
  calc ‖x‖ ^ p * ‖iteratedFDeriv ℝ q
        (fun y : E8 => cexp (π * I * z * ((‖y‖ ^ 2 : ℝ) : ℂ))) x‖
      ≤ (1 + ‖x‖) ^ p * (K * (1 + π * ‖z‖) ^ q * (1 + ‖x‖) ^ (d₀ * q) *
          Real.exp (-π * z.im * ‖x‖ ^ 2)) := by
        exact mul_le_mul hxp h1 (norm_nonneg _) (by positivity)
    _ = K * (1 + π * ‖z‖) ^ q *
          ((1 + ‖x‖) ^ m * Real.exp (-(π * z.im) * ‖x‖ ^ 2)) := by
        simp only [m, pow_add]; ring_nf
    _ ≤ K * ((1 + π) ^ q * (1 + ‖z‖) ^ q) *
          ((2 : ℝ) ^ m * (1 + (m.factorial : ℝ) * (π * z.im)⁻¹ ^ m)) := by
        gcongr
    _ ≤ K * ((1 + π) ^ q * (1 + ‖z‖) ^ d) *
          ((2 : ℝ) ^ m * ((1 + (m.factorial : ℝ) * π⁻¹ ^ m) * (1 + z.im⁻¹) ^ m)) := by
        gcongr
    _ ≤ K * ((1 + π) ^ q * (1 + ‖z‖) ^ d) *
          ((2 : ℝ) ^ m * ((1 + (m.factorial : ℝ) * π⁻¹ ^ m) * (1 + z.im⁻¹) ^ d)) := by
        gcongr
    _ = C * (1 + ‖z‖) ^ d * (1 + z.im⁻¹) ^ d := by simp only [C]; ring

/-- The complex radial Gaussian `x ↦ cexp (π i τ ‖x‖^2)` as a Schwartz function on `ℝ⁸`. -/
private def gaussianComplexSchwartz (τ : ℍ) : 𝓢(E8, ℂ) where
  toFun x := cexp (π * I * (τ : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ))
  smooth' := by
    have hq : ContDiff ℝ ∞ (fun x : E8 => ((‖x‖ ^ 2 : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (Function.hasTemperateGrowth_norm_sq E8).1
    exact Complex.contDiff_exp.comp (contDiff_const.mul hq)
  decay' p q := by
    obtain ⟨C, d, _, hbd⟩ := exists_gaussianComplex_poly_bound p q
    exact ⟨C * (1 + ‖(τ : ℂ)‖) ^ d * (1 + τ.im⁻¹) ^ d, fun x => hbd (τ : ℂ) τ.im_pos x⟩

@[simp]
private lemma gaussianComplexSchwartz_apply (τ : ℍ) (x : E8) :
    gaussianComplexSchwartz τ x = cexp (π * I * (τ : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)) := rfl

private lemma gaussianComplexSchwartz_radial (τ : ℍ) : Radial (gaussianComplexSchwartz τ) := by
  intro x y hxy; simp [gaussianComplexSchwartz_apply, hxy]

private lemma fourierCLM_gaussianComplexSchwartz (τ : ℍ) :
    FourierTransform.fourierCLM ℂ (𝓢(E8, ℂ)) (gaussianComplexSchwartz τ) =
      (((τ : ℂ) ^ 4)⁻¹) • gaussianComplexSchwartz (ModularGroup.S • τ) := by
  ext ξ
  rw [FourierTransform.fourierCLM_apply, SchwartzMap.fourier_coe, smul_apply, smul_eq_mul,
    gaussianComplexSchwartz_apply]
  have hfun : (gaussianComplexSchwartz τ : E8 → ℂ) =
      fun x => cexp (π * I * (τ : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)) := rfl
  rw [hfun, fourier_gaussian_eight_mul 1 τ.im_pos ξ]
  have hS : ((ModularGroup.S • τ : ℍ) : ℂ) = -(τ : ℂ)⁻¹ := by
    rw [UpperHalfPlane.modular_S_smul]; simp
  rw [hS]
  have htau : (τ : ℂ) ≠ 0 := τ.ne_zero
  rw [show 4 * 1 = 4 by norm_num]
  congr 1; congr 1
  field_simp [htau]

/-- Pointwise vertical-ray integral `I_vert` of the rectangular contour operator at height `Y`. -/
private def TvertVal (s : Sector) (Y : ℝ) (φ : ℍ → ℂ) (r2 : ℝ) : ℂ :=
  -s.sign * I * ∫ u in Set.Ioi Y⁻¹,
    ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) * cexp (-π * (r2 : ℂ) / (u : ℂ))

/-- Pointwise combined rays integral `I_rays = (e^{-πi r²} + e^{πi r²} - 2) * I_vert`. -/
private def TraysVal (s : Sector) (Y : ℝ) (φ : ℍ → ℂ) (r2 : ℝ) : ℂ :=
  (cexp (-π * I * (r2 : ℂ)) + cexp (π * I * (r2 : ℂ)) - 2) * TvertVal s Y φ r2

/-- Pointwise left horizontal segment integral `I_horL` at height `Y`. -/
private def ThorLVal (Y : ℝ) (g3 : ℍ → ℂ) (r2 : ℝ) : ℂ :=
  ∫ x in (-1 : ℝ)..0,
    g3 (ofComplex (((x + 1 : ℝ) : ℂ) + (Y : ℂ) * I)) *
      cexp (π * I * ((x : ℂ) + (Y : ℂ) * I) * (r2 : ℂ))

/-- Pointwise right horizontal segment integral `I_horR` at height `Y`. -/
private def ThorRVal (Y : ℝ) (g3 : ℍ → ℂ) (r2 : ℝ) : ℂ :=
  -∫ x in (0 : ℝ)..1,
    g3 (ofComplex (((x - 1 : ℝ) : ℂ) + (Y : ℂ) * I)) *
      cexp (π * I * ((x : ℂ) + (Y : ℂ) * I) * (r2 : ℂ))

/-- Pointwise upper imaginary-axis integral `I_up` starting at height `Y`. -/
private def TupVal (Y : ℝ) (φ : ℍ → ℂ) (r2 : ℝ) : ℂ :=
  2 * I * ∫ t in Set.Ioi Y,
    φ (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * (r2 : ℂ))

/-- Full pointwise rectangular contour operator `T_rect(s, Y, φ, g3)(r²)`. -/
private def TrectVal (s : Sector) (Y : ℝ) (φ g3 : ℍ → ℂ) (r2 : ℝ) : ℂ :=
  (1 / 2 : ℂ) * (TraysVal s Y φ r2 + ThorLVal Y g3 r2 + ThorRVal Y g3 r2 + TupVal Y φ r2)

/-- Left-detoured version of `TvertVal` detouring `[Y⁻¹, Ytop]` to `Re w = -1/3`. -/
private def TvertDetourVal (s : Sector) (Y Ytop : ℝ) (φ : ℍ → ℂ) (r2 : ℝ) : ℂ :=
  let H : ℂ → ℂ := fun w =>
    -s.sign * (w ^ 4)⁻¹ * φ (ofComplex w) * cexp (π * I * (-w⁻¹) * (r2 : ℂ))
  (-(∫ x in (-1 / 3 : ℝ)..0, H ((x : ℂ) + (Y⁻¹ : ℂ) * I)) +
    I * (∫ y in Y⁻¹..Ytop, H ((-1 / 3 : ℂ) + (y : ℂ) * I)) +
    (∫ x in (-1 / 3 : ℝ)..0, H ((x : ℂ) + (Ytop : ℂ) * I))) +
  (-s.sign * I * ∫ u in Set.Ioi Ytop,
    ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) * cexp (-π * (r2 : ℂ) / (u : ℂ)))

/-- Left-detoured version of `TupVal` detouring `[Y, Ytop]` to `Re w = -1/3`. -/
private def TupDetourVal (Y Ytop : ℝ) (φ : ℍ → ℂ) (r2 : ℝ) : ℂ :=
  let H : ℂ → ℂ := fun w => φ (ofComplex w) * cexp (π * I * w * (r2 : ℂ))
  2 * (-(∫ x in (-1 / 3 : ℝ)..0, H ((x : ℂ) + (Y : ℂ) * I)) +
    I * (∫ y in Y..Ytop, H ((-1 / 3 : ℂ) + (y : ℂ) * I)) +
    (∫ x in (-1 / 3 : ℝ)..0, H ((x : ℂ) + (Ytop : ℂ) * I))) +
  2 * I * ∫ t in Set.Ioi Ytop,
    φ (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * (r2 : ℂ))

/-- Integrability of `t^m * exp (-a * t)` on `Set.Ioi c` for `a > 0`, `c ≥ 0`. -/
private lemma integrableOn_pow_mul_exp_neg_Ioi (m : ℕ) {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    IntegrableOn (fun t : ℝ => t ^ m * Real.exp (-a * t)) (Set.Ioi c) volume := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → t ^ m * Real.exp (-(a / 2) * t) ≤ M := by
    refine ⟨(m.factorial : ℝ) * (a / 2)⁻¹ ^ m, fun t ht => ?_⟩
    have hfac : (a / 2 * t) ^ m / (m.factorial : ℝ) ≤ Real.exp (a / 2 * t) := by
      have hsum := Real.sum_le_exp_of_nonneg (x := a / 2 * t) (by positivity) (m + 1)
      exact (Finset.single_le_sum (fun i _ => by positivity)
        (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans hsum
    have hpos_f : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hpos_a : (0 : ℝ) < (a / 2) ^ m := pow_pos (half_pos ha) m
    have hmul : (a / 2) ^ m * t ^ m ≤ (m.factorial : ℝ) * Real.exp (a / 2 * t) := by
      rw [← mul_pow]; linarith [(div_le_iff₀ hpos_f).mp hfac]
    have hdiv : t ^ m ≤ (m.factorial : ℝ) * (a / 2)⁻¹ ^ m * Real.exp (a / 2 * t) := by
      have h1 : t ^ m ≤ ((m.factorial : ℝ) * Real.exp (a / 2 * t)) / (a / 2) ^ m :=
        (le_div_iff₀ hpos_a).mpr (by linarith)
      calc t ^ m ≤ ((m.factorial : ℝ) * Real.exp (a / 2 * t)) / (a / 2) ^ m := h1
        _ = (m.factorial : ℝ) * (a / 2)⁻¹ ^ m * Real.exp (a / 2 * t) := by
            rw [inv_pow, div_eq_mul_inv]; ring
    calc t ^ m * Real.exp (-(a / 2) * t)
        ≤ ((m.factorial : ℝ) * (a / 2)⁻¹ ^ m * Real.exp (a / 2 * t)) *
            Real.exp (-(a / 2) * t) :=
          mul_le_mul_of_nonneg_right hdiv (Real.exp_nonneg _)
      _ = (m.factorial : ℝ) * (a / 2)⁻¹ ^ m *
            (Real.exp (a / 2 * t) * Real.exp (-(a / 2) * t)) := by ring
      _ = (m.factorial : ℝ) * (a / 2)⁻¹ ^ m := by
          rw [← Real.exp_add, show a / 2 * t + -(a / 2) * t = 0 by ring, Real.exp_zero, mul_one]
  have hint_exp : IntegrableOn (fun t : ℝ => M * Real.exp (-(a / 2) * t)) (Set.Ioi c) volume :=
    (integrableOn_exp_mul_Ioi (show -(a / 2) < 0 by linarith) c).const_mul M
  refine hint_exp.mono'
    ((continuous_id.pow m).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := hc.trans (le_of_lt ht)
  rw [Real.norm_of_nonneg (by positivity)]
  have hexp : Real.exp (-a * t) = Real.exp (-(a / 2) * t) * Real.exp (-(a / 2) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hM t ht0) (Real.exp_nonneg _)

/-- Quantitative Schwartz-space constructor for the vertical-ray term
`x ↦ ∫ u in Ioi Y₀, ((u : ℂ)^4)⁻¹ * φ (i u) * cexp (π i (c + i / u) ‖x‖^2)`. -/
private lemma exists_schwartzMap_vertPiece {Y₀ C : ℝ} (hY₀ : 0 < Y₀) (hC : 0 ≤ C) (c : ℝ)
    {φ : ℍ → ℂ}
    (hφ_meas : AEStronglyMeasurable (fun u : ℝ => φ (ofComplex (I * (u : ℂ))))
      (volume.restrict (Set.Ioi Y₀)))
    (hφ_bd : ∀ᵐ (u : ℝ) ∂(volume.restrict (Set.Ioi Y₀)),
      ‖φ (ofComplex (I * (u : ℂ)))‖ ≤ C * Real.exp (-π * u)) :
    ∃ f : 𝓢(E8, ℂ),
      (∀ x, f x = ∫ u in Set.Ioi Y₀,
        ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) *
          cexp (π * I * ((c : ℂ) + I / (u : ℂ)) * ((‖x‖ ^ 2 : ℝ) : ℂ))) ∧
      Radial f ∧
      (∀ q x, iteratedFDeriv ℝ q f x = ∫ u in Set.Ioi Y₀,
        (((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ)))) •
          iteratedFDeriv ℝ q
            (fun y : E8 => cexp (π * I * ((c : ℂ) + I / (u : ℂ)) * ((‖y‖ ^ 2 : ℝ) : ℂ))) x) ∧
      (∀ p q, SchwartzMap.seminorm ℝ p q f ≤
        schwartzGaussianConst 8 p q π * C *
          ∫ u in Set.Ioi Y₀,
            Y₀⁻¹ ^ 4 * Real.exp (-(π / 2) * u) * (1 + π * (|c| + Y₀⁻¹)) ^ q) := by
  let h₀ : ℝ → ℂ := fun u =>
    if ‖φ (ofComplex (I * (u : ℂ)))‖ ≤ C * Real.exp (-π * u) then
      ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ)))
    else 0
  let γ : ℝ → ℂ := fun u => (c : ℂ) + I / (u : ℂ)
  have hγ_im : ∀ u ∈ Set.Ioi Y₀, (γ u).im = u⁻¹ := by
    intro u hu
    have hu0 : (0 : ℝ) < u := hY₀.trans hu
    simp only [γ, Complex.add_im, Complex.ofReal_im, zero_add]
    rw [div_eq_mul_inv, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
      ← Complex.ofReal_inv, Complex.ofReal_re]
  have hγ_norm : ∀ u ∈ Set.Ioi Y₀, ‖γ u‖ ≤ |c| + Y₀⁻¹ := by
    intro u hu
    have hu0 : (0 : ℝ) < u := hY₀.trans hu
    calc ‖(c : ℂ) + I / (u : ℂ)‖ ≤ ‖(c : ℂ)‖ + ‖I / (u : ℂ)‖ := norm_add_le _ _
      _ = |c| + u⁻¹ := by
        rw [Complex.norm_real, Real.norm_eq_abs, norm_div, Complex.norm_I, Complex.norm_real,
          Real.norm_of_nonneg hu0.le, one_div]
      _ ≤ |c| + Y₀⁻¹ := by gcongr; exact le_of_lt hu
  have hh₀_ae : h₀ =ᵐ[volume.restrict (Set.Ioi Y₀)]
      fun u => ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) := by
    filter_upwards [hφ_bd] with u hu; simp only [h₀, hu, ↓reduceIte]
  have hh₀_meas : AEStronglyMeasurable h₀ (volume.restrict (Set.Ioi Y₀)) :=
    (((Complex.continuous_ofReal.pow 4).continuousOn.inv₀ fun u (hu : u ∈ Set.Ioi Y₀) =>
      pow_ne_zero 4 (Complex.ofReal_ne_zero.mpr (hY₀.trans hu).ne')).aestronglyMeasurable
      measurableSet_Ioi).mul hφ_meas |>.congr hh₀_ae.symm
  have hh₀_bd : ∀ u ∈ Set.Ioi Y₀, ‖h₀ u‖ ≤ Y₀⁻¹ ^ 4 * C * Real.exp (-π * u) := by
    intro u hu
    have hu0 : (0 : ℝ) < u := hY₀.trans hu
    simp only [h₀]
    split_ifs with h
    · rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu0.le]
      have huinv : (u ^ 4)⁻¹ ≤ Y₀⁻¹ ^ 4 := by
        rw [← inv_pow]; exact pow_le_pow_left₀ (inv_nonneg.mpr hu0.le)
          (inv_anti₀ hY₀ (le_of_lt hu)) 4
      calc (u ^ 4)⁻¹ * ‖φ (ofComplex (I * (u : ℂ)))‖
          ≤ Y₀⁻¹ ^ 4 * (C * Real.exp (-π * u)) :=
            mul_le_mul huinv h (norm_nonneg _) (by positivity)
        _ = Y₀⁻¹ ^ 4 * C * Real.exp (-π * u) := by ring
    · rw [norm_zero]; positivity
  have hγ_meas : AEStronglyMeasurable γ (volume.restrict (Set.Ioi Y₀)) :=
    (continuousOn_const.add (continuousOn_const.div Complex.continuous_ofReal.continuousOn
      fun u (hu : u ∈ Set.Ioi Y₀) => Complex.ofReal_ne_zero.mpr
        (hY₀.trans hu).ne')).aestronglyMeasurable measurableSet_Ioi
  let w : ℝ → ℝ := fun u => Y₀⁻¹ ^ 4 * C * Real.exp (-(π / 2) * u)
  have hw_meas : AEStronglyMeasurable w (volume.restrict (Set.Ioi Y₀)) :=
    (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  obtain ⟨f, hf_eq, hf_rad, hf_deriv, hf_sem⟩ :=
    exists_schwartzMap_gaussianIntegral_quant 8 (w := w) measurableSet_Ioi hh₀_meas hγ_meas
      (fun u hu => by rw [hγ_im u hu]; exact inv_pos.mpr (hY₀.trans hu))
      (fun p q => by
        let M : ℝ := Y₀⁻¹ ^ 4 * C * (1 + π * (|c| + Y₀⁻¹)) ^ p
        have hint : IntegrableOn (fun u : ℝ => M * (Real.exp (-π * u) + u ^ q * Real.exp (-π * u)))
            (Set.Ioi Y₀) volume :=
          ((integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) Y₀).add
            (integrableOn_pow_mul_exp_neg_Ioi q Real.pi_pos hY₀.le)).const_mul M
        refine hint.mono' ?_ ?_
        · exact ((hh₀_meas.norm.mul
            (((aestronglyMeasurable_const.add
              (aestronglyMeasurable_const.mul hγ_meas.norm)).pow p))).mul
            (aestronglyMeasurable_const.add
              (((Complex.continuous_im.comp_aestronglyMeasurable
                hγ_meas).aemeasurable.inv.pow_const q).aestronglyMeasurable)))
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          have hu0 : (0 : ℝ) < u := hY₀.trans hu
          rw [Real.norm_of_nonneg (by
            have : 0 < (γ u).im := by rw [hγ_im u hu]; exact inv_pos.mpr hu0
            positivity)]
          have h1 := hh₀_bd u hu
          have h2 : (1 + π * ‖γ u‖) ^ p ≤ (1 + π * (|c| + Y₀⁻¹)) ^ p :=
            pow_le_pow_left₀ (by positivity) (by gcongr; exact hγ_norm u hu) p
          rw [hγ_im u hu, inv_inv]
          calc ‖h₀ u‖ * (1 + π * ‖γ u‖) ^ p * (1 + u ^ q)
              ≤ (Y₀⁻¹ ^ 4 * C * Real.exp (-π * u)) * (1 + π * (|c| + Y₀⁻¹)) ^ p *
                  (1 + u ^ q) := by
                gcongr
            _ = M * (Real.exp (-π * u) + u ^ q * Real.exp (-π * u)) := by simp only [M]; ring)
      Real.pi_pos
      (fun q => by
        have hint : IntegrableOn (fun u : ℝ =>
            Y₀⁻¹ ^ 4 * C * (1 + π * (|c| + Y₀⁻¹)) ^ q * Real.exp (-(π / 2) * u))
            (Set.Ioi Y₀) volume :=
          (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) Y₀).const_mul _
        refine hint.mono' ?_ ?_
        · exact hw_meas.mul
            ((aestronglyMeasurable_const.add
              (aestronglyMeasurable_const.mul hγ_meas.norm)).pow q)
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          have hw0 : 0 ≤ w u := by simp only [w]; positivity
          rw [Real.norm_of_nonneg (by positivity)]
          have h2 : (1 + π * ‖γ u‖) ^ q ≤ (1 + π * (|c| + Y₀⁻¹)) ^ q :=
            pow_le_pow_left₀ (by positivity) (by gcongr; exact hγ_norm u hu) q
          calc w u * (1 + π * ‖γ u‖) ^ q
              ≤ Y₀⁻¹ ^ 4 * C * Real.exp (-(π / 2) * u) * (1 + π * (|c| + Y₀⁻¹)) ^ q := by
                simp only [w]; gcongr
            _ = Y₀⁻¹ ^ 4 * C * (1 + π * (|c| + Y₀⁻¹)) ^ q * Real.exp (-(π / 2) * u) := by ring)
      (fun u hu r hr => by
        have hu0 : (0 : ℝ) < u := hY₀.trans hu
        rw [hγ_im u hu]
        have hamgm : π * r ≤ (π / 2) * u + π * u⁻¹ * r ^ 2 := by
          have h1 : 2 * r ≤ u + r ^ 2 / u := by
            have hdiff : u + r ^ 2 / u - 2 * r = (u - r) ^ 2 / u := by
              field_simp [hu0.ne']; ring
            have hnn : 0 ≤ u + r ^ 2 / u - 2 * r := by rw [hdiff]; positivity
            linarith
          have h2 : r ≤ u / 2 + r ^ 2 / u := by
            have hnn : 0 ≤ r ^ 2 / u := by positivity
            linarith
          have h3 := mul_le_mul_of_nonneg_left h2 Real.pi_pos.le
          have h4 : π * (u / 2 + r ^ 2 / u) = (π / 2) * u + π * u⁻¹ * r ^ 2 := by
            rw [div_eq_mul_inv]; ring
          linarith
        have hexp : Real.exp (-π * u) * Real.exp (-π * u⁻¹ * r ^ 2) ≤
            Real.exp (-(π / 2) * u) * Real.exp (-π * r) := by
          rw [← Real.exp_add, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
        calc ‖h₀ u‖ * Real.exp (-π * u⁻¹ * r ^ 2)
            ≤ (Y₀⁻¹ ^ 4 * C * Real.exp (-π * u)) * Real.exp (-π * u⁻¹ * r ^ 2) :=
              mul_le_mul_of_nonneg_right (hh₀_bd u hu) (Real.exp_nonneg _)
          _ = Y₀⁻¹ ^ 4 * C * (Real.exp (-π * u) * Real.exp (-π * u⁻¹ * r ^ 2)) := by ring
          _ ≤ Y₀⁻¹ ^ 4 * C * (Real.exp (-(π / 2) * u) * Real.exp (-π * r)) :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = w u * Real.exp (-π * r) := by simp only [w]; ring)
  refine ⟨f, fun x => ?_, hf_rad, fun q x => ?_, fun p q => ?_⟩
  · rw [hf_eq x]
    refine integral_congr_ae ?_
    filter_upwards [hh₀_ae] with u hu
    rw [hu]
  · rw [hf_deriv q x]
    refine integral_congr_ae ?_
    filter_upwards [hh₀_ae] with u hu
    rw [hu]
  · refine (hf_sem p q).trans ?_
    have hle : ∫ u in Set.Ioi Y₀, w u * (1 + π * ‖γ u‖) ^ q ≤
        C * ∫ u in Set.Ioi Y₀,
          Y₀⁻¹ ^ 4 * Real.exp (-(π / 2) * u) * (1 + π * (|c| + Y₀⁻¹)) ^ q := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on ?_ ?_ measurableSet_Ioi fun u hu => ?_
      · have hint : IntegrableOn (fun u : ℝ =>
            Y₀⁻¹ ^ 4 * C * (1 + π * (|c| + Y₀⁻¹)) ^ q * Real.exp (-(π / 2) * u))
            (Set.Ioi Y₀) volume :=
          (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) Y₀).const_mul _
        refine hint.mono' ?_ ?_
        · exact hw_meas.mul
            ((aestronglyMeasurable_const.add
              (aestronglyMeasurable_const.mul hγ_meas.norm)).pow q)
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          have hw0 : 0 ≤ w u := by simp only [w]; positivity
          rw [Real.norm_of_nonneg (by positivity)]
          have h2 : (1 + π * ‖γ u‖) ^ q ≤ (1 + π * (|c| + Y₀⁻¹)) ^ q :=
            pow_le_pow_left₀ (by positivity) (by gcongr; exact hγ_norm u hu) q
          calc w u * (1 + π * ‖γ u‖) ^ q
              ≤ Y₀⁻¹ ^ 4 * C * Real.exp (-(π / 2) * u) * (1 + π * (|c| + Y₀⁻¹)) ^ q := by
                simp only [w]; gcongr
            _ = Y₀⁻¹ ^ 4 * C * (1 + π * (|c| + Y₀⁻¹)) ^ q * Real.exp (-(π / 2) * u) := by ring
      · have hconst : (fun u : ℝ => C * (Y₀⁻¹ ^ 4 * Real.exp (-(π / 2) * u) *
            (1 + π * (|c| + Y₀⁻¹)) ^ q)) = fun u : ℝ =>
            (C * Y₀⁻¹ ^ 4 * (1 + π * (|c| + Y₀⁻¹)) ^ q) * Real.exp (-(π / 2) * u) := by
          ext u; ring
        rw [hconst]
        exact (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) Y₀).const_mul _
      · have h2 : (1 + π * ‖γ u‖) ^ q ≤ (1 + π * (|c| + Y₀⁻¹)) ^ q :=
          pow_le_pow_left₀ (by positivity) (by gcongr; exact hγ_norm u hu) q
        calc w u * (1 + π * ‖γ u‖) ^ q
            ≤ Y₀⁻¹ ^ 4 * C * Real.exp (-(π / 2) * u) * (1 + π * (|c| + Y₀⁻¹)) ^ q := by
              simp only [w]; gcongr
          _ = C * (Y₀⁻¹ ^ 4 * Real.exp (-(π / 2) * u) * (1 + π * (|c| + Y₀⁻¹)) ^ q) := by ring
    have hconst_pos := schwartzGaussianConst_pos 8 p q Real.pi_pos
    calc schwartzGaussianConst 8 p q π * ∫ u in Set.Ioi Y₀, w u * (1 + π * ‖γ u‖) ^ q
        ≤ schwartzGaussianConst 8 p q π * (C * ∫ u in Set.Ioi Y₀,
            Y₀⁻¹ ^ 4 * Real.exp (-(π / 2) * u) * (1 + π * (|c| + Y₀⁻¹)) ^ q) := by gcongr
      _ = schwartzGaussianConst 8 p q π * C * ∫ u in Set.Ioi Y₀,
            Y₀⁻¹ ^ 4 * Real.exp (-(π / 2) * u) * (1 + π * (|c| + Y₀⁻¹)) ^ q := by ring

/-- Quantitative Schwartz-space constructor for the upper imaginary-axis piece
`x ↦ ∫ t in Ioi Y, φ (i t) * cexp (π i (i t) ‖x‖^2)`. -/
private lemma exists_schwartzMap_upPiece {Y C : ℝ} (hY : 0 < Y) (hC : 0 ≤ C) {φ : ℍ → ℂ}
    (hφ_meas : AEStronglyMeasurable (fun t : ℝ => φ (ofComplex (I * (t : ℂ))))
      (volume.restrict (Set.Ioi Y)))
    (hφ_bd : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi Y)),
      ‖φ (ofComplex (I * (t : ℂ)))‖ ≤ C * Real.exp (-π * t)) :
    ∃ f : 𝓢(E8, ℂ),
      (∀ x, f x = ∫ t in Set.Ioi Y,
        φ (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ))) ∧
      Radial f ∧
      (∀ q x, iteratedFDeriv ℝ q f x = ∫ t in Set.Ioi Y,
        φ (ofComplex (I * (t : ℂ))) •
          iteratedFDeriv ℝ q
            (fun y : E8 => cexp (π * I * (I * (t : ℂ)) * ((‖y‖ ^ 2 : ℝ) : ℂ))) x) ∧
      (∀ p q, SchwartzMap.seminorm ℝ p q f ≤
        schwartzGaussianConst 8 p q (π * Y) * C *
          ∫ t in Set.Ioi Y, Real.exp (-(π / 2) * t) * (1 + π * t) ^ q) := by
  let h₀ : ℝ → ℂ := fun t =>
    if ‖φ (ofComplex (I * (t : ℂ)))‖ ≤ C * Real.exp (-π * t) then
      φ (ofComplex (I * (t : ℂ)))
    else 0
  let γ : ℝ → ℂ := fun t => I * (t : ℂ)
  have hh₀_ae : h₀ =ᵐ[volume.restrict (Set.Ioi Y)] fun t => φ (ofComplex (I * (t : ℂ))) := by
    filter_upwards [hφ_bd] with t ht; simp only [h₀, ht, ↓reduceIte]
  have hh₀_meas : AEStronglyMeasurable h₀ (volume.restrict (Set.Ioi Y)) :=
    hφ_meas.congr hh₀_ae.symm
  have hh₀_bd : ∀ t ∈ Set.Ioi Y, ‖h₀ t‖ ≤ C * Real.exp (-π * t) := by
    intro t _; simp only [h₀]
    split_ifs with h
    · exact h
    · rw [norm_zero]; positivity
  have hγ_im : ∀ t : ℝ, (γ t).im = t := fun t => by simp [γ]
  have hγ_norm : ∀ t ∈ Set.Ioi Y, ‖γ t‖ = t := fun t ht => by
    simp [γ, Real.norm_of_nonneg (hY.trans ht).le]
  have hγ_meas : AEStronglyMeasurable γ (volume.restrict (Set.Ioi Y)) :=
    (continuous_const.mul Complex.continuous_ofReal).aestronglyMeasurable
  let w : ℝ → ℝ := fun t => C * Real.exp (-(π / 2) * t)
  have hint_poly : ∀ (a : ℝ) (ha : 0 < a) (m : ℕ),
      IntegrableOn (fun t : ℝ => Real.exp (-a * t) * (1 + π * t) ^ m) (Set.Ioi Y) volume := by
    intro a ha m
    have hle : ∀ t ∈ Set.Ioi Y,
        ‖Real.exp (-a * t) * (1 + π * t) ^ m‖ ≤
          (2 : ℝ) ^ m * (Real.exp (-a * t) + π ^ m * (t ^ m * Real.exp (-a * t))) := by
      intro t ht
      have ht0 : 0 ≤ t := (hY.trans ht).le
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 : (1 + π * t) ^ m ≤ (2 : ℝ) ^ m * (1 + (π * t) ^ m) := by
        have hmax : 1 + π * t ≤ 2 * max 1 (π * t) := by
          linarith [le_max_left 1 (π * t), le_max_right 1 (π * t)]
        calc (1 + π * t) ^ m ≤ (2 * max 1 (π * t)) ^ m :=
              pow_le_pow_left₀ (by positivity) hmax m
          _ = 2 ^ m * (max 1 (π * t)) ^ m := mul_pow _ _ _
          _ ≤ 2 ^ m * (1 + (π * t) ^ m) := by
              gcongr
              rcases le_total 1 (π * t) with hle' | hle'
              · rw [max_eq_right hle']; linarith
              · rw [max_eq_left hle', one_pow]
                linarith [show (0 : ℝ) ≤ (π * t) ^ m by positivity]
      rw [mul_pow] at h1
      calc Real.exp (-a * t) * (1 + π * t) ^ m
          ≤ Real.exp (-a * t) * ((2 : ℝ) ^ m * (1 + π ^ m * t ^ m)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
        _ = (2 : ℝ) ^ m * (Real.exp (-a * t) + π ^ m * (t ^ m * Real.exp (-a * t))) := by ring
    refine (((integrableOn_exp_mul_Ioi (show -a < 0 by linarith) Y).add
      ((integrableOn_pow_mul_exp_neg_Ioi m ha hY.le).const_mul (π ^ m))).const_mul (2 ^ m)).mono'
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        ((continuous_const.add (continuous_const.mul continuous_id)).pow m)).aestronglyMeasurable)
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hle t ht
  obtain ⟨f, hf_eq, hf_rad, hf_deriv, hf_sem⟩ :=
    exists_schwartzMap_gaussianIntegral_quant 8 (w := w) measurableSet_Ioi hh₀_meas hγ_meas
      (fun t ht => by rw [hγ_im]; exact hY.trans ht)
      (fun p q => by
        refine ((hint_poly π Real.pi_pos p).const_mul (C * (1 + Y⁻¹ ^ q))).mono' ?_ ?_
        · exact ((hh₀_meas.norm.mul
            ((aestronglyMeasurable_const.add
              (aestronglyMeasurable_const.mul hγ_meas.norm)).pow p)).mul
            (aestronglyMeasurable_const.add
              (((Complex.continuous_im.comp_aestronglyMeasurable
                hγ_meas).aemeasurable.inv.pow_const q).aestronglyMeasurable)))
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : 0 < t := hY.trans ht
          rw [hγ_im, hγ_norm t ht, Real.norm_of_nonneg (by positivity)]
          have hinv : t⁻¹ ^ q ≤ Y⁻¹ ^ q :=
            pow_le_pow_left₀ (inv_nonneg.mpr ht0.le) (inv_anti₀ hY (le_of_lt ht)) q
          calc ‖h₀ t‖ * (1 + π * t) ^ p * (1 + t⁻¹ ^ q)
              ≤ (C * Real.exp (-π * t)) * (1 + π * t) ^ p * (1 + Y⁻¹ ^ q) := by
                gcongr; exact hh₀_bd t ht
            _ = C * (1 + Y⁻¹ ^ q) * (Real.exp (-π * t) * (1 + π * t) ^ p) := by ring)
      (mul_pos Real.pi_pos hY)
      (fun q => by
        refine ((hint_poly (π / 2) (half_pos Real.pi_pos) q).const_mul C).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        simp only [w, hγ_norm t ht]; ring)
      (fun t ht r hr => by
        rw [hγ_im]
        have hsq : r ≤ 1 / 2 + r ^ 2 := by nlinarith [sq_nonneg (r - 1 / 2)]
        have h1 : π * Y * r ≤ (π / 2) * t + π * t * r ^ 2 := by
          have h2 : π * Y * r ≤ π * Y * (1 / 2 + r ^ 2) := by gcongr
          have h3 : π * Y * (1 / 2 + r ^ 2) ≤ π * t * (1 / 2 + r ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_of_lt ht) Real.pi_pos.le)
              (by positivity)
          linarith
        have hexp : Real.exp (-π * t) * Real.exp (-π * t * r ^ 2) ≤
            Real.exp (-(π / 2) * t) * Real.exp (-(π * Y) * r) := by
          rw [← Real.exp_add, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
        calc ‖h₀ t‖ * Real.exp (-π * t * r ^ 2)
            ≤ (C * Real.exp (-π * t)) * Real.exp (-π * t * r ^ 2) :=
              mul_le_mul_of_nonneg_right (hh₀_bd t ht) (Real.exp_nonneg _)
          _ = C * (Real.exp (-π * t) * Real.exp (-π * t * r ^ 2)) := by ring
          _ ≤ C * (Real.exp (-(π / 2) * t) * Real.exp (-(π * Y) * r)) :=
              mul_le_mul_of_nonneg_left hexp hC
          _ = w t * Real.exp (-(π * Y) * r) := by simp only [w]; ring)
  refine ⟨f, fun x => ?_, hf_rad, fun q x => ?_, fun p q => ?_⟩
  · rw [hf_eq x]
    refine integral_congr_ae ?_
    filter_upwards [hh₀_ae] with t ht
    rw [ht]
    congr 1; congr 1
    simp only [γ]; ring_nf; rw [Complex.I_sq]; ring
  · rw [hf_deriv q x]
    refine integral_congr_ae ?_
    filter_upwards [hh₀_ae] with t ht
    rw [ht]
  · refine (hf_sem p q).trans ?_
    have heq : (∫ t in Set.Ioi Y, w t * (1 + π * ‖γ t‖) ^ q) =
        C * ∫ t in Set.Ioi Y, Real.exp (-(π / 2) * t) * (1 + π * t) ^ q := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simp only [w, hγ_norm t ht]; ring
    rw [heq, mul_assoc]

/-- Quantitative Schwartz-space constructor for a horizontal segment integral
`x ↦ ∫ s in a..b, h s * cexp (π i (s + i Y) ‖x‖^2)`. -/
private lemma exists_schwartzMap_horPiece {a b Y C : ℝ} (hab : a ≤ b) (hY : 0 < Y) (hC : 0 ≤ C)
    {h : ℝ → ℂ}
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Set.Ioc a b)))
    (hh_bd : ∀ s ∈ Set.Ioc a b, ‖h s‖ ≤ C) :
    ∃ f : 𝓢(E8, ℂ),
      (∀ x, f x = ∫ s in a..b,
        h s * cexp (π * I * ((s : ℂ) + (Y : ℂ) * I) * ((‖x‖ ^ 2 : ℝ) : ℂ))) ∧
      Radial f ∧
      (∀ q x, iteratedFDeriv ℝ q f x = ∫ s in a..b,
        h s • iteratedFDeriv ℝ q
          (fun y : E8 => cexp (π * I * ((s : ℂ) + (Y : ℂ) * I) * ((‖y‖ ^ 2 : ℝ) : ℂ))) x) ∧
      (∀ p q, SchwartzMap.seminorm ℝ p q f ≤
        schwartzGaussianConst 8 p q (π * Y) *
          (b - a) * C * Real.exp (π * Y) * (1 + π * (max |a| |b| + Y)) ^ q) := by
  let γ : ℝ → ℂ := fun s => (s : ℂ) + (Y : ℂ) * I
  let Mγ : ℝ := max |a| |b| + Y
  have hγ_im : ∀ s : ℝ, (γ s).im = Y := fun s => by simp [γ]
  have hγ_norm : ∀ s ∈ Set.Ioc a b, ‖γ s‖ ≤ Mγ := by
    intro s hs
    have hs_abs : |s| ≤ max |a| |b| := by
      rw [abs_le]
      have ha1 : -max |a| |b| ≤ a := by linarith [neg_abs_le a, le_max_left |a| |b|]
      have hb1 : b ≤ max |a| |b| := (le_abs_self b).trans (le_max_right |a| |b|)
      exact ⟨by linarith [hs.1], hs.2.trans hb1⟩
    calc ‖(s : ℂ) + (Y : ℂ) * I‖ ≤ ‖(s : ℂ)‖ + ‖(Y : ℂ) * I‖ := norm_add_le _ _
      _ = |s| + Y := by simp [Complex.norm_real, Real.norm_of_nonneg hY.le]
      _ ≤ Mγ := by linarith
  have hγ_meas : AEStronglyMeasurable γ (volume.restrict (Set.Ioc a b)) :=
    (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
  let w : ℝ → ℝ := fun _ => C * Real.exp (π * Y)
  obtain ⟨f, hf_eq, hf_rad, hf_deriv, hf_sem⟩ :=
    exists_schwartzMap_gaussianIntegral_quant 8 (w := w) measurableSet_Ioc hh_meas hγ_meas
      (fun s _ => by rw [hγ_im]; exact hY)
      (fun p q => by
        refine (integrableOn_const (hs := measure_Ioc_lt_top.ne)
          (C := C * (1 + π * Mγ) ^ p * (1 + Y⁻¹ ^ q))).mono' ?_ ?_
        · exact ((hh_meas.norm.mul
            ((aestronglyMeasurable_const.add
              (aestronglyMeasurable_const.mul hγ_meas.norm)).pow p)).mul
            (aestronglyMeasurable_const.add
              (((Complex.continuous_im.comp_aestronglyMeasurable
                hγ_meas).aemeasurable.inv.pow_const q).aestronglyMeasurable)))
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [hγ_im, Real.norm_of_nonneg (by positivity)]
          have h1 := hh_bd s hs
          have h2 : (1 + π * ‖γ s‖) ^ p ≤ (1 + π * Mγ) ^ p :=
            pow_le_pow_left₀ (by positivity) (by gcongr; exact hγ_norm s hs) p
          gcongr)
      (mul_pos Real.pi_pos hY)
      (fun q => by
        refine (integrableOn_const (hs := measure_Ioc_lt_top.ne)
          (C := C * Real.exp (π * Y) * (1 + π * Mγ) ^ q)).mono' ?_ ?_
        · exact aestronglyMeasurable_const.mul
            ((aestronglyMeasurable_const.add
              (aestronglyMeasurable_const.mul hγ_meas.norm)).pow q)
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          have hw0 : 0 ≤ w s := by simp only [w]; positivity
          rw [Real.norm_of_nonneg (by positivity)]
          have h2 : (1 + π * ‖γ s‖) ^ q ≤ (1 + π * Mγ) ^ q :=
            pow_le_pow_left₀ (by positivity) (by gcongr; exact hγ_norm s hs) q
          simp only [w]; gcongr)
      (fun s hs r _ => by
        rw [hγ_im]
        have hsq : r ≤ 1 + r ^ 2 := by nlinarith [sq_nonneg (r - 1 / 2)]
        have hπY : 0 < π * Y := mul_pos Real.pi_pos hY
        have hexp : Real.exp (-π * Y * r ^ 2) ≤ Real.exp (π * Y) * Real.exp (-(π * Y) * r) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith)
        calc ‖h s‖ * Real.exp (-π * Y * r ^ 2)
            ≤ C * (Real.exp (π * Y) * Real.exp (-(π * Y) * r)) :=
              mul_le_mul (hh_bd s hs) hexp (Real.exp_nonneg _) hC
          _ = w s * Real.exp (-(π * Y) * r) := by simp only [w]; ring)
  refine ⟨f, fun x => ?_, hf_rad, fun q x => ?_, fun p q => ?_⟩
  · rw [intervalIntegral.integral_of_le hab]; exact hf_eq x
  · rw [intervalIntegral.integral_of_le hab]; exact hf_deriv q x
  · refine (hf_sem p q).trans ?_
    have hle : ∫ s in Set.Ioc a b, w s * (1 + π * ‖γ s‖) ^ q ≤
        (b - a) * (C * Real.exp (π * Y) * (1 + π * Mγ) ^ q) := by
      have hint_w : IntegrableOn (fun s => w s * (1 + π * ‖γ s‖) ^ q) (Set.Ioc a b) volume := by
        refine (integrableOn_const (hs := measure_Ioc_lt_top.ne)
          (C := C * Real.exp (π * Y) * (1 + π * Mγ) ^ q)).mono' ?_ ?_
        · exact aestronglyMeasurable_const.mul
            ((aestronglyMeasurable_const.add
              (aestronglyMeasurable_const.mul hγ_meas.norm)).pow q)
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          have hw0 : 0 ≤ w s := by simp only [w]; positivity
          rw [Real.norm_of_nonneg (by positivity)]
          have h2 : (1 + π * ‖γ s‖) ^ q ≤ (1 + π * Mγ) ^ q :=
            pow_le_pow_left₀ (by positivity) (by gcongr; exact hγ_norm s hs) q
          simp only [w]; gcongr
      calc ∫ s in Set.Ioc a b, w s * (1 + π * ‖γ s‖) ^ q
          ≤ ∫ _ in Set.Ioc a b, C * Real.exp (π * Y) * (1 + π * Mγ) ^ q := by
            refine setIntegral_mono_on hint_w (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              measurableSet_Ioc fun s hs => ?_
            simp only [w]
            have h2 : (1 + π * ‖γ s‖) ^ q ≤ (1 + π * Mγ) ^ q :=
              pow_le_pow_left₀ (by positivity) (by gcongr; exact hγ_norm s hs) q
            gcongr
        _ = (b - a) * (C * Real.exp (π * Y) * (1 + π * Mγ) ^ q) := by
            rw [setIntegral_const, Measure.real, Real.volume_Ioc,
              ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]
    have hconst_pos := schwartzGaussianConst_pos 8 p q (mul_pos Real.pi_pos hY)
    calc schwartzGaussianConst 8 p q (π * Y) * ∫ s in Set.Ioc a b, w s * (1 + π * ‖γ s‖) ^ q
        ≤ schwartzGaussianConst 8 p q (π * Y) *
            ((b - a) * (C * Real.exp (π * Y) * (1 + π * Mγ) ^ q)) := by gcongr
      _ = schwartzGaussianConst 8 p q (π * Y) *
            (b - a) * C * Real.exp (π * Y) * (1 + π * Mγ) ^ q := by ring

/-- Quantitative Schwartz-space constructor for `TrectVal s Y φ g3`: returns `f : 𝓢(E8, ℂ)` with
explicit seminorm constant `K Y p q` independent of `(s, φ, g3, C)`. -/
private lemma exists_schwartzMap_Trect (s : Sector) {Y C : ℝ} (hY : 0 < Y) (hC : 0 ≤ C)
    {φ g3 : ℍ → ℂ}
    (hφ_meas : AEStronglyMeasurable (fun u : ℝ => φ (ofComplex (I * (u : ℂ))))
      (volume.restrict (Set.Ioi (min Y⁻¹ Y))))
    (hφ_bd : ∀ᵐ (u : ℝ) ∂(volume.restrict (Set.Ioi (min Y⁻¹ Y))),
      ‖φ (ofComplex (I * (u : ℂ)))‖ ≤ C * Real.exp (-π * u))
    (hg3_meas : AEStronglyMeasurable (fun x : ℝ => g3 (ofComplex ((x : ℂ) + (Y : ℂ) * I)))
      (volume.restrict (Set.Icc (-1) 1)))
    (hg3_bd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖g3 (ofComplex ((x : ℂ) + (Y : ℂ) * I))‖ ≤ C) :
    ∃ f : 𝓢(E8, ℂ),
      (∀ x, f x = TrectVal s Y φ g3 (‖x‖ ^ 2)) ∧
      Radial f ∧
      (∀ p q, SchwartzMap.seminorm ℝ p q f ≤
        (2 * schwartzGaussianConst 8 p q π *
            (∫ u in Set.Ioi Y⁻¹,
              (Y⁻¹)⁻¹ ^ 4 * Real.exp (-(π / 2) * u) * (1 + π * (1 + (Y⁻¹)⁻¹)) ^ q) +
          schwartzGaussianConst 8 p q (π * Y) *
            Real.exp (π * Y) * (1 + π * (1 + Y)) ^ q +
          schwartzGaussianConst 8 p q (π * Y) *
            (∫ t in Set.Ioi Y, Real.exp (-(π / 2) * t) * (1 + π * t) ^ q)) * C) := by
  have hsub_inv : Set.Ioi Y⁻¹ ⊆ Set.Ioi (min Y⁻¹ Y) := Set.Ioi_subset_Ioi (min_le_left _ _)
  have hsub_Y : Set.Ioi Y ⊆ Set.Ioi (min Y⁻¹ Y) := Set.Ioi_subset_Ioi (min_le_right _ _)
  have hφ_meas_inv := hφ_meas.mono_set hsub_inv
  have hφ_bd_inv : ∀ᵐ (u : ℝ) ∂(volume.restrict (Set.Ioi Y⁻¹)),
      ‖φ (ofComplex (I * (u : ℂ)))‖ ≤ C * Real.exp (-π * u) :=
    ae_restrict_of_ae_restrict_of_subset hsub_inv hφ_bd
  have hφ_meas_Y := hφ_meas.mono_set hsub_Y
  have hφ_bd_Y : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi Y)),
      ‖φ (ofComplex (I * (t : ℂ)))‖ ≤ C * Real.exp (-π * t) :=
    ae_restrict_of_ae_restrict_of_subset hsub_Y hφ_bd
  obtain ⟨fvM, hfvM_eq, hfvM_rad, _, hfvM_sem⟩ :=
    exists_schwartzMap_vertPiece (inv_pos.mpr hY) hC (-1) hφ_meas_inv hφ_bd_inv
  obtain ⟨fvP, hfvP_eq, hfvP_rad, _, hfvP_sem⟩ :=
    exists_schwartzMap_vertPiece (inv_pos.mpr hY) hC 1 hφ_meas_inv hφ_bd_inv
  obtain ⟨fv0, hfv0_eq, hfv0_rad, _, hfv0_sem⟩ :=
    exists_schwartzMap_vertPiece (inv_pos.mpr hY) hC 0 hφ_meas_inv hφ_bd_inv
  obtain ⟨fup, hfup_eq, hfup_rad, _, hfup_sem⟩ :=
    exists_schwartzMap_upPiece hY hC hφ_meas_Y hφ_bd_Y
  have hmap_shift : ∀ (a b c : ℝ),
      Measure.map (fun x : ℝ => x + c) (volume.restrict (Set.Ioc a b)) =
        volume.restrict (Set.Ioc (a + c) (b + c)) := by
    intro a b c
    ext s hs
    have hmc : Measurable (fun x : ℝ => x + c) := measurable_add_const c
    rw [Measure.map_apply hmc hs, Measure.restrict_apply (hmc hs), Measure.restrict_apply hs]
    have hpre : (fun x : ℝ => x + c) ⁻¹' s ∩ Set.Ioc a b =
        (fun x : ℝ => x + c) ⁻¹' (s ∩ Set.Ioc (a + c) (b + c)) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
    rw [hpre, ← Measure.map_apply hmc (hs.inter measurableSet_Ioc),
      MeasureTheory.map_add_right_eq_self]
  have hL_meas : AEStronglyMeasurable
      (fun x : ℝ => g3 (ofComplex (((x + 1 : ℝ) : ℂ) + (Y : ℂ) * I)))
      (volume.restrict (Set.Ioc (-1) 0)) := by
    have hmeas_shift : QuasiMeasurePreserving (fun x : ℝ => x + 1)
        (volume.restrict (Set.Ioc (-1) 0)) (volume.restrict (Set.Icc (-1) 1)) := by
      refine ⟨(measurable_add_const 1).aemeasurable, ?_⟩
      rw [hmap_shift (-1) 0 1, show (-1 : ℝ) + 1 = 0 by norm_num, zero_add]
      exact (Measure.restrict_mono
        (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc (by norm_num) le_rfl))
        le_rfl).absolutelyContinuous
    exact hg3_meas.comp_quasiMeasurePreserving hmeas_shift
  have hR_meas : AEStronglyMeasurable
      (fun x : ℝ => g3 (ofComplex (((x - 1 : ℝ) : ℂ) + (Y : ℂ) * I)))
      (volume.restrict (Set.Ioc 0 1)) := by
    have hmeas_shift : QuasiMeasurePreserving (fun x : ℝ => x - 1)
        (volume.restrict (Set.Ioc 0 1)) (volume.restrict (Set.Icc (-1) 1)) := by
      refine ⟨(measurable_sub_const 1).aemeasurable, ?_⟩
      have hmap : Measure.map (fun x : ℝ => x - 1) (volume.restrict (Set.Ioc 0 1)) =
          volume.restrict (Set.Ioc (-1) 0) := by
        simpa [sub_eq_add_neg] using hmap_shift 0 1 (-1)
      rw [hmap]
      exact (Measure.restrict_mono
        (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl (by norm_num)))
        le_rfl).absolutelyContinuous
    exact hg3_meas.comp_quasiMeasurePreserving hmeas_shift
  obtain ⟨fL, hfL_eq, hfL_rad, _, hfL_sem⟩ :=
    exists_schwartzMap_horPiece (by norm_num : (-1 : ℝ) ≤ 0) hY hC hL_meas
      (fun x hx => hg3_bd (x + 1) ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  obtain ⟨fR, hfR_eq, hfR_rad, _, hfR_sem⟩ :=
    exists_schwartzMap_horPiece (by norm_num : (0 : ℝ) ≤ 1) hY hC hR_meas
      (fun x hx => hg3_bd (x - 1) ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  let f : 𝓢(E8, ℂ) :=
    (1 / 2 : ℂ) • ((-s.sign * I) • (fvM + fvP - (2 : ℂ) • fv0) + fL - fR + (2 * I) • fup)
  refine ⟨f, fun x => ?_, ?_, fun p q => ?_⟩
  · have hcexp_vert : ∀ (c : ℝ) (u : ℝ), (0 : ℝ) < u →
        cexp (π * I * ((c : ℂ) + I / (u : ℂ)) * ((‖x‖ ^ 2 : ℝ) : ℂ)) =
          cexp (π * I * (c : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)) *
            cexp (-π * ((‖x‖ ^ 2 : ℝ) : ℂ) / (u : ℂ)) := by
      intro c u hu
      rw [← Complex.exp_add]
      congr 1
      have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
      field_simp [hu0]; ring_nf; rw [Complex.I_sq]; ring
    have hfv_rel : ∀ c : ℝ,
        (∫ u in Set.Ioi Y⁻¹, ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) *
          cexp (π * I * ((c : ℂ) + I / (u : ℂ)) * ((‖x‖ ^ 2 : ℝ) : ℂ))) =
        cexp (π * I * (c : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)) *
          ∫ u in Set.Ioi Y⁻¹, ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) *
            cexp (-π * ((‖x‖ ^ 2 : ℝ) : ℂ) / (u : ℂ)) := by
      intro c
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [hcexp_vert c u ((inv_pos.mpr hY).trans hu)]; ring
    simp only [f, TrectVal, TraysVal, TvertVal, ThorLVal, ThorRVal, TupVal, smul_apply, add_apply,
      sub_apply, smul_eq_mul, hfvM_eq, hfvP_eq, hfv0_eq, hfL_eq, hfR_eq, hfup_eq, hfv_rel]
    simp only [Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero, mul_zero, zero_mul,
      Complex.exp_zero, one_mul, mul_neg, neg_mul, mul_one]
    ring
  · intro x y hxy
    simp only [f, smul_apply, add_apply, sub_apply, smul_eq_mul]
    rw [hfvM_rad x y hxy, hfvP_rad x y hxy, hfv0_rad x y hxy, hfL_rad x y hxy, hfR_rad x y hxy,
      hfup_rad x y hxy]
  · have hsign : ‖s.sign‖ = 1 := by cases s <;> simp [Sector.sign]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have h2I : ‖(2 * I : ℂ)‖ = 2 := by simp
    have hsi : ‖(-s.sign * I : ℂ)‖ = 1 := by rw [norm_mul, norm_neg, hsign, Complex.norm_I, mul_one]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    have hsem_f : SchwartzMap.seminorm ℝ p q f ≤
        (1 / 2 : ℝ) * (SchwartzMap.seminorm ℝ p q fvM + SchwartzMap.seminorm ℝ p q fvP +
          2 * SchwartzMap.seminorm ℝ p q fv0 + SchwartzMap.seminorm ℝ p q fL +
          SchwartzMap.seminorm ℝ p q fR + 2 * SchwartzMap.seminorm ℝ p q fup) := by
      have hsub_le : ∀ a b : 𝓢(E8, ℂ),
          SchwartzMap.seminorm ℝ p q (a - b) ≤
            SchwartzMap.seminorm ℝ p q a + SchwartzMap.seminorm ℝ p q b := fun a b => by
        rw [sub_eq_add_neg]
        exact (map_add_le_add _ a (-b)).trans (by rw [map_neg_eq_map])
      have hsmul_eq : ∀ (c : ℂ) (g : 𝓢(E8, ℂ)),
          SchwartzMap.seminorm ℝ p q (c • g) = ‖c‖ * SchwartzMap.seminorm ℝ p q g := fun c g => by
        rw [seminorm_real_eq_complex, seminorm_real_eq_complex, map_smul_eq_mul]
      calc SchwartzMap.seminorm ℝ p q f
          = (1 / 2 : ℝ) * SchwartzMap.seminorm ℝ p q
              ((-s.sign * I) • (fvM + fvP - (2 : ℂ) • fv0) + fL - fR + (2 * I) • fup) := by
            rw [hsmul_eq, hhalf]
        _ ≤ (1 / 2 : ℝ) * (SchwartzMap.seminorm ℝ p q
              ((-s.sign * I) • (fvM + fvP - (2 : ℂ) • fv0) + fL - fR) +
              SchwartzMap.seminorm ℝ p q ((2 * I) • fup)) := by
            gcongr; exact map_add_le_add _ _ _
        _ ≤ (1 / 2 : ℝ) * ((SchwartzMap.seminorm ℝ p q
              ((-s.sign * I) • (fvM + fvP - (2 : ℂ) • fv0) + fL) +
              SchwartzMap.seminorm ℝ p q fR) + 2 * SchwartzMap.seminorm ℝ p q fup) := by
            gcongr
            · exact hsub_le _ _
            · rw [hsmul_eq, h2I]
        _ ≤ (1 / 2 : ℝ) * (((SchwartzMap.seminorm ℝ p q
              ((-s.sign * I) • (fvM + fvP - (2 : ℂ) • fv0)) + SchwartzMap.seminorm ℝ p q fL) +
              SchwartzMap.seminorm ℝ p q fR) + 2 * SchwartzMap.seminorm ℝ p q fup) := by
            gcongr; exact map_add_le_add _ _ _
        _ ≤ (1 / 2 : ℝ) * (SchwartzMap.seminorm ℝ p q fvM + SchwartzMap.seminorm ℝ p q fvP +
              2 * SchwartzMap.seminorm ℝ p q fv0 + SchwartzMap.seminorm ℝ p q fL +
              SchwartzMap.seminorm ℝ p q fR + 2 * SchwartzMap.seminorm ℝ p q fup) := by
            have hv : SchwartzMap.seminorm ℝ p q ((-s.sign * I) • (fvM + fvP - (2 : ℂ) • fv0)) ≤
                SchwartzMap.seminorm ℝ p q fvM + SchwartzMap.seminorm ℝ p q fvP +
                  2 * SchwartzMap.seminorm ℝ p q fv0 := by
              rw [hsmul_eq, hsi, one_mul]
              calc SchwartzMap.seminorm ℝ p q (fvM + fvP - (2 : ℂ) • fv0)
                  ≤ SchwartzMap.seminorm ℝ p q (fvM + fvP) +
                      SchwartzMap.seminorm ℝ p q ((2 : ℂ) • fv0) := hsub_le _ _
                _ ≤ (SchwartzMap.seminorm ℝ p q fvM + SchwartzMap.seminorm ℝ p q fvP) +
                      2 * SchwartzMap.seminorm ℝ p q fv0 := by
                    gcongr
                    · exact map_add_le_add _ _ _
                    · rw [hsmul_eq, h2]
            linarith
    have hfv0_le : SchwartzMap.seminorm ℝ p q fv0 ≤
        schwartzGaussianConst 8 p q π * C *
          ∫ u in Set.Ioi Y⁻¹,
            (Y⁻¹)⁻¹ ^ 4 * Real.exp (-(π / 2) * u) * (1 + π * (1 + (Y⁻¹)⁻¹)) ^ q := by
      refine (hfv0_sem p q).trans ?_
      have hpos := schwartzGaussianConst_pos 8 p q Real.pi_pos
      have hmono : (∫ u in Set.Ioi Y⁻¹,
            (Y⁻¹)⁻¹ ^ 4 * Real.exp (-(π / 2) * u) * (1 + π * (|(0 : ℝ)| + (Y⁻¹)⁻¹)) ^ q) ≤
          ∫ u in Set.Ioi Y⁻¹,
            (Y⁻¹)⁻¹ ^ 4 * Real.exp (-(π / 2) * u) * (1 + π * (1 + (Y⁻¹)⁻¹)) ^ q := by
        refine setIntegral_mono_on ?_ ?_ measurableSet_Ioi fun u _ => ?_
        · have heq : (fun u : ℝ => (Y⁻¹)⁻¹ ^ 4 * Real.exp (-(π / 2) * u) *
              (1 + π * (|(0 : ℝ)| + (Y⁻¹)⁻¹)) ^ q) = fun u =>
              ((Y⁻¹)⁻¹ ^ 4 * (1 + π * (|(0 : ℝ)| + (Y⁻¹)⁻¹)) ^ q) *
                Real.exp (-(π / 2) * u) := by ext u; ring
          rw [heq]; exact (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) Y⁻¹).const_mul _
        · have heq : (fun u : ℝ => (Y⁻¹)⁻¹ ^ 4 * Real.exp (-(π / 2) * u) *
              (1 + π * (1 + (Y⁻¹)⁻¹)) ^ q) = fun u =>
              ((Y⁻¹)⁻¹ ^ 4 * (1 + π * (1 + (Y⁻¹)⁻¹)) ^ q) *
                Real.exp (-(π / 2) * u) := by ext u; ring
          rw [heq]; exact (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) Y⁻¹).const_mul _
        · gcongr; simp
      gcongr
    have hfvM_le := hfvM_sem p q
    have hfvP_le := hfvP_sem p q
    have hfL_le := hfL_sem p q
    have hfR_le := hfR_sem p q
    have hfup_le := hfup_sem p q
    simp only [abs_neg, abs_one, abs_zero, max_eq_left zero_le_one, max_eq_right zero_le_one,
      sub_neg_eq_add, zero_add, sub_zero, mul_one] at hfvM_le hfvP_le hfL_le hfR_le
    let Iv : ℝ := ∫ u in Set.Ioi Y⁻¹,
      (Y⁻¹)⁻¹ ^ 4 * Real.exp (-(π / 2) * u) * (1 + π * (1 + (Y⁻¹)⁻¹)) ^ q
    let Iu : ℝ := ∫ t in Set.Ioi Y, Real.exp (-(π / 2) * t) * (1 + π * t) ^ q
    change SchwartzMap.seminorm ℝ p q f ≤
      (2 * schwartzGaussianConst 8 p q π * Iv +
        schwartzGaussianConst 8 p q (π * Y) * Real.exp (π * Y) * (1 + π * (1 + Y)) ^ q +
        schwartzGaussianConst 8 p q (π * Y) * Iu) * C
    calc SchwartzMap.seminorm ℝ p q f
        ≤ (1 / 2 : ℝ) * (schwartzGaussianConst 8 p q π * C * Iv +
            schwartzGaussianConst 8 p q π * C * Iv +
            2 * (schwartzGaussianConst 8 p q π * C * Iv) +
            schwartzGaussianConst 8 p q (π * Y) * C * Real.exp (π * Y) * (1 + π * (1 + Y)) ^ q +
            schwartzGaussianConst 8 p q (π * Y) * C * Real.exp (π * Y) * (1 + π * (1 + Y)) ^ q +
            2 * (schwartzGaussianConst 8 p q (π * Y) * C * Iu)) := by linarith
      _ = (2 * schwartzGaussianConst 8 p q π * Iv +
            schwartzGaussianConst 8 p q (π * Y) * Real.exp (π * Y) * (1 + π * (1 + Y)) ^ q +
            schwartzGaussianConst 8 p q (π * Y) * Iu) * C := by ring

/-- Zero-residue Cauchy detour equivalence for `TvertDetourVal = TvertVal`: if `φ ∘ ofComplex` is
holomorphic on an open neighborhood `V` of `[-1/3, 0] × [Y⁻¹, Ytop]` away from a finite set `s_fin`
of removable singularities inside `(-1/3, 0] × (Y⁻¹, Ytop)`, then `TvertDetourVal = TvertVal`. -/
private lemma TvertDetourVal_eq_TvertVal (s : Sector) {Y Ytop : ℝ} (hY : 0 < Y)
    (hYtop : Y⁻¹ < Ytop) {φ : ℍ → ℂ} {V : Set ℂ} {s_fin : Finset ℂ} (r2 : ℝ)
    (hV_open : IsOpen V)
    (hR_sub : Set.Icc (-1 / 3 : ℝ) 0 ×ℂ Set.Icc Y⁻¹ Ytop ⊆ V)
    (hs_in : ∀ c ∈ s_fin, c.re ∈ Set.Ioc (-1 / 3 : ℝ) 0 ∧ c.im ∈ Set.Ioo Y⁻¹ Ytop)
    (hφ_diff : DifferentiableOn ℂ (fun w => φ (ofComplex w)) (V \ (s_fin : Set ℂ)))
    (hφ_lim : ∀ c ∈ s_fin, ∃ L : ℂ, Tendsto (fun w => φ (ofComplex w)) (𝓝[≠] c) (𝓝 L))
    (hφ_int : IntegrableOn (fun u : ℝ =>
        ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) * cexp (-π * (r2 : ℂ) / (u : ℂ)))
      (Set.Ioi Y⁻¹) volume) :
    TvertDetourVal s Y Ytop φ r2 = TvertVal s Y φ r2 := by
  have hYinv : 0 < Y⁻¹ := inv_pos.mpr hY
  let V' : Set ℂ := V ∩ upperHalfPlaneSet
  have hV'_open : IsOpen V' := hV_open.inter isOpen_upperHalfPlaneSet
  have hR_sub' : Set.Icc (-1 / 3 : ℝ) 0 ×ℂ Set.Icc Y⁻¹ Ytop ⊆ V' := fun w hw =>
    ⟨hR_sub hw, lt_of_lt_of_le hYinv hw.2.1⟩
  let H : ℂ → ℂ := fun w =>
    -s.sign * (w ^ 4)⁻¹ * φ (ofComplex w) * cexp (π * I * (-w⁻¹) * (r2 : ℂ))
  have hH_diff : DifferentiableOn ℂ H (V' \ (s_fin : Set ℂ)) := by
    intro w ⟨⟨hwV, hwim⟩, hws⟩
    have hw0 : w ≠ 0 := fun h => by
      have : 0 < w.im := hwim; rw [h, Complex.zero_im] at this; exact lt_irrefl 0 this
    have hd1 : DifferentiableWithinAt ℂ (fun u : ℂ => -s.sign * (u ^ 4)⁻¹) (V' \ ↑s_fin) w :=
      (differentiableWithinAt_const _).mul
        ((differentiableWithinAt_id.pow 4).inv (pow_ne_zero 4 hw0))
    have hd2 : DifferentiableWithinAt ℂ (fun u => φ (ofComplex u)) (V' \ ↑s_fin) w :=
      (hφ_diff w ⟨hwV, hws⟩).mono (Set.sdiff_subset_sdiff_left Set.inter_subset_left)
    have hd3 : DifferentiableWithinAt ℂ (fun u : ℂ => cexp (π * I * (-u⁻¹) * (r2 : ℂ)))
        (V' \ ↑s_fin) w :=
      (((differentiableWithinAt_const _).mul (differentiableWithinAt_id.inv hw0).neg).mul
        (differentiableWithinAt_const _)).cexp
    exact (hd1.mul hd2).mul hd3
  have hH_lim : ∀ c ∈ s_fin, ∃ L : ℂ, Tendsto H (𝓝[≠] c) (𝓝 L) := by
    intro c hc
    have hc_im : 0 < c.im := hYinv.trans (hs_in c hc).2.1
    have hc0 : c ≠ 0 := fun h => by rw [h, Complex.zero_im] at hc_im; exact lt_irrefl 0 hc_im
    obtain ⟨L, hL⟩ := hφ_lim c hc
    have hc1 : ContinuousAt (fun u : ℂ => -s.sign * (u ^ 4)⁻¹) c :=
      continuousAt_const.mul ((continuousAt_id.pow 4).inv₀ (pow_ne_zero 4 hc0))
    have hc3 : ContinuousAt (fun u : ℂ => cexp (π * I * (-u⁻¹) * (r2 : ℂ))) c :=
      ((continuousAt_const.mul (continuousAt_id.inv₀ hc0).neg).mul continuousAt_const).cexp
    exact ⟨_, ((hc1.tendsto.mono_left nhdsWithin_le_nhds).mul hL).mul
      (hc3.tendsto.mono_left nhdsWithin_le_nhds)⟩
  -- Extend `H` holomorphically across `s_fin` on `V'`
  have hex_ext : ∀ (sf : Finset ℂ) {U : Set ℂ}, IsOpen U →
      DifferentiableOn ℂ H (U \ (sf : Set ℂ)) →
      (∀ c ∈ sf, ∃ L : ℂ, Tendsto H (𝓝[≠] c) (𝓝 L)) →
      ∃ G : ℂ → ℂ, DifferentiableOn ℂ G U ∧ ∀ w, w ∉ sf → G w = H w := by
    intro sf
    induction sf using Finset.induction_on with
    | empty => intro U _ hd _; exact ⟨H, by simpa using hd, fun _ _ => rfl⟩
    | @insert c sf' hnot ih =>
      intro U hU hd hlim
      have hU' : IsOpen (U \ {c}) := hU.sdiff isClosed_singleton
      have hd' : DifferentiableOn ℂ H ((U \ {c}) \ (sf' : Set ℂ)) :=
        hd.mono fun w hw => by
          simp only [Set.mem_sdiff, Finset.coe_insert, Set.mem_insert_iff, not_or] at hw ⊢
          exact ⟨hw.1.1, hw.1.2, hw.2⟩
      obtain ⟨G₁, hG₁_diff, hG₁_eq⟩ :=
        ih hU' hd' (fun x hx => hlim x (Finset.mem_insert_of_mem hx))
      obtain ⟨L, hL⟩ := hlim c (Finset.mem_insert_self c sf')
      by_cases hcU : c ∈ U
      · let G : ℂ → ℂ := Function.update G₁ c L
        have hG₁_tend : Tendsto G₁ (𝓝[≠] c) (𝓝 L) := by
          refine hL.congr' ?_
          have hopen : IsOpen ((sf' : Set ℂ)ᶜ) := sf'.finite_toSet.isClosed.isOpen_compl
          filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hnot)] with w hw
          exact (hG₁_eq w hw).symm
        have hG_diff : DifferentiableOn ℂ G U := by
          rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff (hU.mem_nhds hcU)]
          exact ⟨hG₁_diff.congr fun w hw => Function.update_of_ne hw.2 L G₁,
            continuousAt_update_same.mpr hG₁_tend⟩
        refine ⟨G, hG_diff, fun w hw => ?_⟩
        have hne : w ≠ c := fun h => hw (h ▸ Finset.mem_insert_self c sf')
        have hns' : w ∉ sf' := fun h => hw (Finset.mem_insert_of_mem h)
        simp only [G]; rw [Function.update_of_ne hne, hG₁_eq w hns']
      · refine ⟨G₁, hG₁_diff.mono fun w hw => ⟨hw, fun h => hcU (h ▸ hw)⟩,
          fun w hw => hG₁_eq w fun h => hw (Finset.mem_insert_of_mem h)⟩
  obtain ⟨G, hG_diff, hG_eq⟩ := hex_ext s_fin hV'_open hH_diff hH_lim
  have hrect_sub : Set.uIcc ((-1 / 3 : ℂ) + (Y⁻¹ : ℂ) * I).re ((0 : ℂ) + (Ytop : ℂ) * I).re ×ℂ
      Set.uIcc ((-1 / 3 : ℂ) + (Y⁻¹ : ℂ) * I).im ((0 : ℂ) + (Ytop : ℂ) * I).im ⊆ V' := by
    have hre : Set.uIcc ((-1 / 3 : ℂ) + (Y⁻¹ : ℂ) * I).re ((0 : ℂ) + (Ytop : ℂ) * I).re =
        Set.Icc (-1 / 3 : ℝ) 0 := by simp [Set.uIcc_of_le (by norm_num : (-1 / 3 : ℝ) ≤ 0)]
    have him : Set.uIcc ((-1 / 3 : ℂ) + (Y⁻¹ : ℂ) * I).im ((0 : ℂ) + (Ytop : ℂ) * I).im =
        Set.Icc Y⁻¹ Ytop := by simp [Set.uIcc_of_le hYtop.le]
    rw [hre, him]; exact hR_sub'
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G
    ((-1 / 3 : ℂ) + (Y⁻¹ : ℂ) * I) ((0 : ℂ) + (Ytop : ℂ) * I) (hG_diff.mono hrect_sub)
  have hzre : ((-1 / 3 : ℂ) + (Y⁻¹ : ℂ) * I).re = -1 / 3 := by simp
  have hzim : ((-1 / 3 : ℂ) + (Y⁻¹ : ℂ) * I).im = Y⁻¹ := by simp
  have hwre : ((0 : ℂ) + (Ytop : ℂ) * I).re = 0 := by simp
  have hwim : ((0 : ℂ) + (Ytop : ℂ) * I).im = Ytop := by simp
  rw [hzre, hzim, hwre, hwim] at hcauchy
  simp only [smul_eq_mul, Complex.ofReal_inv] at hcauchy
  have hnot_bot : ∀ x : ℝ, (x : ℂ) + (Y⁻¹ : ℂ) * I ∉ s_fin := fun x hx => by
    have := (hs_in _ hx).2.1; simp at this
  have hnot_top : ∀ x : ℝ, (x : ℂ) + (Ytop : ℂ) * I ∉ s_fin := fun x hx => by
    have := (hs_in _ hx).2.2; simp at this
  have hnot_left : ∀ y : ℝ, (-1 / 3 : ℂ) + (y : ℂ) * I ∉ s_fin := fun y hy => by
    have := (hs_in _ hy).1.1; simp at this
  have hfin_right : ({u : ℝ | (0 : ℂ) + (u : ℂ) * I ∈ (s_fin : Set ℂ)}).Finite := by
    refine s_fin.finite_toSet.preimage fun u _ v _ huv => ?_
    have := congrArg Complex.im huv
    simpa using this
  have hae_right : ∀ᵐ (u : ℝ) ∂volume, (0 : ℂ) + (u : ℂ) * I ∉ s_fin := by
    rw [ae_iff]; simp only [not_not]; exact hfin_right.measure_zero volume
  have hG_bot : (∫ x in (-1 / 3 : ℝ)..0, G ((x : ℂ) + (Y⁻¹ : ℂ) * I)) =
      ∫ x in (-1 / 3 : ℝ)..0, H ((x : ℂ) + (Y⁻¹ : ℂ) * I) :=
    intervalIntegral.integral_congr fun x _ => hG_eq _ (hnot_bot x)
  have hG_top : (∫ x in (-1 / 3 : ℝ)..0, G ((x : ℂ) + (Ytop : ℂ) * I)) =
      ∫ x in (-1 / 3 : ℝ)..0, H ((x : ℂ) + (Ytop : ℂ) * I) :=
    intervalIntegral.integral_congr fun x _ => hG_eq _ (hnot_top x)
  have hG_left : (∫ y in Y⁻¹..Ytop, G (((-1 / 3 : ℝ) : ℂ) + (y : ℂ) * I)) =
      ∫ y in Y⁻¹..Ytop, H ((-1 / 3 : ℂ) + (y : ℂ) * I) :=
    intervalIntegral.integral_congr fun y _ => by
      have : (((-1 / 3 : ℝ) : ℂ) + (y : ℂ) * I) = (-1 / 3 : ℂ) + (y : ℂ) * I := by push_cast; ring
      rw [this, hG_eq _ (hnot_left y)]
  have hG_right : I * (∫ y in Y⁻¹..Ytop, G (((0 : ℝ) : ℂ) + (y : ℂ) * I)) =
      -s.sign * I * ∫ u in Set.Ioc Y⁻¹ Ytop,
        ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) * cexp (-π * (r2 : ℂ) / (u : ℂ)) := by
    rw [intervalIntegral.integral_of_le hYtop.le, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hae_right] with u hu hnot_u
    have hu0 : (0 : ℝ) < u := hYinv.trans hu.1
    have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
    have h0 : ((0 : ℝ) : ℂ) + (u : ℂ) * I = (0 : ℂ) + (u : ℂ) * I := by simp
    rw [h0, hG_eq _ hnot_u]
    simp only [H, zero_add]
    have hmul : (u : ℂ) * I = I * (u : ℂ) := mul_comm _ _
    have hpow4 : ((u : ℂ) * I) ^ 4 = (u : ℂ) ^ 4 := by
      rw [mul_pow, show (I : ℂ) ^ 4 = 1 by calc (I : ℂ) ^ 4 = (I ^ 2) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [Complex.I_sq]
        _ = 1 := by norm_num, mul_one]
    have harg : π * I * -((u : ℂ) * I)⁻¹ * (r2 : ℂ) = -π * (r2 : ℂ) / (u : ℂ) := by
      field_simp [huC, Complex.I_ne_zero]
    rw [hpow4, harg, hmul]; ring
  rw [hG_bot, hG_top, hG_left] at hcauchy
  have hsplit : (∫ u in Set.Ioi Y⁻¹,
      ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) * cexp (-π * (r2 : ℂ) / (u : ℂ))) =
      (∫ u in Set.Ioc Y⁻¹ Ytop,
        ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) * cexp (-π * (r2 : ℂ) / (u : ℂ))) +
      (∫ u in Set.Ioi Ytop,
        ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) * cexp (-π * (r2 : ℂ) / (u : ℂ))) := by
    have hunion : Set.Ioi Y⁻¹ = Set.Ioc Y⁻¹ Ytop ∪ Set.Ioi Ytop :=
      (Set.Ioc_union_Ioi_eq_Ioi hYtop.le).symm
    have hdisj : Disjoint (Set.Ioc Y⁻¹ Ytop) (Set.Ioi Ytop) := Set.Ioc_disjoint_Ioi le_rfl
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi
      (hφ_int.mono_set (Set.Ioc_subset_Ioi_self))
      (hφ_int.mono_set (Set.Ioi_subset_Ioi hYtop.le))]
  dsimp only [TvertDetourVal, TvertVal]
  rw [hsplit, mul_add]
  linear_combination -hcauchy + hG_right

/-- Zero-residue Cauchy detour equivalence for `TupDetourVal = TupVal`. -/
private lemma TupDetourVal_eq_TupVal {Y Ytop : ℝ} (hYtop : Y < Ytop)
    {φ : ℍ → ℂ} {V : Set ℂ} {s_fin : Finset ℂ} (r2 : ℝ)
    (hV_open : IsOpen V)
    (hR_sub : Set.Icc (-1 / 3 : ℝ) 0 ×ℂ Set.Icc Y Ytop ⊆ V)
    (hs_in : ∀ c ∈ s_fin, c.re ∈ Set.Ioc (-1 / 3 : ℝ) 0 ∧ c.im ∈ Set.Ioo Y Ytop)
    (hφ_diff : DifferentiableOn ℂ (fun w => φ (ofComplex w)) (V \ (s_fin : Set ℂ)))
    (hφ_lim : ∀ c ∈ s_fin, ∃ L : ℂ, Tendsto (fun w => φ (ofComplex w)) (𝓝[≠] c) (𝓝 L))
    (hφ_int : IntegrableOn (fun t : ℝ =>
        φ (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * (r2 : ℂ)))
      (Set.Ioi Y) volume) :
    TupDetourVal Y Ytop φ r2 = TupVal Y φ r2 := by
  let H : ℂ → ℂ := fun w => φ (ofComplex w) * cexp (π * I * w * (r2 : ℂ))
  have hH_diff : DifferentiableOn ℂ H (V \ (s_fin : Set ℂ)) := fun w hw =>
    (hφ_diff w hw).mul
      (((differentiableWithinAt_const _).mul differentiableWithinAt_id).mul
        (differentiableWithinAt_const _)).cexp
  have hH_lim : ∀ c ∈ s_fin, ∃ L : ℂ, Tendsto H (𝓝[≠] c) (𝓝 L) := by
    intro c hc
    obtain ⟨L, hL⟩ := hφ_lim c hc
    have hc2 : ContinuousAt (fun w : ℂ => cexp (π * I * w * (r2 : ℂ))) c :=
      ((continuousAt_const.mul continuousAt_id).mul continuousAt_const).cexp
    exact ⟨_, hL.mul (hc2.tendsto.mono_left nhdsWithin_le_nhds)⟩
  have hex_ext : ∀ (sf : Finset ℂ) {U : Set ℂ}, IsOpen U →
      DifferentiableOn ℂ H (U \ (sf : Set ℂ)) →
      (∀ c ∈ sf, ∃ L : ℂ, Tendsto H (𝓝[≠] c) (𝓝 L)) →
      ∃ G : ℂ → ℂ, DifferentiableOn ℂ G U ∧ ∀ w, w ∉ sf → G w = H w := by
    intro sf
    induction sf using Finset.induction_on with
    | empty => intro U _ hd _; exact ⟨H, by simpa using hd, fun _ _ => rfl⟩
    | @insert c sf' hnot ih =>
      intro U hU hd hlim
      have hU' : IsOpen (U \ {c}) := hU.sdiff isClosed_singleton
      have hd' : DifferentiableOn ℂ H ((U \ {c}) \ (sf' : Set ℂ)) :=
        hd.mono fun w hw => by
          simp only [Set.mem_sdiff, Finset.coe_insert, Set.mem_insert_iff, not_or] at hw ⊢
          exact ⟨hw.1.1, hw.1.2, hw.2⟩
      obtain ⟨G₁, hG₁_diff, hG₁_eq⟩ :=
        ih hU' hd' (fun x hx => hlim x (Finset.mem_insert_of_mem hx))
      obtain ⟨L, hL⟩ := hlim c (Finset.mem_insert_self c sf')
      by_cases hcU : c ∈ U
      · let G : ℂ → ℂ := Function.update G₁ c L
        have hG₁_tend : Tendsto G₁ (𝓝[≠] c) (𝓝 L) := by
          refine hL.congr' ?_
          have hopen : IsOpen ((sf' : Set ℂ)ᶜ) := sf'.finite_toSet.isClosed.isOpen_compl
          filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hnot)] with w hw
          exact (hG₁_eq w hw).symm
        have hG_diff : DifferentiableOn ℂ G U := by
          rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff (hU.mem_nhds hcU)]
          exact ⟨hG₁_diff.congr fun w hw => Function.update_of_ne hw.2 L G₁,
            continuousAt_update_same.mpr hG₁_tend⟩
        refine ⟨G, hG_diff, fun w hw => ?_⟩
        have hne : w ≠ c := fun h => hw (h ▸ Finset.mem_insert_self c sf')
        have hns' : w ∉ sf' := fun h => hw (Finset.mem_insert_of_mem h)
        simp only [G]; rw [Function.update_of_ne hne, hG₁_eq w hns']
      · refine ⟨G₁, hG₁_diff.mono fun w hw => ⟨hw, fun h => hcU (h ▸ hw)⟩,
          fun w hw => hG₁_eq w fun h => hw (Finset.mem_insert_of_mem h)⟩
  obtain ⟨G, hG_diff, hG_eq⟩ := hex_ext s_fin hV_open hH_diff hH_lim
  have hrect_sub : Set.uIcc ((-1 / 3 : ℂ) + (Y : ℂ) * I).re ((0 : ℂ) + (Ytop : ℂ) * I).re ×ℂ
      Set.uIcc ((-1 / 3 : ℂ) + (Y : ℂ) * I).im ((0 : ℂ) + (Ytop : ℂ) * I).im ⊆ V := by
    have hre : Set.uIcc ((-1 / 3 : ℂ) + (Y : ℂ) * I).re ((0 : ℂ) + (Ytop : ℂ) * I).re =
        Set.Icc (-1 / 3 : ℝ) 0 := by simp [Set.uIcc_of_le (by norm_num : (-1 / 3 : ℝ) ≤ 0)]
    have him : Set.uIcc ((-1 / 3 : ℂ) + (Y : ℂ) * I).im ((0 : ℂ) + (Ytop : ℂ) * I).im =
        Set.Icc Y Ytop := by simp [Set.uIcc_of_le hYtop.le]
    rw [hre, him]; exact hR_sub
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G
    ((-1 / 3 : ℂ) + (Y : ℂ) * I) ((0 : ℂ) + (Ytop : ℂ) * I) (hG_diff.mono hrect_sub)
  have hzre : ((-1 / 3 : ℂ) + (Y : ℂ) * I).re = -1 / 3 := by simp
  have hzim : ((-1 / 3 : ℂ) + (Y : ℂ) * I).im = Y := by simp
  have hwre : ((0 : ℂ) + (Ytop : ℂ) * I).re = 0 := by simp
  have hwim : ((0 : ℂ) + (Ytop : ℂ) * I).im = Ytop := by simp
  rw [hzre, hzim, hwre, hwim] at hcauchy
  simp only [smul_eq_mul] at hcauchy
  have hnot_bot : ∀ x : ℝ, (x : ℂ) + (Y : ℂ) * I ∉ s_fin := fun x hx => by
    have := (hs_in _ hx).2.1; simp at this
  have hnot_top : ∀ x : ℝ, (x : ℂ) + (Ytop : ℂ) * I ∉ s_fin := fun x hx => by
    have := (hs_in _ hx).2.2; simp at this
  have hnot_left : ∀ y : ℝ, (-1 / 3 : ℂ) + (y : ℂ) * I ∉ s_fin := fun y hy => by
    have := (hs_in _ hy).1.1; simp at this
  have hfin_right : ({t : ℝ | (0 : ℂ) + (t : ℂ) * I ∈ (s_fin : Set ℂ)}).Finite := by
    refine s_fin.finite_toSet.preimage fun u _ v _ huv => ?_
    have := congrArg Complex.im huv
    simpa using this
  have hae_right : ∀ᵐ (t : ℝ) ∂volume, (0 : ℂ) + (t : ℂ) * I ∉ s_fin := by
    rw [ae_iff]; simp only [not_not]; exact hfin_right.measure_zero volume
  have hG_bot : (∫ x in (-1 / 3 : ℝ)..0, G ((x : ℂ) + (Y : ℂ) * I)) =
      ∫ x in (-1 / 3 : ℝ)..0, H ((x : ℂ) + (Y : ℂ) * I) :=
    intervalIntegral.integral_congr fun x _ => hG_eq _ (hnot_bot x)
  have hG_top : (∫ x in (-1 / 3 : ℝ)..0, G ((x : ℂ) + (Ytop : ℂ) * I)) =
      ∫ x in (-1 / 3 : ℝ)..0, H ((x : ℂ) + (Ytop : ℂ) * I) :=
    intervalIntegral.integral_congr fun x _ => hG_eq _ (hnot_top x)
  have hG_left : (∫ y in Y..Ytop, G (((-1 / 3 : ℝ) : ℂ) + (y : ℂ) * I)) =
      ∫ y in Y..Ytop, H ((-1 / 3 : ℂ) + (y : ℂ) * I) :=
    intervalIntegral.integral_congr fun y _ => by
      have : (((-1 / 3 : ℝ) : ℂ) + (y : ℂ) * I) = (-1 / 3 : ℂ) + (y : ℂ) * I := by push_cast; ring
      rw [this, hG_eq _ (hnot_left y)]
  have hG_right : I * (∫ y in Y..Ytop, G (((0 : ℝ) : ℂ) + (y : ℂ) * I)) =
      I * ∫ t in Set.Ioc Y Ytop,
        φ (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * (r2 : ℂ)) := by
    rw [intervalIntegral.integral_of_le hYtop.le]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hae_right] with t _ hnot_t
    have h0 : ((0 : ℝ) : ℂ) + (t : ℂ) * I = (0 : ℂ) + (t : ℂ) * I := by simp
    rw [h0, hG_eq _ hnot_t]
    simp only [H, zero_add]
    have hmul : (t : ℂ) * I = I * (t : ℂ) := mul_comm _ _
    have harg : π * I * ((t : ℂ) * I) * (r2 : ℂ) = -π * (t : ℂ) * (r2 : ℂ) := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [harg, hmul]
  rw [hG_bot, hG_top, hG_left] at hcauchy
  have hsplit : (∫ t in Set.Ioi Y,
      φ (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * (r2 : ℂ))) =
      (∫ t in Set.Ioc Y Ytop,
        φ (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * (r2 : ℂ))) +
      (∫ t in Set.Ioi Ytop,
        φ (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * (r2 : ℂ))) := by
    have hunion : Set.Ioi Y = Set.Ioc Y Ytop ∪ Set.Ioi Ytop :=
      (Set.Ioc_union_Ioi_eq_Ioi hYtop.le).symm
    have hdisj : Disjoint (Set.Ioc Y Ytop) (Set.Ioi Ytop) := Set.Ioc_disjoint_Ioi le_rfl
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi
      (hφ_int.mono_set Set.Ioc_subset_Ioi_self)
      (hφ_int.mono_set (Set.Ioi_subset_Ioi hYtop.le))]
  dsimp only [TupDetourVal, TupVal]
  rw [hsplit, mul_add]
  linear_combination -2 * hcauchy + 2 * hG_right

/-- General height-shift identity for `TrectVal s Y₁ φ g3 r2 - TrectVal s Y₂ φ g3 r2`
(`0 < Y₁ < Y₂`) given the counterclockwise boundary integrals `resL`, `resR` of
`g3(z + 1) e^{πi z r²}` on `[-1, 0] × [Y₁, Y₂]` and `g3(z - 1) e^{πi z r²}` on
`[0, 1] × [Y₁, Y₂]`. -/
private lemma TrectVal_sub_eq_of_rect_integrals (s : Sector) {Y₁ Y₂ : ℝ}
    (hY₁ : 0 < Y₁) (hY₁₂ : Y₁ < Y₂) {φ g3 : ℍ → ℂ} {r2 : ℝ} {resL resR : ℂ}
    (hg3_def : ∀ z : ℍ, g3 z = s.sign * (z : ℂ) ^ 2 * φ (ModularGroup.S • z))
    (hsec : ∀ w : ℍ, g3 ((1 : ℝ) +ᵥ w) + g3 ((-1 : ℝ) +ᵥ w) - 2 * g3 w = 2 * φ w)
    (hφ_int_v : IntegrableOn (fun u : ℝ =>
        ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) * cexp (-π * (r2 : ℂ) / (u : ℂ)))
      (Set.Ioi Y₂⁻¹) volume)
    (hφ_int_u : IntegrableOn (fun t : ℝ =>
        φ (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * (r2 : ℂ)))
      (Set.Ioi Y₁) volume)
    (hg3_int_L : IntervalIntegrable (fun y : ℝ =>
        g3 (ofComplex ((1 : ℂ) + (y : ℂ) * I)) * cexp (π * I * ((y : ℂ) * I) * (r2 : ℂ)))
      volume Y₁ Y₂)
    (hg3_int_R : IntervalIntegrable (fun y : ℝ =>
        g3 (ofComplex ((-1 : ℂ) + (y : ℂ) * I)) * cexp (π * I * ((y : ℂ) * I) * (r2 : ℂ)))
      volume Y₁ Y₂)
    (hg3_int_0 : IntervalIntegrable (fun y : ℝ =>
        g3 (ofComplex ((y : ℂ) * I)) * cexp (π * I * ((y : ℂ) * I) * (r2 : ℂ)))
      volume Y₁ Y₂)
    (hrectL :
      ThorLVal Y₁ g3 r2 - ThorLVal Y₂ g3 r2 +
        I * (∫ y in Y₁..Y₂, g3 (ofComplex ((1 : ℂ) + (y : ℂ) * I)) *
          cexp (π * I * ((y : ℂ) * I) * (r2 : ℂ))) -
        I * (∫ y in Y₁..Y₂, g3 (ofComplex ((y : ℂ) * I)) *
          cexp (π * I * ((-1 : ℂ) + (y : ℂ) * I) * (r2 : ℂ))) = resL)
    (hrectR :
      -ThorRVal Y₁ g3 r2 + ThorRVal Y₂ g3 r2 +
        I * (∫ y in Y₁..Y₂, g3 (ofComplex ((y : ℂ) * I)) *
          cexp (π * I * ((1 : ℂ) + (y : ℂ) * I) * (r2 : ℂ))) -
        I * (∫ y in Y₁..Y₂, g3 (ofComplex ((-1 : ℂ) + (y : ℂ) * I)) *
          cexp (π * I * ((y : ℂ) * I) * (r2 : ℂ))) = resR) :
    TrectVal s Y₁ φ g3 r2 - TrectVal s Y₂ φ g3 r2 = (1 / 2 : ℂ) * (resL - resR) := by
  have hY₂ : 0 < Y₂ := hY₁.trans hY₁₂
  have hinv_lt : Y₂⁻¹ < Y₁⁻¹ := inv_strictAnti₀ hY₁ hY₁₂
  -- Change of variable `u = 1/y` on `(Y₂⁻¹, Y₁⁻¹]` in `TvertVal`
  have hvert_sub : TvertVal s Y₁ φ r2 - TvertVal s Y₂ φ r2 =
      -(I * ∫ y in Y₁..Y₂, g3 (ofComplex ((y : ℂ) * I)) *
        cexp (π * I * ((y : ℂ) * I) * (r2 : ℂ))) := by
    have hunion : Set.Ioi Y₂⁻¹ = Set.Ioc Y₂⁻¹ Y₁⁻¹ ∪ Set.Ioi Y₁⁻¹ :=
      (Set.Ioc_union_Ioi_eq_Ioi hinv_lt.le).symm
    have hdisj : Disjoint (Set.Ioc Y₂⁻¹ Y₁⁻¹) (Set.Ioi Y₁⁻¹) := Set.Ioc_disjoint_Ioi le_rfl
    have hsplit := setIntegral_union hdisj measurableSet_Ioi
      (hφ_int_v.mono_set Set.Ioc_subset_Ioi_self)
      (hφ_int_v.mono_set (Set.Ioi_subset_Ioi hinv_lt.le))
    rw [← hunion] at hsplit
    have hdiff_v : TvertVal s Y₁ φ r2 - TvertVal s Y₂ φ r2 =
        s.sign * I * ∫ u in Y₂⁻¹..Y₁⁻¹,
          ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) * cexp (-π * (r2 : ℂ) / (u : ℂ)) := by
      simp only [TvertVal, hsplit, intervalIntegral.integral_of_le hinv_lt.le]; ring
    rw [hdiff_v]
    -- Substitute `u = y⁻¹` (`du = -y⁻² dy`)
    have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos
      (a := Y₁) (b := Y₂) (f := fun y : ℝ => y⁻¹) (f' := fun y : ℝ => -(y ^ 2)⁻¹)
      (g := fun u : ℝ => ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) *
        cexp (-π * (r2 : ℂ) / (u : ℂ)))
      (continuousOn_inv₀.mono fun y hy => by
        rw [Set.uIcc_of_le hY₁₂.le] at hy; exact (hY₁.trans_le hy.1).ne')
      (fun y hy => hasDerivAt_inv (by rw [min_eq_left hY₁₂.le] at hy; exact (hY₁.trans hy.1).ne'))
      (fun y _ => neg_nonpos.mpr (by positivity))
    rw [intervalIntegral.integral_symm Y₁⁻¹ Y₂⁻¹, ← hsub, mul_neg]
    congr 1
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le hY₁₂.le] at hy
    have hy0 : 0 < y := hY₁.trans_le hy.1
    have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0.ne'
    let zy : ℍ := ⟨(y : ℂ) * I, by simpa using hy0⟩
    have hof_zy : ofComplex ((y : ℂ) * I) = zy :=
      UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using hy0)
    have hS_zy : ModularGroup.S • zy = ofComplex (I * ((y⁻¹ : ℝ) : ℂ)) := by
      have him : 0 < (I * ((y⁻¹ : ℝ) : ℂ)).im := by simpa using inv_pos.mpr hy0
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.ofComplex_apply_of_im_pos him,
        UpperHalfPlane.coe_mk]
      change (-((y : ℂ) * I))⁻¹ = I * ((y⁻¹ : ℝ) : ℂ)
      push_cast; field_simp [hyC, Complex.I_ne_zero]; simp [Complex.I_sq]
    rw [hof_zy, hg3_def zy, hS_zy]
    have hzy_sq : (zy : ℂ) ^ 2 = -((y : ℂ) ^ 2) := by
      change ((y : ℂ) * I) ^ 2 = _; rw [mul_pow, Complex.I_sq]; ring
    have harg : π * I * ((y : ℂ) * I) * (r2 : ℂ) = -π * (r2 : ℂ) / ((y⁻¹ : ℝ) : ℂ) := by
      push_cast; field_simp [hyC]; ring_nf; rw [Complex.I_sq]; ring
    simp only [Function.comp_apply]
    rw [hzy_sq, harg, Complex.real_smul]
    push_cast
    field_simp [hyC]
  have hup_sub : TupVal Y₁ φ r2 - TupVal Y₂ φ r2 =
      2 * I * ∫ y in Y₁..Y₂, φ (ofComplex (I * (y : ℂ))) * cexp (-π * (y : ℂ) * (r2 : ℂ)) := by
    have hunion : Set.Ioi Y₁ = Set.Ioc Y₁ Y₂ ∪ Set.Ioi Y₂ :=
      (Set.Ioc_union_Ioi_eq_Ioi hY₁₂.le).symm
    have hdisj : Disjoint (Set.Ioc Y₁ Y₂) (Set.Ioi Y₂) := Set.Ioc_disjoint_Ioi le_rfl
    have hsplit := setIntegral_union hdisj measurableSet_Ioi
      (hφ_int_u.mono_set Set.Ioc_subset_Ioi_self)
      (hφ_int_u.mono_set (Set.Ioi_subset_Ioi hY₁₂.le))
    rw [← hunion] at hsplit
    simp only [TupVal, hsplit, intervalIntegral.integral_of_le hY₁₂.le]; ring
  have hshiftL : (∫ y in Y₁..Y₂, g3 (ofComplex ((y : ℂ) * I)) *
        cexp (π * I * ((-1 : ℂ) + (y : ℂ) * I) * (r2 : ℂ))) =
      cexp (-π * I * (r2 : ℂ)) * ∫ y in Y₁..Y₂,
        g3 (ofComplex ((y : ℂ) * I)) * cexp (π * I * ((y : ℂ) * I) * (r2 : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    have he : cexp (π * I * ((-1 : ℂ) + (y : ℂ) * I) * (r2 : ℂ)) =
        cexp (-π * I * (r2 : ℂ)) * cexp (π * I * ((y : ℂ) * I) * (r2 : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [he]; ring
  have hshiftR : (∫ y in Y₁..Y₂, g3 (ofComplex ((y : ℂ) * I)) *
        cexp (π * I * ((1 : ℂ) + (y : ℂ) * I) * (r2 : ℂ))) =
      cexp (π * I * (r2 : ℂ)) * ∫ y in Y₁..Y₂,
        g3 (ofComplex ((y : ℂ) * I)) * cexp (π * I * ((y : ℂ) * I) * (r2 : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    have he : cexp (π * I * ((1 : ℂ) + (y : ℂ) * I) * (r2 : ℂ)) =
        cexp (π * I * (r2 : ℂ)) * cexp (π * I * ((y : ℂ) * I) * (r2 : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [he]; ring
  have hcomb_int :
      (∫ y in Y₁..Y₂, g3 (ofComplex ((1 : ℂ) + (y : ℂ) * I)) *
        cexp (π * I * ((y : ℂ) * I) * (r2 : ℂ))) +
      (∫ y in Y₁..Y₂, g3 (ofComplex ((-1 : ℂ) + (y : ℂ) * I)) *
        cexp (π * I * ((y : ℂ) * I) * (r2 : ℂ))) -
      2 * (∫ y in Y₁..Y₂, g3 (ofComplex ((y : ℂ) * I)) *
        cexp (π * I * ((y : ℂ) * I) * (r2 : ℂ))) =
      2 * (∫ y in Y₁..Y₂, φ (ofComplex (I * (y : ℂ))) * cexp (-π * (y : ℂ) * (r2 : ℂ))) := by
    rw [← intervalIntegral.integral_add hg3_int_L hg3_int_R,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hg3_int_L.add hg3_int_R) (hg3_int_0.const_mul 2),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le hY₁₂.le] at hy
    have hy0 : 0 < y := hY₁.trans_le hy.1
    let wy : ℍ := ⟨(y : ℂ) * I, by simpa using hy0⟩
    have h0 : ofComplex ((y : ℂ) * I) = wy :=
      UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using hy0)
    have h0' : ofComplex (I * (y : ℂ)) = wy := by
      rw [mul_comm]; exact h0
    have h1 : ofComplex ((1 : ℂ) + (y : ℂ) * I) = (1 : ℝ) +ᵥ wy := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using hy0), UpperHalfPlane.coe_vadd]
      simp [wy]
    have hm1 : ofComplex ((-1 : ℂ) + (y : ℂ) * I) = (-1 : ℝ) +ᵥ wy := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using hy0), UpperHalfPlane.coe_vadd]
      simp [wy]
    have harg : π * I * ((y : ℂ) * I) * (r2 : ℂ) = -π * (y : ℂ) * (r2 : ℂ) := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [h0, h0', h1, hm1, harg]
    linear_combination hsec wy * cexp (-π * (y : ℂ) * (r2 : ℂ))
  rw [hshiftL] at hrectL
  rw [hshiftR] at hrectR
  simp only [TrectVal, TraysVal]
  linear_combination (1 / 2 : ℂ) * hrectL - (1 / 2 : ℂ) * hrectR +
    (1 / 2 : ℂ) * (cexp (-π * I * (r2 : ℂ)) + cexp (π * I * (r2 : ℂ)) - 2) * hvert_sub +
    (1 / 2 : ℂ) * hup_sub - (1 / 2 : ℂ) * I * hcomb_int

end ContourOperators

/-! ### Section 4: Holomorphic Schwartz families `F_s`, `B_s` on `{Im τ > 7/10}` and Fourier
eigenfunction identity -/

section UpperHalfStripFamily

/-- Continuous `ℝ`-linear evaluation of a continuous `q`-multilinear map at a vector tuple `v`. -/
private def evalMultilinear {q : ℕ} (v : Fin q → E8) :
    ContinuousMultilinearMap ℝ (fun _ : Fin q => E8) ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun L => L v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (∏ i, ‖v i‖)
    fun L => by simpa [mul_comm] using L.le_opNorm v

@[simp]
private lemma evalMultilinear_apply {q : ℕ} (v : Fin q → E8)
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin q => E8) ℂ) :
    evalMultilinear v L = L v := rfl

/-- Polynomial-in-`z` representation of the `q`-th Fréchet derivative of the complex Gaussian
`y ↦ cexp (π i z ‖y‖^2)` at `x` along `v`. -/
private lemma exists_poly_rep_iteratedFDeriv_gaussian :
    ∀ (q : ℕ) (v : Fin q → E8),
      ∃ (M : ℕ) (P : ℕ → E8 → ℂ),
        (∀ j, ContDiff ℝ ∞ (P j)) ∧
        ∀ (z : ℂ) (x : E8),
          iteratedFDeriv ℝ q
              (fun y : E8 => cexp (π * I * z * ((‖y‖ ^ 2 : ℝ) : ℂ))) x v =
            (∑ j ∈ Finset.range M, z ^ j * P j x) *
              cexp (π * I * z * ((‖x‖ ^ 2 : ℝ) : ℂ)) := by
  intro q
  induction q with
  | zero =>
    intro v
    refine ⟨1, fun _ _ => 1, fun _ => contDiff_const, fun z x => ?_⟩
    simp [iteratedFDeriv_zero_apply]
  | succ q ih =>
    intro v
    obtain ⟨M, P, hP_sm, hP_eq⟩ := ih (Fin.tail v)
    let w : E8 := v 0
    let evL : (E8 →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ w
    let P' : ℕ → E8 → ℂ := fun j y =>
      (if j < M then fderiv ℝ (P j) y w else 0) +
        (if 0 < j ∧ j ≤ M then
          π * I * (((2 : ℝ) * inner ℝ y w : ℝ) : ℂ) * P (j - 1) y
        else 0)
    have hP'_sm : ∀ j, ContDiff ℝ ∞ (P' j) := by
      intro j
      have h1 : ContDiff ℝ ∞ (fun y : E8 => if j < M then fderiv ℝ (P j) y w else 0) := by
        by_cases hj : j < M
        · simp only [hj, ↓reduceIte]
          have hd : ContDiff ℝ ∞ (fderiv ℝ (P j)) :=
            (hP_sm j).fderiv_right (by simp)
          exact evL.contDiff.comp hd
        · simp only [hj, ↓reduceIte]; exact contDiff_const
      have h2 : ContDiff ℝ ∞ (fun y : E8 =>
          if 0 < j ∧ j ≤ M then
            π * I * (((2 : ℝ) * inner ℝ y w : ℝ) : ℂ) * P (j - 1) y
          else 0) := by
        by_cases hj : 0 < j ∧ j ≤ M
        · simp only [hj]
          have hin : ContDiff ℝ ∞ (fun y : E8 => inner ℝ y w) := by
            have : (fun y : E8 => inner ℝ y w) = fun y => innerSL ℝ w y := by
              ext y; exact real_inner_comm w y
            rw [this]; exact (innerSL ℝ w).contDiff
          have hsc : ContDiff ℝ ∞ (fun y : E8 =>
              π * I * (((2 : ℝ) * inner ℝ y w : ℝ) : ℂ)) :=
            contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hin))
          exact hsc.mul (hP_sm (j - 1))
        · simp only [hj, ↓reduceIte]; exact contDiff_const
      exact h1.add h2
    refine ⟨M + 1, P', hP'_sm, fun z x => ?_⟩
    let g : E8 → ℂ := fun y => cexp (π * I * z * ((‖y‖ ^ 2 : ℝ) : ℂ))
    have hg_sm : ContDiff ℝ ∞ g :=
      Complex.contDiff_exp.comp
        (contDiff_const.mul
          (Complex.ofRealCLM.contDiff.comp (Function.hasTemperateGrowth_norm_sq E8).1))
    have hstep1 : iteratedFDeriv ℝ (q + 1) g x v =
        fderiv ℝ (fun y => iteratedFDeriv ℝ q g y (Fin.tail v)) x w := by
      rw [iteratedFDeriv_succ_apply_left]
      have hdq : DifferentiableAt ℝ (iteratedFDeriv ℝ q g) x :=
        (hg_sm.differentiable_iteratedFDeriv (m := q) (by exact_mod_cast ENat.natCast_lt_top q))
          |>.differentiableAt
      have hcomp : HasFDerivAt (fun y => evalMultilinear (Fin.tail v) (iteratedFDeriv ℝ q g y))
          ((evalMultilinear (Fin.tail v)).comp (fderiv ℝ (iteratedFDeriv ℝ q g) x)) x :=
        (evalMultilinear (Fin.tail v)).hasFDerivAt.comp x hdq.hasFDerivAt
      simpa [w, evalMultilinear_apply] using (congrArg (fun L => L w) hcomp.fderiv).symm
    have hfun_eq : (fun y => iteratedFDeriv ℝ q g y (Fin.tail v)) =
        fun y => (∑ j ∈ Finset.range M, z ^ j * P j y) * g y := by
      ext y; exact hP_eq z y
    rw [hstep1, hfun_eq]
    have hsum_fd : HasFDerivAt (fun y => ∑ j ∈ Finset.range M, z ^ j * P j y)
        (∑ j ∈ Finset.range M, z ^ j • fderiv ℝ (P j) x) x := by
      refine HasFDerivAt.fun_sum fun j _ => ?_
      have hdPj : HasFDerivAt (P j) (fderiv ℝ (P j) x) x :=
        ((hP_sm j).differentiable (by simp)).differentiableAt.hasFDerivAt
      exact hdPj.const_mul (z ^ j)
    have hnsq_fd : HasFDerivAt (fun y : E8 => ((‖y‖ ^ 2 : ℝ) : ℂ))
        (Complex.ofRealCLM.comp ((2 : ℕ) • innerSL ℝ x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have hexp_fd : HasFDerivAt g
        ((cexp (π * I * z * ((‖x‖ ^ 2 : ℝ) : ℂ))) •
          ((π * I * z) • (Complex.ofRealCLM.comp ((2 : ℕ) • innerSL ℝ x)))) x :=
      (hnsq_fd.const_mul (π * I * z)).cexp
    have hmul_fd := hsum_fd.mul hexp_fd
    change (fderiv ℝ ((fun y => ∑ j ∈ Finset.range M, z ^ j * P j y) * g) x) w = _
    rw [hmul_fd.fderiv]
    simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    have hsum_split :
        (∑ j ∈ Finset.range (M + 1), z ^ j * P' j x) =
          (∑ j ∈ Finset.range M, z ^ j * fderiv ℝ (P j) x w) +
          (∑ j ∈ Finset.range M,
            z ^ j * P j x * (π * I * z * (((2 : ℝ) * inner ℝ x w : ℝ) : ℂ))) := by
      have hA : ∑ j ∈ Finset.range (M + 1),
          z ^ j * (if j < M then fderiv ℝ (P j) x w else 0) =
          ∑ j ∈ Finset.range M, z ^ j * fderiv ℝ (P j) x w := by
        rw [Finset.sum_range_succ]
        simp only [lt_self_iff_false, ↓reduceIte, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj; simp [hj]
      have hB : ∑ j ∈ Finset.range (M + 1),
          z ^ j * (if 0 < j ∧ j ≤ M then
            π * I * (((2 : ℝ) * inner ℝ x w : ℝ) : ℂ) * P (j - 1) x else 0) =
          ∑ j ∈ Finset.range M,
            z ^ j * P j x * (π * I * z * (((2 : ℝ) * inner ℝ x w : ℝ) : ℂ)) := by
        rw [Finset.sum_range_succ']
        simp only [lt_self_iff_false, false_and, ↓reduceIte, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        have hcond : 0 < j + 1 ∧ j + 1 ≤ M := ⟨Nat.succ_pos j, hj⟩
        simp only [hcond, and_self, ↓reduceIte, Nat.add_sub_cancel, pow_succ]
        ring
      have hsum_add : (∑ j ∈ Finset.range (M + 1), z ^ j * P' j x) =
          (∑ j ∈ Finset.range (M + 1), z ^ j * (if j < M then fderiv ℝ (P j) x w else 0)) +
          (∑ j ∈ Finset.range (M + 1), z ^ j * (if 0 < j ∧ j ≤ M then
            π * I * (((2 : ℝ) * inner ℝ x w : ℝ) : ℂ) * P (j - 1) x else 0)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [P', mul_add]
      rw [hsum_add, hA, hB]
    rw [hsum_split, add_mul, Finset.sum_mul, Finset.sum_mul, add_comm]
    dsimp only [g]
    rw [Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring

/-- The `q`-th Fréchet derivative of `y ↦ cexp (π i z ‖y‖^2)` is entire in `z : ℂ`. -/
private lemma differentiable_iteratedFDeriv_gaussian (q : ℕ) (x : E8) (v : Fin q → E8) :
    Differentiable ℂ (fun z : ℂ =>
      iteratedFDeriv ℝ q (fun y : E8 => cexp (π * I * z * ((‖y‖ ^ 2 : ℝ) : ℂ))) x v) := by
  obtain ⟨M, P, _, hP⟩ := exists_poly_rep_iteratedFDeriv_gaussian q v
  have heq : (fun z : ℂ =>
      iteratedFDeriv ℝ q (fun y : E8 => cexp (π * I * z * ((‖y‖ ^ 2 : ℝ) : ℂ))) x v) =
      fun z => (∑ j ∈ Finset.range M, z ^ j * P j x) *
        cexp (π * I * z * ((‖x‖ ^ 2 : ℝ) : ℂ)) := by
    ext z; exact hP z x
  rw [heq]
  refine Differentiable.mul ?_ ?_
  · exact Differentiable.fun_sum fun j _ => (differentiable_id.pow j).mul (differentiable_const _)
  · exact ((differentiable_const _).mul differentiable_id |>.mul (differentiable_const _)).cexp

/-- Complex differentiability in `τ : ℍ` of `iteratedFDeriv ℝ q (gaussianComplexSchwartz τ) x v`. -/
private lemma differentiableAt_iteratedFDeriv_gaussianComplex (q : ℕ) (x : E8) (v : Fin q → E8)
    (τ : ℍ) :
    DifferentiableAt ℂ (fun w : ℂ =>
      iteratedFDeriv ℝ q (gaussianComplexSchwartz (ofComplex w)) x v) (τ : ℂ) := by
  have hd := (differentiable_iteratedFDeriv_gaussian q x v) (τ : ℂ)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
  have hof : ((ofComplex w : ℍ) : ℂ) = w := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  have hfun : (gaussianComplexSchwartz (ofComplex w) : E8 → ℂ) =
      fun y : E8 => cexp (π * I * w * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
    ext y; simp [gaussianComplexSchwartz_apply, hof]
  rw [hfun]

private lemma seminorm_smul_complex (p q : ℕ) (c : ℂ) (g : 𝓢(E8, ℂ)) :
    SchwartzMap.seminorm ℝ p q (c • g) = ‖c‖ * SchwartzMap.seminorm ℝ p q g := by
  rw [seminorm_real_eq_complex, seminorm_real_eq_complex, map_smul_eq_mul]

private lemma iteratedFDeriv_schwartz_add (q : ℕ) (f₁ f₂ : 𝓢(E8, ℂ)) (x : E8) (v : Fin q → E8) :
    iteratedFDeriv ℝ q (f₁ + f₂ : 𝓢(E8, ℂ)) x v =
      iteratedFDeriv ℝ q f₁ x v + iteratedFDeriv ℝ q f₂ x v := by
  change iteratedFDeriv ℝ q ((f₁ : E8 → ℂ) + (f₂ : E8 → ℂ)) x v = _
  rw [iteratedFDeriv_add (f₁.smooth q) (f₂.smooth q)]; rfl

private lemma iteratedFDeriv_schwartz_sub (q : ℕ) (f₁ f₂ : 𝓢(E8, ℂ)) (x : E8) (v : Fin q → E8) :
    iteratedFDeriv ℝ q (f₁ - f₂ : 𝓢(E8, ℂ)) x v =
      iteratedFDeriv ℝ q f₁ x v - iteratedFDeriv ℝ q f₂ x v := by
  change iteratedFDeriv ℝ q ((f₁ : E8 → ℂ) - (f₂ : E8 → ℂ)) x v = _
  rw [iteratedFDeriv_sub (f₁.smooth q) (f₂.smooth q)]; rfl

private lemma iteratedFDeriv_schwartz_neg (q : ℕ) (f₁ : 𝓢(E8, ℂ)) (x : E8) (v : Fin q → E8) :
    iteratedFDeriv ℝ q (-f₁ : 𝓢(E8, ℂ)) x v = -iteratedFDeriv ℝ q f₁ x v := by
  change iteratedFDeriv ℝ q (-(f₁ : E8 → ℂ)) x v = _
  rw [iteratedFDeriv_neg]; rfl

private lemma iteratedFDeriv_schwartz_smul (q : ℕ) (a : ℂ) (f₁ : 𝓢(E8, ℂ)) (x : E8)
    (v : Fin q → E8) :
    iteratedFDeriv ℝ q (a • f₁ : 𝓢(E8, ℂ)) x v = a * iteratedFDeriv ℝ q f₁ x v := by
  change iteratedFDeriv ℝ q (a • (f₁ : E8 → ℂ)) x v = _
  rw [iteratedFDeriv_const_smul_apply (f₁.smooth q).contDiffAt]; rfl

private lemma qmp_add_one_Ioc_Icc :
    MeasureTheory.QuasiMeasurePreserving (fun x : ℝ => x + 1)
      (volume.restrict (Set.Ioc (-1) 0)) (volume.restrict (Set.Icc (-1) 1)) := by
  have hm : Measurable (fun x : ℝ => x + 1) := measurable_id.add_const 1
  refine ⟨hm.aemeasurable, ?_⟩
  have hmap : Measure.map (fun x : ℝ => x + 1) volume = volume :=
    MeasureTheory.map_add_right_eq_self volume 1
  refine Measure.AbsolutelyContinuous.mk fun E hE hE0 => ?_
  rw [Measure.map_apply hm hE, Measure.restrict_apply (hm hE)]
  rw [Measure.restrict_apply hE] at hE0
  have hsub : (fun x : ℝ => x + 1) ⁻¹' E ∩ Set.Ioc (-1 : ℝ) 0 ⊆
      (fun x : ℝ => x + 1) ⁻¹' (E ∩ Set.Icc (-1 : ℝ) 1) := fun x ⟨hxE, hx⟩ =>
    ⟨hxE, by linarith [hx.1], by linarith [hx.2]⟩
  refine le_antisymm ?_ bot_le
  calc volume ((fun x : ℝ => x + 1) ⁻¹' E ∩ Set.Ioc (-1 : ℝ) 0)
      ≤ volume ((fun x : ℝ => x + 1) ⁻¹' (E ∩ Set.Icc (-1 : ℝ) 1)) := measure_mono hsub
    _ = Measure.map (fun x : ℝ => x + 1) volume (E ∩ Set.Icc (-1 : ℝ) 1) :=
        (Measure.map_apply hm (hE.inter measurableSet_Icc)).symm
    _ = 0 := by rw [hmap, hE0]

private lemma qmp_sub_one_Ioc_Icc :
    MeasureTheory.QuasiMeasurePreserving (fun x : ℝ => x - 1)
      (volume.restrict (Set.Ioc 0 1)) (volume.restrict (Set.Icc (-1) 1)) := by
  have hm : Measurable (fun x : ℝ => x - 1) := measurable_id.sub_const 1
  refine ⟨hm.aemeasurable, ?_⟩
  have hmap : Measure.map (fun x : ℝ => x - 1) volume = volume := by
    simpa [sub_eq_add_neg] using MeasureTheory.map_add_right_eq_self volume (-1 : ℝ)
  refine Measure.AbsolutelyContinuous.mk fun E hE hE0 => ?_
  rw [Measure.map_apply hm hE, Measure.restrict_apply (hm hE)]
  rw [Measure.restrict_apply hE] at hE0
  have hsub : (fun x : ℝ => x - 1) ⁻¹' E ∩ Set.Ioc (0 : ℝ) 1 ⊆
      (fun x : ℝ => x - 1) ⁻¹' (E ∩ Set.Icc (-1 : ℝ) 1) := fun x ⟨hxE, hx⟩ =>
    ⟨hxE, by linarith [hx.1], by linarith [hx.2]⟩
  refine le_antisymm ?_ bot_le
  calc volume ((fun x : ℝ => x - 1) ⁻¹' E ∩ Set.Ioc (0 : ℝ) 1)
      ≤ volume ((fun x : ℝ => x - 1) ⁻¹' (E ∩ Set.Icc (-1 : ℝ) 1)) := measure_mono hsub
    _ = Measure.map (fun x : ℝ => x - 1) volume (E ∩ Set.Icc (-1 : ℝ) 1) :=
        (Measure.map_apply hm (hE.inter measurableSet_Icc)).symm
    _ = 0 := by rw [hmap, hE0]

private lemma inv_detour_props {Y : ℝ} (hY : 0 < Y) (Ytop c : ℝ) (z : ℂ)
    (hre : |z.re| ≤ 1 / 3) (hz1 : Y⁻¹ ≤ z.im) (hz2 : z.im ≤ Ytop) :
    Y⁻¹ / ((1 / 3 : ℝ) ^ 2 + Ytop ^ 2) ≤ ((c : ℂ) - z⁻¹).im ∧
      ‖(c : ℂ) - z⁻¹‖ ≤ |c| + Y ∧ ‖(z ^ 4)⁻¹‖ ≤ Y ^ 4 := by
  have hYinv : 0 < Y⁻¹ := inv_pos.mpr hY
  have hz_im : 0 < z.im := hYinv.trans_le hz1
  have hz_norm_ge : Y⁻¹ ≤ ‖z‖ :=
    hz1.trans ((abs_of_pos hz_im).symm.trans_le (Complex.abs_im_le_norm z))
  have hz_nsq_le : Complex.normSq z ≤ (1 / 3 : ℝ) ^ 2 + Ytop ^ 2 := by
    rw [Complex.normSq_apply]
    have hre2 : z.re * z.re ≤ (1 / 3 : ℝ) ^ 2 := by nlinarith [sq_abs z.re, abs_nonneg z.re]
    nlinarith
  have hz_nsq_pos : 0 < Complex.normSq z := Complex.normSq_pos.mpr fun h => by
    rw [h, Complex.zero_im] at hz_im; exact lt_irrefl 0 hz_im
  refine ⟨?_, ?_, ?_⟩
  · have him : ((c : ℂ) - z⁻¹).im = z.im / Complex.normSq z := by simp [Complex.inv_im]; ring
    rw [him]
    exact (div_le_div_iff₀ (by positivity) hz_nsq_pos).mpr (by nlinarith)
  · calc ‖(c : ℂ) - z⁻¹‖ ≤ ‖(c : ℂ)‖ + ‖z⁻¹‖ := norm_sub_le _ _
      _ = |c| + ‖z‖⁻¹ := by simp [Complex.norm_real]
      _ ≤ |c| + (Y⁻¹)⁻¹ := by gcongr
      _ = |c| + Y := by simp
  · rw [norm_inv, norm_pow, inv_le_iff_one_le_mul₀ (pow_pos (hYinv.trans_le hz_norm_ge) 4)]
    have h1 : 1 = (Y * Y⁻¹) ^ 4 := by rw [mul_inv_cancel₀ hY.ne', one_pow]
    rw [h1, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hYinv.le hz_norm_ge 4) (by positivity)

/-- Quantitative Schwartz-space constructor for a compact-interval Gaussian integral
`x ↦ ∫ t in a..b, w t * cexp (π i (γ t) ‖x‖^2)`. -/
private lemma exists_schwartzMap_seg {a b lam Mγ C : ℝ} (hab : a ≤ b) (hlam : 0 < lam)
    (hC : 0 ≤ C) {w γ : ℝ → ℂ}
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Set.Ioc a b)))
    (hw_bd : ∀ t ∈ Set.Ioc a b, ‖w t‖ ≤ C)
    (hγ_meas : AEStronglyMeasurable γ (volume.restrict (Set.Ioc a b)))
    (hγ_im : ∀ t ∈ Set.Ioc a b, lam ≤ (γ t).im)
    (hγ_norm : ∀ t ∈ Set.Ioc a b, ‖γ t‖ ≤ Mγ) :
    ∃ f : 𝓢(E8, ℂ),
      (∀ x, f x = ∫ t in a..b, w t * cexp (π * I * γ t * ((‖x‖ ^ 2 : ℝ) : ℂ))) ∧
      Radial f ∧
      (∀ q x, iteratedFDeriv ℝ q f x = ∫ t in Set.Ioc a b,
        w t • iteratedFDeriv ℝ q
          (fun y : E8 => cexp (π * I * γ t * ((‖y‖ ^ 2 : ℝ) : ℂ))) x) ∧
      (∀ p q, SchwartzMap.seminorm ℝ p q f ≤
        schwartzGaussianConst 8 p q (π * lam) * (b - a) * C * Real.exp (π * lam) *
          (1 + π * Mγ) ^ q) := by
  by_cases hlt : a < b
  swap
  · have hba : b = a := le_antisymm (not_lt.mp hlt) hab
    subst hba
    refine ⟨0, fun x => by simp, fun _ _ _ => rfl, fun q x => by
      simp only [Set.Ioc_self, Measure.restrict_empty, integral_zero_measure]; ext v; simp,
      fun p q => by simp⟩
  have hMγ0 : 0 ≤ Mγ := (norm_nonneg (γ b)).trans (hγ_norm b ⟨hlt, le_rfl⟩)
  have hlam_pos : 0 < π * lam := mul_pos Real.pi_pos hlam
  let wt : ℝ → ℝ := fun _ => C * Real.exp (π * lam)
  obtain ⟨f, hfx, hfrad, hfd, hfsem⟩ :=
    exists_schwartzMap_gaussianIntegral_quant 8 (w := wt) measurableSet_Ioc hw_meas hγ_meas
      (fun t ht => lt_of_lt_of_le hlam (hγ_im t ht))
      (fun p q => by
        refine (integrableOn_const (hs := measure_Ioc_lt_top.ne)
          (C := C * (1 + π * Mγ) ^ p * (1 + lam⁻¹ ^ q))).mono' ?_ ?_
        · exact ((hw_meas.norm.mul
            ((aestronglyMeasurable_const.add
              (aestronglyMeasurable_const.mul hγ_meas.norm)).pow p)).mul
            (aestronglyMeasurable_const.add
              (((Complex.continuous_im.comp_aestronglyMeasurable
                hγ_meas).aemeasurable.inv.pow_const q).aestronglyMeasurable)))
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          have him : 0 < (γ t).im := lt_of_lt_of_le hlam (hγ_im t ht)
          rw [Real.norm_of_nonneg (by positivity)]
          have h1 := hw_bd t ht
          have h2 : (1 + π * ‖γ t‖) ^ p ≤ (1 + π * Mγ) ^ p :=
            pow_le_pow_left₀ (by positivity) (by gcongr; exact hγ_norm t ht) p
          have h3 : (γ t).im⁻¹ ^ q ≤ lam⁻¹ ^ q :=
            pow_le_pow_left₀ (inv_nonneg.mpr him.le) (inv_anti₀ hlam (hγ_im t ht)) q
          gcongr)
      hlam_pos
      (fun q => by
        refine (integrableOn_const (hs := measure_Ioc_lt_top.ne)
          (C := C * Real.exp (π * lam) * (1 + π * Mγ) ^ q)).mono' ?_ ?_
        · exact aestronglyMeasurable_const.mul
            ((aestronglyMeasurable_const.add
              (aestronglyMeasurable_const.mul hγ_meas.norm)).pow q)
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          have hwt0 : 0 ≤ wt t := by simp only [wt]; positivity
          rw [Real.norm_of_nonneg (by positivity)]
          have h2 : (1 + π * ‖γ t‖) ^ q ≤ (1 + π * Mγ) ^ q :=
            pow_le_pow_left₀ (by positivity) (by gcongr; exact hγ_norm t ht) q
          simp only [wt]; gcongr)
      (fun t ht r _ => by
        have hsq : r ≤ 1 + r ^ 2 := by nlinarith [sq_nonneg (r - 1 / 2)]
        have h1 : -π * (γ t).im * r ^ 2 ≤ -π * lam * r ^ 2 := by
          have : π * lam * r ^ 2 ≤ π * (γ t).im * r ^ 2 := by
            have := mul_le_mul_of_nonneg_left (hγ_im t ht) Real.pi_pos.le
            exact mul_le_mul_of_nonneg_right this (sq_nonneg r)
          linarith
        have hexp : Real.exp (-π * (γ t).im * r ^ 2) ≤
            Real.exp (π * lam) * Real.exp (-(π * lam) * r) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith [hlam_pos, hsq, h1])
        calc ‖w t‖ * Real.exp (-π * (γ t).im * r ^ 2)
            ≤ C * (Real.exp (π * lam) * Real.exp (-(π * lam) * r)) :=
              mul_le_mul (hw_bd t ht) hexp (Real.exp_pos _).le hC
          _ = wt t * Real.exp (-(π * lam) * r) := by simp only [wt]; ring)
  refine ⟨f, fun x => by rw [intervalIntegral.integral_of_le hab, hfx x], hfrad, hfd, fun p q => ?_⟩
  have hle_int : (∫ t in Set.Ioc a b, wt t * (1 + π * ‖γ t‖) ^ q) ≤
      (b - a) * (C * Real.exp (π * lam) * (1 + π * Mγ) ^ q) := by
    have hint1 : IntegrableOn (fun t => wt t * (1 + π * ‖γ t‖) ^ q) (Set.Ioc a b) volume := by
      refine (integrableOn_const (hs := measure_Ioc_lt_top.ne)
        (C := C * Real.exp (π * lam) * (1 + π * Mγ) ^ q)).mono' ?_ ?_
      · exact aestronglyMeasurable_const.mul
          ((aestronglyMeasurable_const.add
            (aestronglyMeasurable_const.mul hγ_meas.norm)).pow q)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have hwt0 : 0 ≤ wt t := by simp only [wt]; positivity
        rw [Real.norm_of_nonneg (by positivity)]
        have h1 : (1 + π * ‖γ t‖) ^ q ≤ (1 + π * Mγ) ^ q :=
          pow_le_pow_left₀ (by positivity) (by gcongr; exact hγ_norm t ht) q
        simp only [wt]; gcongr
    calc ∫ t in Set.Ioc a b, wt t * (1 + π * ‖γ t‖) ^ q
        ≤ ∫ _ in Set.Ioc a b, C * Real.exp (π * lam) * (1 + π * Mγ) ^ q := by
          refine setIntegral_mono_on hint1 (integrableOn_const (hs := measure_Ioc_lt_top.ne))
            measurableSet_Ioc fun t ht => ?_
          have h1 : (1 + π * ‖γ t‖) ^ q ≤ (1 + π * Mγ) ^ q :=
            pow_le_pow_left₀ (by positivity) (by gcongr; exact hγ_norm t ht) q
          simp only [wt]; gcongr
      _ = (b - a) * (C * Real.exp (π * lam) * (1 + π * Mγ) ^ q) := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]
  have hconst := schwartzGaussianConst_pos 8 p q hlam_pos
  calc SchwartzMap.seminorm ℝ p q f
      ≤ schwartzGaussianConst 8 p q (π * lam) *
          ∫ t in Set.Ioc a b, wt t * (1 + π * ‖γ t‖) ^ q := hfsem p q
    _ ≤ schwartzGaussianConst 8 p q (π * lam) *
          ((b - a) * (C * Real.exp (π * lam) * (1 + π * Mγ) ^ q)) := by gcongr
    _ = schwartzGaussianConst 8 p q (π * lam) * (b - a) * C * Real.exp (π * lam) *
          (1 + π * Mγ) ^ q := by ring

/-- Pointwise rectangular contour operator with left-detoured vertical ray `TvertDetourVal`. -/
private def TrectDetourVertVal (s : Sector) (Y Ytop : ℝ) (φ g3 : ℍ → ℂ) (r2 : ℝ) : ℂ :=
  (1 / 2 : ℂ) *
    ((cexp (-π * I * (r2 : ℂ)) + cexp (π * I * (r2 : ℂ)) - 2) * TvertDetourVal s Y Ytop φ r2 +
      ThorLVal Y g3 r2 + ThorRVal Y g3 r2 + TupVal Y φ r2)

/-- Pointwise rectangular contour operator with both `Tvert` and `Tup` left-detoured. -/
private def TrectDetourBothVal (s : Sector) (Y Ytop : ℝ) (φ g3 : ℍ → ℂ) (r2 : ℝ) : ℂ :=
  (1 / 2 : ℂ) *
    ((cexp (-π * I * (r2 : ℂ)) + cexp (π * I * (r2 : ℂ)) - 2) * TvertDetourVal s Y Ytop φ r2 +
      ThorLVal Y g3 r2 + ThorRVal Y g3 r2 + TupDetourVal Y Ytop φ r2)

/-- Quantitative Schwartz-space constructor for the detoured vertical piece `TvertDetourVal`
shifted by real `c` (i.e. multiplying by `cexp (π i c ‖x‖^2)`). -/
private lemma exists_schwartzMap_vertDetourPiece (s : Sector) {Y Ytop C : ℝ}
    (hY : 0 < Y) (hYtop : Y⁻¹ < Ytop) (hC : 0 ≤ C) (c : ℝ) {φ : ℍ → ℂ}
    (hbot_meas : AEStronglyMeasurable (fun x : ℝ => φ (ofComplex ((x : ℂ) + (Y⁻¹ : ℂ) * I)))
      (volume.restrict (Set.Ioc (-1 / 3 : ℝ) 0)))
    (hbot_bd : ∀ x ∈ Set.Ioc (-1 / 3 : ℝ) 0,
      ‖φ (ofComplex ((x : ℂ) + (Y⁻¹ : ℂ) * I))‖ ≤ C)
    (hleft_meas : AEStronglyMeasurable (fun y : ℝ => φ (ofComplex ((-1 / 3 : ℂ) + (y : ℂ) * I)))
      (volume.restrict (Set.Ioc Y⁻¹ Ytop)))
    (hleft_bd : ∀ y ∈ Set.Ioc Y⁻¹ Ytop,
      ‖φ (ofComplex ((-1 / 3 : ℂ) + (y : ℂ) * I))‖ ≤ C)
    (htop_meas : AEStronglyMeasurable (fun x : ℝ => φ (ofComplex ((x : ℂ) + (Ytop : ℂ) * I)))
      (volume.restrict (Set.Ioc (-1 / 3 : ℝ) 0)))
    (htop_bd : ∀ x ∈ Set.Ioc (-1 / 3 : ℝ) 0,
      ‖φ (ofComplex ((x : ℂ) + (Ytop : ℂ) * I))‖ ≤ C)
    (hray_meas : AEStronglyMeasurable (fun u : ℝ => φ (ofComplex (I * (u : ℂ))))
      (volume.restrict (Set.Ioi Ytop)))
    (hray_bd : ∀ᵐ (u : ℝ) ∂(volume.restrict (Set.Ioi Ytop)),
      ‖φ (ofComplex (I * (u : ℂ)))‖ ≤ C * Real.exp (-π * u)) :
    ∃ K : ℕ → ℕ → ℝ, (∀ p q, 0 ≤ K p q) ∧
      ∃ f : 𝓢(E8, ℂ),
        (∀ x, f x = cexp (π * I * (c : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)) *
          TvertDetourVal s Y Ytop φ (‖x‖ ^ 2)) ∧
        Radial f ∧
        (∀ p q, SchwartzMap.seminorm ℝ p q f ≤ K p q * C) := by
  have hYinv : 0 < Y⁻¹ := inv_pos.mpr hY
  have hYtop0 : 0 < Ytop := hYinv.trans hYtop
  have hsign1 : ‖s.sign‖ = 1 := by cases s <;> simp [Sector.sign]
  let lam_v : ℝ := Y⁻¹ / ((1 / 3 : ℝ) ^ 2 + Ytop ^ 2)
  have hlam_v : 0 < lam_v := by positivity
  let M_v : ℝ := |c| + Y
  have hM_v : 0 ≤ M_v := by positivity
  -- Bottom segment `x ∈ [-1/3, 0]`, `w = x + Y⁻¹ * I`
  obtain ⟨f_bot, hbot_eq, hbot_rad, _, hbot_sem⟩ := exists_schwartzMap_seg
    (a := -1 / 3) (b := 0) (lam := lam_v) (Mγ := M_v) (C := Y ^ 4 * C)
    (by norm_num) hlam_v (by positivity)
    (w := fun x : ℝ =>
      -s.sign * (((x : ℂ) + (Y⁻¹ : ℂ) * I) ^ 4)⁻¹ * φ (ofComplex ((x : ℂ) + (Y⁻¹ : ℂ) * I)))
    (γ := fun x : ℝ => (c : ℂ) - ((x : ℂ) + (Y⁻¹ : ℂ) * I)⁻¹)
    (by
      have hcont : Continuous (fun x : ℝ => -s.sign * (((x : ℂ) + (Y⁻¹ : ℂ) * I) ^ 4)⁻¹) := by
        refine continuous_const.mul (Continuous.inv₀
          ((Complex.continuous_ofReal.add continuous_const).pow 4) fun x => pow_ne_zero 4 ?_)
        intro h; have := congrArg Complex.im h; simp at this; linarith
      exact hcont.aestronglyMeasurable.mul hbot_meas)
    (fun x hx => by
      have hp := inv_detour_props hY Ytop c ((x : ℂ) + (Y⁻¹ : ℂ) * I)
        (by simp [abs_le]; constructor <;> linarith [hx.1, hx.2]) (by simp)
        (by simp; exact hYtop.le)
      rw [norm_mul, norm_mul, norm_neg, hsign1, one_mul]
      exact mul_le_mul hp.2.2 (hbot_bd x hx) (norm_nonneg _) (by positivity))
    (by
      refine (continuous_const.sub (Continuous.inv₀
        (Complex.continuous_ofReal.add continuous_const) fun x => ?_)).aestronglyMeasurable
      intro h; have := congrArg Complex.im h; simp at this; linarith)
    (fun x hx => (inv_detour_props hY Ytop c ((x : ℂ) + (Y⁻¹ : ℂ) * I)
      (by simp [abs_le]; constructor <;> linarith [hx.1, hx.2])
      (by simp) (by simp; exact hYtop.le)).1)
    (fun x hx => (inv_detour_props hY Ytop c ((x : ℂ) + (Y⁻¹ : ℂ) * I)
      (by simp [abs_le]; constructor <;> linarith [hx.1, hx.2])
      (by simp) (by simp; exact hYtop.le)).2.1)
  -- Left vertical segment `y ∈ [Y⁻¹, Ytop]`, `w = -1/3 + y * I`
  obtain ⟨f_left, hleft_eq, hleft_rad, _, hleft_sem⟩ := exists_schwartzMap_seg
    (a := Y⁻¹) (b := Ytop) (lam := lam_v) (Mγ := M_v) (C := Y ^ 4 * C)
    hYtop.le hlam_v (by positivity)
    (w := fun y : ℝ =>
      -s.sign * (((-1 / 3 : ℂ) + (y : ℂ) * I) ^ 4)⁻¹ * φ (ofComplex ((-1 / 3 : ℂ) + (y : ℂ) * I)))
    (γ := fun y : ℝ => (c : ℂ) - ((-1 / 3 : ℂ) + (y : ℂ) * I)⁻¹)
    (by
      have hcont : Continuous (fun y : ℝ => -s.sign * (((-1 / 3 : ℂ) + (y : ℂ) * I) ^ 4)⁻¹) := by
        refine continuous_const.mul (Continuous.inv₀
          ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).pow 4)
          fun y => pow_ne_zero 4 ?_)
        intro h; have := congrArg Complex.re h; norm_num at this
      exact hcont.aestronglyMeasurable.mul hleft_meas)
    (fun y hy => by
      have hp := inv_detour_props hY Ytop c ((-1 / 3 : ℂ) + (y : ℂ) * I)
        (by simp; norm_num) (by simp; exact hy.1.le) (by simp; exact hy.2)
      rw [norm_mul, norm_mul, norm_neg, hsign1, one_mul]
      exact mul_le_mul hp.2.2 (hleft_bd y hy) (norm_nonneg _) (by positivity))
    (by
      refine (continuous_const.sub (Continuous.inv₀
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun y => ?_))
        |>.aestronglyMeasurable
      intro h; have := congrArg Complex.re h; norm_num at this)
    (fun y hy => (inv_detour_props hY Ytop c ((-1 / 3 : ℂ) + (y : ℂ) * I)
      (by simp; norm_num) (by simp; exact hy.1.le) (by simp; exact hy.2)).1)
    (fun y hy => (inv_detour_props hY Ytop c ((-1 / 3 : ℂ) + (y : ℂ) * I)
      (by simp; norm_num) (by simp; exact hy.1.le) (by simp; exact hy.2)).2.1)
  -- Top segment `x ∈ [-1/3, 0]`, `w = x + Ytop * I`
  obtain ⟨f_top, htop_eq, htop_rad, _, htop_sem⟩ := exists_schwartzMap_seg
    (a := -1 / 3) (b := 0) (lam := lam_v) (Mγ := M_v) (C := Y ^ 4 * C)
    (by norm_num) hlam_v (by positivity)
    (w := fun x : ℝ =>
      -s.sign * (((x : ℂ) + (Ytop : ℂ) * I) ^ 4)⁻¹ * φ (ofComplex ((x : ℂ) + (Ytop : ℂ) * I)))
    (γ := fun x : ℝ => (c : ℂ) - ((x : ℂ) + (Ytop : ℂ) * I)⁻¹)
    (by
      have hcont : Continuous (fun x : ℝ => -s.sign * (((x : ℂ) + (Ytop : ℂ) * I) ^ 4)⁻¹) := by
        refine continuous_const.mul (Continuous.inv₀
          ((Complex.continuous_ofReal.add continuous_const).pow 4) fun x => pow_ne_zero 4 ?_)
        intro h; have := congrArg Complex.im h; simp at this; linarith
      exact hcont.aestronglyMeasurable.mul htop_meas)
    (fun x hx => by
      have hp := inv_detour_props hY Ytop c ((x : ℂ) + (Ytop : ℂ) * I)
        (by simp [abs_le]; constructor <;> linarith [hx.1, hx.2]) (by simp; exact hYtop.le)
        (by simp)
      rw [norm_mul, norm_mul, norm_neg, hsign1, one_mul]
      exact mul_le_mul hp.2.2 (htop_bd x hx) (norm_nonneg _) (by positivity))
    (by
      refine (continuous_const.sub (Continuous.inv₀
        (Complex.continuous_ofReal.add continuous_const) fun x => ?_)).aestronglyMeasurable
      intro h; have := congrArg Complex.im h; simp at this; linarith)
    (fun x hx => (inv_detour_props hY Ytop c ((x : ℂ) + (Ytop : ℂ) * I)
      (by simp [abs_le]; constructor <;> linarith [hx.1, hx.2])
      (by simp; exact hYtop.le) (by simp)).1)
    (fun x hx => (inv_detour_props hY Ytop c ((x : ℂ) + (Ytop : ℂ) * I)
      (by simp [abs_le]; constructor <;> linarith [hx.1, hx.2])
      (by simp; exact hYtop.le) (by simp)).2.1)
  -- Upper vertical ray `u ∈ (Ytop, ∞)`
  obtain ⟨f_ray, hray_eq, hray_rad, _, hray_sem⟩ :=
    exists_schwartzMap_vertPiece hYtop0 hC c hray_meas hray_bd
  let f : 𝓢(E8, ℂ) := -f_bot + (I : ℂ) • f_left + f_top + (-s.sign * I) • f_ray
  let K : ℕ → ℕ → ℝ := fun p q =>
    schwartzGaussianConst 8 p q (π * lam_v) * (2 / 3 + (Ytop - Y⁻¹)) * Y ^ 4 *
      Real.exp (π * lam_v) * (1 + π * M_v) ^ q +
    schwartzGaussianConst 8 p q π *
      (∫ u in Set.Ioi Ytop, Ytop⁻¹ ^ 4 * Real.exp (-(π / 2) * u) * (1 + π * (|c| + Ytop⁻¹)) ^ q)
  refine ⟨K, fun p q => ?_, f, fun x => ?_, ?_, fun p q => ?_⟩
  · have hpos1 := schwartzGaussianConst_pos 8 p q (mul_pos Real.pi_pos hlam_v)
    have hpos2 := schwartzGaussianConst_pos 8 p q Real.pi_pos
    have hint_nn : 0 ≤ ∫ u in Set.Ioi Ytop,
        Ytop⁻¹ ^ 4 * Real.exp (-(π / 2) * u) * (1 + π * (|c| + Ytop⁻¹)) ^ q :=
      setIntegral_nonneg measurableSet_Ioi fun u _ => by positivity
    have h1 : 0 ≤ 2 / 3 + (Ytop - Y⁻¹) := by linarith
    positivity
  · simp only [f, add_apply, neg_apply, smul_apply, smul_eq_mul, hbot_eq, hleft_eq, htop_eq,
      hray_eq, TvertDetourVal]
    have hpull_seg : ∀ (a b : ℝ) (g : ℝ → ℂ) (γ : ℝ → ℂ),
        cexp (π * I * (c : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)) *
          (∫ t in a..b, g t * cexp (π * I * γ t * ((‖x‖ ^ 2 : ℝ) : ℂ))) =
          ∫ t in a..b, g t * cexp (π * I * ((c : ℂ) + γ t) * ((‖x‖ ^ 2 : ℝ) : ℂ)) := by
      intro a b g γ
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      have he : cexp (π * I * (c : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)) *
          cexp (π * I * γ t * ((‖x‖ ^ 2 : ℝ) : ℂ)) =
          cexp (π * I * ((c : ℂ) + γ t) * ((‖x‖ ^ 2 : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [← he]; ring
    have hpull_ray : cexp (π * I * (c : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)) *
        (∫ u in Set.Ioi Ytop, ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) *
          cexp (-π * ((‖x‖ ^ 2 : ℝ) : ℂ) / (u : ℂ))) =
        ∫ u in Set.Ioi Ytop, ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) *
          cexp (π * I * ((c : ℂ) + I / (u : ℂ)) * ((‖x‖ ^ 2 : ℝ) : ℂ)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hYtop0.trans hu).ne'
      have he : cexp (π * I * (c : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)) *
          cexp (-π * ((‖x‖ ^ 2 : ℝ) : ℂ) / (u : ℂ)) =
          cexp (π * I * ((c : ℂ) + I / (u : ℂ)) * ((‖x‖ ^ 2 : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1
        field_simp [huC]; ring_nf; rw [Complex.I_sq]; ring
      rw [← he]; ring
    have hb := hpull_seg (-1 / 3) 0
      (fun t => -s.sign * (((t : ℂ) + (Y⁻¹ : ℂ) * I) ^ 4)⁻¹ *
        φ (ofComplex ((t : ℂ) + (Y⁻¹ : ℂ) * I)))
      (fun t => -((t : ℂ) + (Y⁻¹ : ℂ) * I)⁻¹)
    have hl := hpull_seg Y⁻¹ Ytop
      (fun t => -s.sign * (((-1 / 3 : ℂ) + (t : ℂ) * I) ^ 4)⁻¹ *
        φ (ofComplex ((-1 / 3 : ℂ) + (t : ℂ) * I)))
      (fun t => -((-1 / 3 : ℂ) + (t : ℂ) * I)⁻¹)
    have ht := hpull_seg (-1 / 3) 0
      (fun t => -s.sign * (((t : ℂ) + (Ytop : ℂ) * I) ^ 4)⁻¹ *
        φ (ofComplex ((t : ℂ) + (Ytop : ℂ) * I)))
      (fun t => -((t : ℂ) + (Ytop : ℂ) * I)⁻¹)
    simp only [← sub_eq_add_neg] at hb hl ht
    rw [mul_add, mul_add, mul_add, mul_neg, hb, mul_left_comm _ I, hl, ht,
      mul_left_comm _ (-s.sign * I), hpull_ray]
  · intro x y hxy
    simp only [f, add_apply, neg_apply, smul_apply, hbot_rad x y hxy, hleft_rad x y hxy,
      htop_rad x y hxy, hray_rad x y hxy]
  · have htri : SchwartzMap.seminorm ℝ p q f ≤
        SchwartzMap.seminorm ℝ p q f_bot + SchwartzMap.seminorm ℝ p q f_left +
        SchwartzMap.seminorm ℝ p q f_top + SchwartzMap.seminorm ℝ p q f_ray := by
      have h1 := map_add_le_add (SchwartzMap.seminorm ℝ p q)
        (-f_bot + (I : ℂ) • f_left + f_top) ((-s.sign * I) • f_ray)
      have h2 := map_add_le_add (SchwartzMap.seminorm ℝ p q) (-f_bot + (I : ℂ) • f_left) f_top
      have h3 := map_add_le_add (SchwartzMap.seminorm ℝ p q) (-f_bot) ((I : ℂ) • f_left)
      have hneg : SchwartzMap.seminorm ℝ p q (-f_bot) = SchwartzMap.seminorm ℝ p q f_bot :=
        map_neg_eq_map _ _
      have hI : SchwartzMap.seminorm ℝ p q ((I : ℂ) • f_left) =
          SchwartzMap.seminorm ℝ p q f_left := by
        rw [seminorm_smul_complex, Complex.norm_I, one_mul]
      have hsI : SchwartzMap.seminorm ℝ p q ((-s.sign * I) • f_ray) =
          SchwartzMap.seminorm ℝ p q f_ray := by
        rw [seminorm_smul_complex, norm_mul, norm_neg, hsign1, Complex.norm_I, mul_one, one_mul]
      linarith
    have hbot' := hbot_sem p q
    have hleft' := hleft_sem p q
    have htop' := htop_sem p q
    have hray' := hray_sem p q
    have h0sub : (0 : ℝ) - -1 / 3 = 1 / 3 := by norm_num
    rw [h0sub] at hbot' htop'
    dsimp only [K]
    linarith

/-- Quantitative Schwartz-space constructor for the detoured upper piece `TupDetourVal`. -/
private lemma exists_schwartzMap_upDetourPiece {Y Ytop C : ℝ}
    (hY : 0 < Y) (hYtop : Y < Ytop) (hC : 0 ≤ C) {φ : ℍ → ℂ}
    (hbot_meas : AEStronglyMeasurable (fun x : ℝ => φ (ofComplex ((x : ℂ) + (Y : ℂ) * I)))
      (volume.restrict (Set.Ioc (-1 / 3 : ℝ) 0)))
    (hbot_bd : ∀ x ∈ Set.Ioc (-1 / 3 : ℝ) 0, ‖φ (ofComplex ((x : ℂ) + (Y : ℂ) * I))‖ ≤ C)
    (hleft_meas : AEStronglyMeasurable (fun y : ℝ => φ (ofComplex ((-1 / 3 : ℂ) + (y : ℂ) * I)))
      (volume.restrict (Set.Ioc Y Ytop)))
    (hleft_bd : ∀ y ∈ Set.Ioc Y Ytop, ‖φ (ofComplex ((-1 / 3 : ℂ) + (y : ℂ) * I))‖ ≤ C)
    (htop_meas : AEStronglyMeasurable (fun x : ℝ => φ (ofComplex ((x : ℂ) + (Ytop : ℂ) * I)))
      (volume.restrict (Set.Ioc (-1 / 3 : ℝ) 0)))
    (htop_bd : ∀ x ∈ Set.Ioc (-1 / 3 : ℝ) 0, ‖φ (ofComplex ((x : ℂ) + (Ytop : ℂ) * I))‖ ≤ C)
    (hray_meas : AEStronglyMeasurable (fun t : ℝ => φ (ofComplex (I * (t : ℂ))))
      (volume.restrict (Set.Ioi Ytop)))
    (hray_bd : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi Ytop)),
      ‖φ (ofComplex (I * (t : ℂ)))‖ ≤ C * Real.exp (-π * t)) :
    ∃ K : ℕ → ℕ → ℝ, (∀ p q, 0 ≤ K p q) ∧
      ∃ f : 𝓢(E8, ℂ),
        (∀ x, f x = TupDetourVal Y Ytop φ (‖x‖ ^ 2)) ∧
        Radial f ∧
        (∀ p q, SchwartzMap.seminorm ℝ p q f ≤ K p q * C) := by
  have hYtop0 : 0 < Ytop := hY.trans hYtop
  let M_u : ℝ := 1 / 3 + Ytop
  have hM_u : 0 ≤ M_u := by positivity
  have hnorm_le : ∀ w : ℂ, |w.re| ≤ 1 / 3 → 0 ≤ w.im → w.im ≤ Ytop → ‖w‖ ≤ M_u := by
    intro w hre hw1 hw2
    calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
      _ = |w.re| + w.im := by rw [abs_of_nonneg hw1]
      _ ≤ 1 / 3 + Ytop := by linarith
  obtain ⟨f_bot, hbot_eq, hbot_rad, _, hbot_sem⟩ := exists_schwartzMap_seg
    (a := -1 / 3) (b := 0) (lam := Y) (Mγ := M_u) (C := C) (by norm_num) hY hC
    (w := fun x : ℝ => φ (ofComplex ((x : ℂ) + (Y : ℂ) * I)))
    (γ := fun x : ℝ => (x : ℂ) + (Y : ℂ) * I)
    hbot_meas hbot_bd
    (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
    (fun _ _ => by simp)
    (fun x hx => hnorm_le _ (by simp [abs_le]; constructor <;> linarith [hx.1, hx.2])
      (by simp; exact hY.le) (by simp; exact hYtop.le))
  obtain ⟨f_left, hleft_eq, hleft_rad, _, hleft_sem⟩ := exists_schwartzMap_seg
    (a := Y) (b := Ytop) (lam := Y) (Mγ := M_u) (C := C) hYtop.le hY hC
    (w := fun y : ℝ => φ (ofComplex ((-1 / 3 : ℂ) + (y : ℂ) * I)))
    (γ := fun y : ℝ => (-1 / 3 : ℂ) + (y : ℂ) * I)
    hleft_meas hleft_bd
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).aestronglyMeasurable
    (fun y hy => by simp; exact hy.1.le)
    (fun y hy => hnorm_le _ (by simp; norm_num) (by simp; exact (hY.trans hy.1).le)
      (by simp; exact hy.2))
  obtain ⟨f_top, htop_eq, htop_rad, _, htop_sem⟩ := exists_schwartzMap_seg
    (a := -1 / 3) (b := 0) (lam := Y) (Mγ := M_u) (C := C) (by norm_num) hY hC
    (w := fun x : ℝ => φ (ofComplex ((x : ℂ) + (Ytop : ℂ) * I)))
    (γ := fun x : ℝ => (x : ℂ) + (Ytop : ℂ) * I)
    htop_meas htop_bd
    (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
    (fun _ _ => by simp; exact hYtop.le)
    (fun x hx => hnorm_le _ (by simp [abs_le]; constructor <;> linarith [hx.1, hx.2])
      (by simp; exact hYtop0.le) (by simp))
  obtain ⟨f_ray, hray_eq, hray_rad, _, hray_sem⟩ :=
    exists_schwartzMap_upPiece hYtop0 hC hray_meas hray_bd
  let f : 𝓢(E8, ℂ) := (2 : ℂ) • (-f_bot + (I : ℂ) • f_left + f_top) + (2 * I : ℂ) • f_ray
  let K : ℕ → ℕ → ℝ := fun p q =>
    2 * schwartzGaussianConst 8 p q (π * Y) * (2 / 3 + (Ytop - Y)) * Real.exp (π * Y) *
      (1 + π * M_u) ^ q +
    2 * schwartzGaussianConst 8 p q (π * Ytop) *
      (∫ t in Set.Ioi Ytop, Real.exp (-(π / 2) * t) * (1 + π * t) ^ q)
  refine ⟨K, fun p q => ?_, f, fun x => ?_, ?_, fun p q => ?_⟩
  · have h1 := schwartzGaussianConst_pos 8 p q (mul_pos Real.pi_pos hY)
    have h2 := schwartzGaussianConst_pos 8 p q (mul_pos Real.pi_pos hYtop0)
    have hint_nn : 0 ≤ ∫ t in Set.Ioi Ytop, Real.exp (-(π / 2) * t) * (1 + π * t) ^ q :=
      setIntegral_nonneg measurableSet_Ioi fun t ht => by
        have ht0 : 0 ≤ t := (hYtop0.trans ht).le; positivity
    have h3 : 0 ≤ 2 / 3 + (Ytop - Y) := by linarith
    positivity
  · simp only [f, add_apply, neg_apply, smul_apply, smul_eq_mul, hbot_eq, hleft_eq, htop_eq,
      hray_eq, TupDetourVal]
  · intro x y hxy
    simp only [f, add_apply, neg_apply, smul_apply, hbot_rad x y hxy, hleft_rad x y hxy,
      htop_rad x y hxy, hray_rad x y hxy]
  · have htri : SchwartzMap.seminorm ℝ p q f ≤
        2 * (SchwartzMap.seminorm ℝ p q f_bot + SchwartzMap.seminorm ℝ p q f_left +
          SchwartzMap.seminorm ℝ p q f_top) + 2 * SchwartzMap.seminorm ℝ p q f_ray := by
      have h1 := map_add_le_add (SchwartzMap.seminorm ℝ p q)
        ((2 : ℂ) • (-f_bot + (I : ℂ) • f_left + f_top)) ((2 * I : ℂ) • f_ray)
      have h2 := map_add_le_add (SchwartzMap.seminorm ℝ p q) (-f_bot + (I : ℂ) • f_left) f_top
      have h3 := map_add_le_add (SchwartzMap.seminorm ℝ p q) (-f_bot) ((I : ℂ) • f_left)
      have h2s : SchwartzMap.seminorm ℝ p q ((2 : ℂ) • (-f_bot + (I : ℂ) • f_left + f_top)) =
          2 * SchwartzMap.seminorm ℝ p q (-f_bot + (I : ℂ) • f_left + f_top) := by
        rw [seminorm_smul_complex]; norm_num
      have h2I : SchwartzMap.seminorm ℝ p q ((2 * I : ℂ) • f_ray) =
          2 * SchwartzMap.seminorm ℝ p q f_ray := by
        rw [seminorm_smul_complex, norm_mul, Complex.norm_I, mul_one]; norm_num
      have hneg : SchwartzMap.seminorm ℝ p q (-f_bot) = SchwartzMap.seminorm ℝ p q f_bot :=
        map_neg_eq_map _ _
      have hI : SchwartzMap.seminorm ℝ p q ((I : ℂ) • f_left) =
          SchwartzMap.seminorm ℝ p q f_left := by
        rw [seminorm_smul_complex, Complex.norm_I, one_mul]
      linarith
    have hbot' := hbot_sem p q
    have hleft' := hleft_sem p q
    have htop' := htop_sem p q
    have hray' := hray_sem p q
    have h0sub : (0 : ℝ) - -1 / 3 = 1 / 3 := by norm_num
    rw [h0sub] at hbot' htop'
    dsimp only [K]
    linarith

/-- Quantitative Schwartz-space constructor for `TrectDetourVertVal`. -/
private lemma exists_schwartzMap_TrectDetourVert (s : Sector) {Y Ytop C : ℝ}
    (hY : 0 < Y) (hYtop : Y⁻¹ < Ytop) (hC : 0 ≤ C) {φ g3 : ℍ → ℂ}
    (hbot_meas : AEStronglyMeasurable (fun x : ℝ => φ (ofComplex ((x : ℂ) + (Y⁻¹ : ℂ) * I)))
      (volume.restrict (Set.Ioc (-1 / 3 : ℝ) 0)))
    (hbot_bd : ∀ x ∈ Set.Ioc (-1 / 3 : ℝ) 0,
      ‖φ (ofComplex ((x : ℂ) + (Y⁻¹ : ℂ) * I))‖ ≤ C)
    (hleft_meas : AEStronglyMeasurable (fun y : ℝ => φ (ofComplex ((-1 / 3 : ℂ) + (y : ℂ) * I)))
      (volume.restrict (Set.Ioc Y⁻¹ Ytop)))
    (hleft_bd : ∀ y ∈ Set.Ioc Y⁻¹ Ytop,
      ‖φ (ofComplex ((-1 / 3 : ℂ) + (y : ℂ) * I))‖ ≤ C)
    (htop_meas : AEStronglyMeasurable (fun x : ℝ => φ (ofComplex ((x : ℂ) + (Ytop : ℂ) * I)))
      (volume.restrict (Set.Ioc (-1 / 3 : ℝ) 0)))
    (htop_bd : ∀ x ∈ Set.Ioc (-1 / 3 : ℝ) 0,
      ‖φ (ofComplex ((x : ℂ) + (Ytop : ℂ) * I))‖ ≤ C)
    (hray_meas : AEStronglyMeasurable (fun u : ℝ => φ (ofComplex (I * (u : ℂ))))
      (volume.restrict (Set.Ioi (min Ytop Y))))
    (hray_bd : ∀ᵐ (u : ℝ) ∂(volume.restrict (Set.Ioi (min Ytop Y))),
      ‖φ (ofComplex (I * (u : ℂ)))‖ ≤ C * Real.exp (-π * u))
    (hg3_meas : AEStronglyMeasurable (fun x : ℝ => g3 (ofComplex ((x : ℂ) + (Y : ℂ) * I)))
      (volume.restrict (Set.Icc (-1) 1)))
    (hg3_bd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖g3 (ofComplex ((x : ℂ) + (Y : ℂ) * I))‖ ≤ C) :
    ∃ K : ℕ → ℕ → ℝ, (∀ p q, 0 ≤ K p q) ∧
      ∃ f : 𝓢(E8, ℂ),
        (∀ x, f x = TrectDetourVertVal s Y Ytop φ g3 (‖x‖ ^ 2)) ∧
        Radial f ∧
        (∀ p q, SchwartzMap.seminorm ℝ p q f ≤ K p q * C) := by
  have hsub_top : Set.Ioi Ytop ⊆ Set.Ioi (min Ytop Y) := Set.Ioi_subset_Ioi (min_le_left _ _)
  have hsub_Y : Set.Ioi Y ⊆ Set.Ioi (min Ytop Y) := Set.Ioi_subset_Ioi (min_le_right _ _)
  have hrm_top := hray_meas.mono_set hsub_top
  have hrb_top := ae_restrict_of_ae_restrict_of_subset hsub_top hray_bd
  have hrm_Y := hray_meas.mono_set hsub_Y
  have hrb_Y := ae_restrict_of_ae_restrict_of_subset hsub_Y hray_bd
  obtain ⟨Km, hKm, fvm, hfvm_eq, hfvm_rad, hfvm_sem⟩ :=
    exists_schwartzMap_vertDetourPiece s hY hYtop hC (-1)
      hbot_meas hbot_bd hleft_meas hleft_bd htop_meas htop_bd hrm_top hrb_top
  obtain ⟨Kp, hKp, fvp, hfvp_eq, hfvp_rad, hfvp_sem⟩ :=
    exists_schwartzMap_vertDetourPiece s hY hYtop hC 1
      hbot_meas hbot_bd hleft_meas hleft_bd htop_meas htop_bd hrm_top hrb_top
  obtain ⟨K0, hK0, fv0, hfv0_eq, hfv0_rad, hfv0_sem⟩ :=
    exists_schwartzMap_vertDetourPiece s hY hYtop hC 0
      hbot_meas hbot_bd hleft_meas hleft_bd htop_meas htop_bd hrm_top hrb_top
  have hg3_meas_L : AEStronglyMeasurable
      (fun x : ℝ => g3 (ofComplex (((x + 1 : ℝ) : ℂ) + (Y : ℂ) * I)))
      (volume.restrict (Set.Ioc (-1) 0)) :=
    hg3_meas.comp_quasiMeasurePreserving qmp_add_one_Ioc_Icc
  have hg3_meas_R : AEStronglyMeasurable
      (fun x : ℝ => g3 (ofComplex (((x - 1 : ℝ) : ℂ) + (Y : ℂ) * I)))
      (volume.restrict (Set.Ioc 0 1)) :=
    hg3_meas.comp_quasiMeasurePreserving qmp_sub_one_Ioc_Icc
  obtain ⟨fL, hfL_eq, hfL_rad, _, hfL_sem⟩ := exists_schwartzMap_horPiece
    (a := -1) (b := 0) (by norm_num) hY hC hg3_meas_L
    (fun x hx => hg3_bd (x + 1) ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  obtain ⟨fR, hfR_eq, hfR_rad, _, hfR_sem⟩ := exists_schwartzMap_horPiece
    (a := 0) (b := 1) (by norm_num) hY hC hg3_meas_R
    (fun x hx => hg3_bd (x - 1) ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  obtain ⟨fup, hfup_eq, hfup_rad, _, hfup_sem⟩ := exists_schwartzMap_upPiece hY hC hrm_Y hrb_Y
  let f : 𝓢(E8, ℂ) :=
    (1 / 2 : ℂ) • (fvm + fvp - (2 : ℂ) • fv0 + fL - fR + (2 * I : ℂ) • fup)
  let K : ℕ → ℕ → ℝ := fun p q =>
    (1 / 2 : ℝ) * (Km p q + Kp p q + 2 * K0 p q +
      2 * schwartzGaussianConst 8 p q (π * Y) * Real.exp (π * Y) * (1 + π * (1 + Y)) ^ q +
      2 * schwartzGaussianConst 8 p q (π * Y) *
        (∫ t in Set.Ioi Y, Real.exp (-(π / 2) * t) * (1 + π * t) ^ q))
  refine ⟨K, fun p q => ?_, f, fun x => ?_, ?_, fun p q => ?_⟩
  · have h1 := hKm p q; have h2 := hKp p q; have h3 := hK0 p q
    have h4 := schwartzGaussianConst_pos 8 p q (mul_pos Real.pi_pos hY)
    have h5 : 0 ≤ ∫ t in Set.Ioi Y, Real.exp (-(π / 2) * t) * (1 + π * t) ^ q :=
      setIntegral_nonneg measurableSet_Ioi fun t ht => by
        have ht0 : 0 ≤ t := (hY.trans ht).le; positivity
    positivity
  · simp only [f, smul_apply, add_apply, sub_apply, smul_eq_mul, hfvm_eq, hfvp_eq, hfv0_eq,
      hfL_eq, hfR_eq, hfup_eq, TrectDetourVertVal, ThorLVal, ThorRVal, TupVal]
    have h0 : cexp (π * I * ((0 : ℝ) : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)) = 1 := by simp
    have hm : cexp (π * I * ((-1 : ℝ) : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)) =
        cexp (-π * I * ((‖x‖ ^ 2 : ℝ) : ℂ)) := by congr 1; push_cast; ring
    have hp : cexp (π * I * ((1 : ℝ) : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)) =
        cexp (π * I * ((‖x‖ ^ 2 : ℝ) : ℂ)) := by congr 1; push_cast; ring
    rw [h0, hm, hp]; ring
  · intro x y hxy
    simp only [f, smul_apply, add_apply, sub_apply, hfvm_rad x y hxy, hfvp_rad x y hxy,
      hfv0_rad x y hxy, hfL_rad x y hxy, hfR_rad x y hxy, hfup_rad x y hxy]
  · have htri : SchwartzMap.seminorm ℝ p q f ≤
        (1 / 2 : ℝ) * (SchwartzMap.seminorm ℝ p q fvm + SchwartzMap.seminorm ℝ p q fvp +
          2 * SchwartzMap.seminorm ℝ p q fv0 + SchwartzMap.seminorm ℝ p q fL +
          SchwartzMap.seminorm ℝ p q fR + 2 * SchwartzMap.seminorm ℝ p q fup) := by
      rw [seminorm_smul_complex, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      gcongr
      have h1 := map_add_le_add (SchwartzMap.seminorm ℝ p q)
        (fvm + fvp - (2 : ℂ) • fv0 + fL - fR) ((2 * I : ℂ) • fup)
      have h2 := map_sub_le_add (SchwartzMap.seminorm ℝ p q)
        (fvm + fvp - (2 : ℂ) • fv0 + fL) fR
      have h3 := map_add_le_add (SchwartzMap.seminorm ℝ p q) (fvm + fvp - (2 : ℂ) • fv0) fL
      have h4 := map_sub_le_add (SchwartzMap.seminorm ℝ p q) (fvm + fvp) ((2 : ℂ) • fv0)
      have h5 := map_add_le_add (SchwartzMap.seminorm ℝ p q) fvm fvp
      have h2v : SchwartzMap.seminorm ℝ p q ((2 : ℂ) • fv0) =
          2 * SchwartzMap.seminorm ℝ p q fv0 := by rw [seminorm_smul_complex]; norm_num
      have h2u : SchwartzMap.seminorm ℝ p q ((2 * I : ℂ) • fup) =
          2 * SchwartzMap.seminorm ℝ p q fup := by
        rw [seminorm_smul_complex, norm_mul, Complex.norm_I, mul_one]; norm_num
      linarith
    have hL' := hfL_sem p q; have hR' := hfR_sem p q; have hu' := hfup_sem p q
    simp only [abs_neg, abs_one, abs_zero, max_eq_left zero_le_one, max_eq_right zero_le_one,
      sub_neg_eq_add, zero_add, sub_zero, mul_one] at hL' hR'
    have hm' := hfvm_sem p q; have hp' := hfvp_sem p q; have h0' := hfv0_sem p q
    dsimp only [K]; linarith

/-- Universal parametric holomorphy of `w ↦ iteratedFDeriv ℝ q (F w) x v` for a vertical-ray
Schwartz piece `w ↦ vertPiece (φ w)`. -/
private lemma differentiableAt_vertPiece_deriv {Y₀ C r : ℝ} (hY₀ : 0 < Y₀) (hC : 0 ≤ C)
    (hr : 0 < r) (c : ℝ) {w₀ : ℂ} {φ : ℂ → ℝ → ℂ} {F : ℂ → 𝓢(E8, ℂ)}
    (hF_eq : ∀ w ∈ Metric.ball w₀ (2 * r), ∀ x : E8, F w x =
      ∫ u in Set.Ioi Y₀, ((u : ℂ) ^ 4)⁻¹ * φ w u *
        cexp (π * I * ((c : ℂ) + I / (u : ℂ)) * ((‖x‖ ^ 2 : ℝ) : ℂ)))
    (hφ_meas : ∀ w ∈ Metric.ball w₀ (2 * r),
      AEStronglyMeasurable (φ w) (volume.restrict (Set.Ioi Y₀)))
    (hφ_diff : ∀ u ∈ Set.Ioi Y₀, DifferentiableOn ℂ (fun w => φ w u) (Metric.ball w₀ (2 * r)))
    (hφ_bd : ∀ w ∈ Metric.ball w₀ (2 * r), ∀ u ∈ Set.Ioi Y₀, ‖φ w u‖ ≤ C * Real.exp (-π * u))
    (q : ℕ) (x : E8) (v : Fin q → E8) :
    DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (F w) x v) w₀ := by
  let G : ℝ → ℂ := fun u =>
    iteratedFDeriv ℝ q (fun y : E8 =>
      cexp (π * I * ((c : ℂ) + I / (u : ℂ)) * ((‖y‖ ^ 2 : ℝ) : ℂ))) x v
  obtain ⟨d₀, K, _, hK⟩ := norm_iteratedFDeriv_gaussian_le 8 q
  let Mv : ℝ := ∏ i, ‖v i‖
  let C_G : ℝ := K * (1 + π * (|c| + Y₀⁻¹)) ^ q * (1 + ‖x‖) ^ (d₀ * q) * Mv
  have hG_bd : ∀ u ∈ Set.Ioi Y₀, ‖G u‖ ≤ C_G := by
    intro u hu
    have hu0 : 0 < u := hY₀.trans hu
    have hγ_im : 0 < ((c : ℂ) + I / (u : ℂ)).im := by
      have : ((c : ℂ) + I / (u : ℂ)).im = u⁻¹ := by
        simp [div_eq_mul_inv, Complex.inv_re, Complex.ofReal_re]
        field_simp [hu0.ne']
      rw [this]; exact inv_pos.mpr hu0
    have hγ_norm : ‖(c : ℂ) + I / (u : ℂ)‖ ≤ |c| + Y₀⁻¹ := by
      calc ‖(c : ℂ) + I / (u : ℂ)‖ ≤ ‖(c : ℂ)‖ + ‖I / (u : ℂ)‖ := norm_add_le _ _
        _ = |c| + u⁻¹ := by
            simp [Complex.norm_real, Real.norm_of_nonneg hu0.le, one_div]
        _ ≤ |c| + Y₀⁻¹ := by gcongr; exact hu.le
    have h1 := (iteratedFDeriv ℝ q (fun y : E8 =>
      cexp (π * I * ((c : ℂ) + I / (u : ℂ)) * ((‖y‖ ^ 2 : ℝ) : ℂ))) x).le_opNorm v
    have h2 := hK _ hγ_im x
    have hexp1 : Real.exp (-π * ((c : ℂ) + I / (u : ℂ)).im * ‖x‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have := mul_nonneg (mul_pos Real.pi_pos hγ_im).le (sq_nonneg ‖x‖); linarith)
    have hp : (1 + π * ‖(c : ℂ) + I / (u : ℂ)‖) ^ q ≤ (1 + π * (|c| + Y₀⁻¹)) ^ q :=
      pow_le_pow_left₀ (by positivity) (by gcongr) q
    have h3 : ‖iteratedFDeriv ℝ q (fun y : E8 =>
        cexp (π * I * ((c : ℂ) + I / (u : ℂ)) * ((‖y‖ ^ 2 : ℝ) : ℂ))) x‖ ≤
        K * (1 + π * (|c| + Y₀⁻¹)) ^ q * (1 + ‖x‖) ^ (d₀ * q) :=
      h2.trans ((mul_le_mul_of_nonneg_left hexp1 (by positivity)).trans (by rw [mul_one]; gcongr))
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  have hG_meas : AEStronglyMeasurable G (volume.restrict (Set.Ioi Y₀)) := by
    have hγ_cont : ContinuousOn (fun u : ℝ => (c : ℂ) + I / (u : ℂ)) (Set.Ioi Y₀) :=
      continuousOn_const.add (continuousOn_const.div Complex.continuous_ofReal.continuousOn
        fun u hu => Complex.ofReal_ne_zero.mpr (hY₀.trans hu).ne')
    have hcont := (evalMultilinear v).continuous.comp_continuousOn
      ((continuous_iteratedFDeriv_gaussian 8 q x).comp_continuousOn hγ_cont)
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hrepr : ∀ w ∈ Metric.ball w₀ (2 * r),
      iteratedFDeriv ℝ q (F w) x v =
        ∫ u in Set.Ioi Y₀, ((u : ℂ) ^ 4)⁻¹ * φ w u * G u := by
    intro w hw
    let φH : ℍ → ℂ := fun z => φ w z.im
    have hφH_eq : ∀ u ∈ Set.Ioi Y₀, φH (ofComplex (I * (u : ℂ))) = φ w u := fun u hu => by
      have him : 0 < (I * (u : ℂ)).im := by simpa using hY₀.trans hu
      simp [φH, UpperHalfPlane.ofComplex_apply_of_im_pos him]
    obtain ⟨f, hfx, _, hfd, _⟩ := exists_schwartzMap_vertPiece hY₀ hC c (φ := φH)
      ((hφ_meas w hw).congr (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu; exact (hφH_eq u hu).symm))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          rw [hφH_eq u hu]; exact hφ_bd w hw u hu)
    have hFf : F w = f := by
      ext y; rw [hF_eq w hw y, hfx y]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [hφH_eq u hu]
    rw [hFf, ← evalMultilinear_apply v, hfd q x]
    have hint_vec : IntegrableOn (fun u : ℝ =>
        (((u : ℂ) ^ 4)⁻¹ * φH (ofComplex (I * (u : ℂ)))) •
          iteratedFDeriv ℝ q (fun y : E8 =>
            cexp (π * I * ((c : ℂ) + I / (u : ℂ)) * ((‖y‖ ^ 2 : ℝ) : ℂ))) x)
        (Set.Ioi Y₀) volume := by
      have hmeas_u : AEStronglyMeasurable (fun u : ℝ =>
          ((u : ℂ) ^ 4)⁻¹ * φH (ofComplex (I * (u : ℂ)))) (volume.restrict (Set.Ioi Y₀)) := by
        have h1 : ContinuousOn (fun u : ℝ => ((u : ℂ) ^ 4)⁻¹) (Set.Ioi Y₀) :=
          (Complex.continuous_ofReal.continuousOn.pow 4).inv₀
            fun u hu => pow_ne_zero 4 (Complex.ofReal_ne_zero.mpr (hY₀.trans hu).ne')
        exact (h1.aestronglyMeasurable measurableSet_Ioi).mul
          ((hφ_meas w hw).congr (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu; exact (hφH_eq u hu).symm))
      have hmeas_d : AEStronglyMeasurable (fun u : ℝ =>
          iteratedFDeriv ℝ q (fun y : E8 =>
            cexp (π * I * ((c : ℂ) + I / (u : ℂ)) * ((‖y‖ ^ 2 : ℝ) : ℂ))) x)
          (volume.restrict (Set.Ioi Y₀)) := by
        have hγ_cont : ContinuousOn (fun u : ℝ => (c : ℂ) + I / (u : ℂ)) (Set.Ioi Y₀) :=
          continuousOn_const.add (continuousOn_const.div Complex.continuous_ofReal.continuousOn
            fun u hu => Complex.ofReal_ne_zero.mpr (hY₀.trans hu).ne')
        exact ((continuous_iteratedFDeriv_gaussian 8 q x).comp_continuousOn hγ_cont)
          |>.aestronglyMeasurable measurableSet_Ioi
      refine ((integrableOn_exp_mul_Ioi (a := -π) (by linarith [Real.pi_pos]) Y₀).const_mul
        (Y₀⁻¹ ^ 4 * C * (K * (1 + π * (|c| + Y₀⁻¹)) ^ q * (1 + ‖x‖) ^ (d₀ * q)))).mono'
        (hmeas_u.smul hmeas_d) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hY₀.trans hu
      rw [hφH_eq u hu, norm_smul, norm_mul, norm_inv, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hu0.le]
      have hinv4 : (u ^ 4)⁻¹ ≤ Y₀⁻¹ ^ 4 := by
        rw [inv_pow]; exact inv_anti₀ (pow_pos hY₀ 4) (pow_le_pow_left₀ hY₀.le hu.le 4)
      have hγ_im : 0 < ((c : ℂ) + I / (u : ℂ)).im := by
        have : ((c : ℂ) + I / (u : ℂ)).im = u⁻¹ := by
          simp [div_eq_mul_inv, Complex.inv_re, Complex.ofReal_re]
          field_simp [hu0.ne']
        rw [this]; exact inv_pos.mpr hu0
      have hγ_norm : ‖(c : ℂ) + I / (u : ℂ)‖ ≤ |c| + Y₀⁻¹ := by
        calc ‖(c : ℂ) + I / (u : ℂ)‖ ≤ ‖(c : ℂ)‖ + ‖I / (u : ℂ)‖ := norm_add_le _ _
          _ = |c| + u⁻¹ := by
              simp [Complex.norm_real, Real.norm_of_nonneg hu0.le, one_div]
          _ ≤ |c| + Y₀⁻¹ := by gcongr; exact hu.le
      have h2 := hK _ hγ_im x
      have hexp1 : Real.exp (-π * ((c : ℂ) + I / (u : ℂ)).im * ‖x‖ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          have := mul_nonneg (mul_pos Real.pi_pos hγ_im).le (sq_nonneg ‖x‖); linarith)
      have h3 : ‖iteratedFDeriv ℝ q (fun y : E8 =>
          cexp (π * I * ((c : ℂ) + I / (u : ℂ)) * ((‖y‖ ^ 2 : ℝ) : ℂ))) x‖ ≤
          K * (1 + π * (|c| + Y₀⁻¹)) ^ q * (1 + ‖x‖) ^ (d₀ * q) := by
        have hp : (1 + π * ‖(c : ℂ) + I / (u : ℂ)‖) ^ q ≤ (1 + π * (|c| + Y₀⁻¹)) ^ q :=
          pow_le_pow_left₀ (by positivity) (by gcongr) q
        exact h2.trans ((mul_le_mul_of_nonneg_left hexp1 (by positivity)).trans
          (by rw [mul_one]; gcongr))
      calc (u ^ 4)⁻¹ * ‖φ w u‖ * ‖iteratedFDeriv ℝ q _ x‖
          ≤ Y₀⁻¹ ^ 4 * (C * Real.exp (-π * u)) *
              (K * (1 + π * (|c| + Y₀⁻¹)) ^ q * (1 + ‖x‖) ^ (d₀ * q)) := by
            exact mul_le_mul (mul_le_mul hinv4 (hφ_bd w hw u hu) (norm_nonneg _) (by positivity))
              h3 (norm_nonneg _) (by positivity)
        _ = (Y₀⁻¹ ^ 4 * C * (K * (1 + π * (|c| + Y₀⁻¹)) ^ q * (1 + ‖x‖) ^ (d₀ * q))) *
              Real.exp (-π * u) := by ring
    rw [← (evalMultilinear v).integral_comp_comm hint_vec]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    simp only [evalMultilinear_apply, smul_apply, smul_eq_mul, hφH_eq u hu, G]
  have hdiff_int := differentiableAt_integral_of_holomorphic_dominated measurableSet_Ioi hr
    (f := fun w u => ((u : ℂ) ^ 4)⁻¹ * φ w u * G u)
    (B := fun u => (Y₀⁻¹ ^ 4 * C * C_G) * Real.exp (-π * u))
    (fun w hw => by
      have h1 : ContinuousOn (fun u : ℝ => ((u : ℂ) ^ 4)⁻¹) (Set.Ioi Y₀) :=
        (Complex.continuous_ofReal.continuousOn.pow 4).inv₀
          fun u hu => pow_ne_zero 4 (Complex.ofReal_ne_zero.mpr (hY₀.trans hu).ne')
      exact ((h1.aestronglyMeasurable measurableSet_Ioi).mul (hφ_meas w hw)).mul hG_meas)
    (fun u hu => ((differentiableOn_const _).mul (hφ_diff u hu)).mul (differentiableOn_const _))
    ((integrableOn_exp_mul_Ioi (a := -π) (by linarith [Real.pi_pos]) Y₀).const_mul _)
    (fun w hw u hu => by
      have hu0 : 0 < u := hY₀.trans hu
      rw [norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu0.le]
      have hinv4 : (u ^ 4)⁻¹ ≤ Y₀⁻¹ ^ 4 := by
        rw [inv_pow]; exact inv_anti₀ (pow_pos hY₀ 4) (pow_le_pow_left₀ hY₀.le hu.le 4)
      calc (u ^ 4)⁻¹ * ‖φ w u‖ * ‖G u‖
          ≤ Y₀⁻¹ ^ 4 * (C * Real.exp (-π * u)) * C_G :=
            mul_le_mul (mul_le_mul hinv4 (hφ_bd w hw u hu) (norm_nonneg _) (by positivity))
              (hG_bd u hu) (norm_nonneg _) (by positivity)
        _ = (Y₀⁻¹ ^ 4 * C * C_G) * Real.exp (-π * u) := by ring)
  exact hdiff_int.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Metric.ball_mem_nhds w₀ (by linarith)) hrepr)

/-- Universal parametric holomorphy of `w ↦ iteratedFDeriv ℝ q (F w) x v` for an upper-ray
Schwartz piece `w ↦ upPiece (φ w)`. -/
private lemma differentiableAt_upPiece_deriv {Y C r : ℝ} (hY : 0 < Y) (hC : 0 ≤ C) (hr : 0 < r)
    {w₀ : ℂ} {φ : ℂ → ℝ → ℂ} {F : ℂ → 𝓢(E8, ℂ)}
    (hF_eq : ∀ w ∈ Metric.ball w₀ (2 * r), ∀ x : E8, F w x =
      ∫ t in Set.Ioi Y, φ w t * cexp (-π * (t : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)))
    (hφ_meas : ∀ w ∈ Metric.ball w₀ (2 * r),
      AEStronglyMeasurable (φ w) (volume.restrict (Set.Ioi Y)))
    (hφ_diff : ∀ t ∈ Set.Ioi Y, DifferentiableOn ℂ (fun w => φ w t) (Metric.ball w₀ (2 * r)))
    (hφ_bd : ∀ w ∈ Metric.ball w₀ (2 * r), ∀ t ∈ Set.Ioi Y, ‖φ w t‖ ≤ C * Real.exp (-π * t))
    (q : ℕ) (x : E8) (v : Fin q → E8) :
    DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (F w) x v) w₀ := by
  let G : ℝ → ℂ := fun t =>
    iteratedFDeriv ℝ q (fun y : E8 =>
      cexp (π * I * (I * (t : ℂ)) * ((‖y‖ ^ 2 : ℝ) : ℂ))) x v
  obtain ⟨d₀, K, _, hK⟩ := norm_iteratedFDeriv_gaussian_le 8 q
  let Mv : ℝ := ∏ i, ‖v i‖
  have hG_bd : ∀ t ∈ Set.Ioi Y,
      ‖G t‖ ≤ K * (1 + π * t) ^ q * (1 + ‖x‖) ^ (d₀ * q) * Mv := by
    intro t ht
    have ht0 : 0 < t := hY.trans ht
    have h1 := (iteratedFDeriv ℝ q (fun y : E8 =>
      cexp (π * I * (I * (t : ℂ)) * ((‖y‖ ^ 2 : ℝ) : ℂ))) x).le_opNorm v
    have h2 := hK (I * (t : ℂ)) (by simpa using ht0) x
    have hnorm : ‖I * (t : ℂ)‖ = t := by simp [Real.norm_of_nonneg ht0.le]
    have hexp1 : Real.exp (-π * (I * (t : ℂ)).im * ‖x‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have : (I * (t : ℂ)).im = t := by simp
        rw [this]
        have := mul_nonneg (mul_pos Real.pi_pos ht0).le (sq_nonneg ‖x‖); linarith)
    rw [hnorm] at h2
    have h3 : ‖iteratedFDeriv ℝ q (fun y : E8 =>
        cexp (π * I * (I * (t : ℂ)) * ((‖y‖ ^ 2 : ℝ) : ℂ))) x‖ ≤
        K * (1 + π * t) ^ q * (1 + ‖x‖) ^ (d₀ * q) :=
      h2.trans ((mul_le_mul_of_nonneg_left hexp1 (by positivity)).trans (by rw [mul_one]))
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  have hG_meas : AEStronglyMeasurable G (volume.restrict (Set.Ioi Y)) := by
    have hcont : Continuous G := (evalMultilinear v).continuous.comp
      ((continuous_iteratedFDeriv_gaussian 8 q x).comp
        ((continuous_const (y := I)).mul Complex.continuous_ofReal))
    exact hcont.aestronglyMeasurable
  have hint_poly : IntegrableOn (fun t : ℝ => Real.exp (-π * t) * (1 + π * t) ^ q)
      (Set.Ioi Y) volume := by
    have hle : ∀ t ∈ Set.Ioi Y, ‖Real.exp (-π * t) * (1 + π * t) ^ q‖ ≤
        (2 : ℝ) ^ q * (Real.exp (-π * t) + π ^ q * (t ^ q * Real.exp (-π * t))) := by
      intro t ht
      have ht0 : 0 ≤ t := (hY.trans ht).le
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 : (1 + π * t) ^ q ≤ (2 : ℝ) ^ q * (1 + (π * t) ^ q) := by
        have hmax : 1 + π * t ≤ 2 * max 1 (π * t) := by
          linarith [le_max_left 1 (π * t), le_max_right 1 (π * t)]
        calc (1 + π * t) ^ q ≤ (2 * max 1 (π * t)) ^ q :=
              pow_le_pow_left₀ (by positivity) hmax q
          _ = (2 : ℝ) ^ q * (max 1 (π * t)) ^ q := mul_pow _ _ _
          _ ≤ (2 : ℝ) ^ q * (1 + (π * t) ^ q) := by
              gcongr
              rcases max_choice 1 (π * t) with h | h <;> rw [h]
              · simp; positivity
              · linarith
      calc Real.exp (-π * t) * (1 + π * t) ^ q
          ≤ Real.exp (-π * t) * ((2 : ℝ) ^ q * (1 + (π * t) ^ q)) := by gcongr
        _ = (2 : ℝ) ^ q * (Real.exp (-π * t) + π ^ q * (t ^ q * Real.exp (-π * t))) := by
            rw [mul_pow]; ring
    refine (((integrableOn_exp_mul_Ioi (a := -π) (by linarith [Real.pi_pos]) Y).add
      ((integrableOn_pow_mul_exp_neg_Ioi q Real.pi_pos hY.le).const_mul (π ^ q))).const_mul
      ((2 : ℝ) ^ q)).mono'
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        ((continuous_const.add (continuous_const.mul continuous_id)).pow q)).aestronglyMeasurable
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hle t ht
  have hrepr : ∀ w ∈ Metric.ball w₀ (2 * r),
      iteratedFDeriv ℝ q (F w) x v = ∫ t in Set.Ioi Y, φ w t * G t := by
    intro w hw
    let φH : ℍ → ℂ := fun z => φ w z.im
    have hφH_eq : ∀ t ∈ Set.Ioi Y, φH (ofComplex (I * (t : ℂ))) = φ w t := fun t ht => by
      have him : 0 < (I * (t : ℂ)).im := by simpa using hY.trans ht
      simp [φH, UpperHalfPlane.ofComplex_apply_of_im_pos him]
    obtain ⟨f, hfx, _, hfd, _⟩ := exists_schwartzMap_upPiece hY hC (φ := φH)
      ((hφ_meas w hw).congr (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact (hφH_eq t ht).symm))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [hφH_eq t ht]; exact hφ_bd w hw t ht)
    have hFf : F w = f := by
      ext y; rw [hF_eq w hw y, hfx y]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [hφH_eq t ht]
    rw [hFf, ← evalMultilinear_apply v, hfd q x]
    have hint_vec : IntegrableOn (fun t : ℝ =>
        φH (ofComplex (I * (t : ℂ))) •
          iteratedFDeriv ℝ q (fun y : E8 =>
            cexp (π * I * (I * (t : ℂ)) * ((‖y‖ ^ 2 : ℝ) : ℂ))) x)
        (Set.Ioi Y) volume := by
      refine (hint_poly.const_mul (C * K * (1 + ‖x‖) ^ (d₀ * q))).mono'
        (((hφ_meas w hw).congr (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact (hφH_eq t ht).symm))
          |>.smul ((continuous_iteratedFDeriv_gaussian 8 q x).comp
            (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := hY.trans ht
      rw [hφH_eq t ht, norm_smul]
      have h2 := hK (I * (t : ℂ)) (by simpa using ht0) x
      have hnorm : ‖I * (t : ℂ)‖ = t := by simp [Real.norm_of_nonneg ht0.le]
      have hexp1 : Real.exp (-π * (I * (t : ℂ)).im * ‖x‖ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          have : (I * (t : ℂ)).im = t := by simp
          rw [this]
          have := mul_nonneg (mul_pos Real.pi_pos ht0).le (sq_nonneg ‖x‖); linarith)
      rw [hnorm] at h2
      have h3 : ‖iteratedFDeriv ℝ q (fun y : E8 =>
          cexp (π * I * (I * (t : ℂ)) * ((‖y‖ ^ 2 : ℝ) : ℂ))) x‖ ≤
          K * (1 + π * t) ^ q * (1 + ‖x‖) ^ (d₀ * q) :=
        h2.trans ((mul_le_mul_of_nonneg_left hexp1 (by positivity)).trans (by rw [mul_one]))
      calc ‖φ w t‖ * ‖iteratedFDeriv ℝ q _ x‖
          ≤ (C * Real.exp (-π * t)) * (K * (1 + π * t) ^ q * (1 + ‖x‖) ^ (d₀ * q)) :=
            mul_le_mul (hφ_bd w hw t ht) h3 (norm_nonneg _) (by positivity)
        _ = C * K * (1 + ‖x‖) ^ (d₀ * q) * (Real.exp (-π * t) * (1 + π * t) ^ q) := by ring
    rw [← (evalMultilinear v).integral_comp_comm hint_vec]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [evalMultilinear_apply, smul_apply, smul_eq_mul, hφH_eq t ht, G]
  have hdiff_int := differentiableAt_integral_of_holomorphic_dominated measurableSet_Ioi hr
    (f := fun w t => φ w t * G t)
    (B := fun t => (C * K * (1 + ‖x‖) ^ (d₀ * q) * Mv) * (Real.exp (-π * t) * (1 + π * t) ^ q))
    (fun w hw => (hφ_meas w hw).mul hG_meas)
    (fun t ht => (hφ_diff t ht).mul (differentiableOn_const _))
    (hint_poly.const_mul _)
    (fun w hw t ht => by
      rw [norm_mul]
      calc ‖φ w t‖ * ‖G t‖
          ≤ (C * Real.exp (-π * t)) * (K * (1 + π * t) ^ q * (1 + ‖x‖) ^ (d₀ * q) * Mv) :=
            mul_le_mul (hφ_bd w hw t ht) (hG_bd t ht) (norm_nonneg _) (by positivity)
        _ = (C * K * (1 + ‖x‖) ^ (d₀ * q) * Mv) * (Real.exp (-π * t) * (1 + π * t) ^ q) := by
            ring)
  exact hdiff_int.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Metric.ball_mem_nhds w₀ (by linarith)) hrepr)

/-- Universal parametric holomorphy of `w ↦ iteratedFDeriv ℝ q (F w) x v` for a compact-interval
Gaussian integral piece `w ↦ seg (weight w, γ)`. -/
private lemma differentiableAt_seg_deriv {a b lam Mγ C r : ℝ} (hab : a ≤ b) (hlam : 0 < lam)
    (hC : 0 ≤ C) (hr : 0 < r) {w₀ : ℂ} {wt : ℂ → ℝ → ℂ} {γ : ℝ → ℂ} {F : ℂ → 𝓢(E8, ℂ)}
    (hF_eq : ∀ w ∈ Metric.ball w₀ (2 * r), ∀ x : E8, F w x =
      ∫ t in a..b, wt w t * cexp (π * I * γ t * ((‖x‖ ^ 2 : ℝ) : ℂ)))
    (hwt_meas : ∀ w ∈ Metric.ball w₀ (2 * r),
      AEStronglyMeasurable (wt w) (volume.restrict (Set.Ioc a b)))
    (hwt_diff : ∀ t ∈ Set.Ioc a b, DifferentiableOn ℂ (fun w => wt w t) (Metric.ball w₀ (2 * r)))
    (hwt_bd : ∀ w ∈ Metric.ball w₀ (2 * r), ∀ t ∈ Set.Ioc a b, ‖wt w t‖ ≤ C)
    (hγ_meas : AEStronglyMeasurable γ (volume.restrict (Set.Ioc a b)))
    (hγ_im : ∀ t ∈ Set.Ioc a b, lam ≤ (γ t).im)
    (hγ_norm : ∀ t ∈ Set.Ioc a b, ‖γ t‖ ≤ Mγ)
    (q : ℕ) (x : E8) (v : Fin q → E8) :
    DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (F w) x v) w₀ := by
  let G : ℝ → ℂ := fun t =>
    iteratedFDeriv ℝ q (fun y : E8 => cexp (π * I * γ t * ((‖y‖ ^ 2 : ℝ) : ℂ))) x v
  obtain ⟨d₀, K, _, hK⟩ := norm_iteratedFDeriv_gaussian_le 8 q
  let Mv : ℝ := ∏ i, ‖v i‖
  let C_G : ℝ := K * (1 + π * max 0 Mγ) ^ q * (1 + ‖x‖) ^ (d₀ * q) * Mv
  have hG_bd : ∀ t ∈ Set.Ioc a b, ‖G t‖ ≤ C_G := by
    intro t ht
    have h1 := (iteratedFDeriv ℝ q (fun y : E8 =>
      cexp (π * I * γ t * ((‖y‖ ^ 2 : ℝ) : ℂ))) x).le_opNorm v
    have him : 0 < (γ t).im := lt_of_lt_of_le hlam (hγ_im t ht)
    have h2 := hK (γ t) him x
    have hexp1 : Real.exp (-π * (γ t).im * ‖x‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have := mul_nonneg (mul_pos Real.pi_pos him).le (sq_nonneg ‖x‖); linarith)
    have hp : (1 + π * ‖γ t‖) ^ q ≤ (1 + π * max 0 Mγ) ^ q :=
      pow_le_pow_left₀ (by positivity)
        (by gcongr; exact (hγ_norm t ht).trans (le_max_right 0 Mγ)) q
    have h3 : ‖iteratedFDeriv ℝ q (fun y : E8 =>
        cexp (π * I * γ t * ((‖y‖ ^ 2 : ℝ) : ℂ))) x‖ ≤
        K * (1 + π * max 0 Mγ) ^ q * (1 + ‖x‖) ^ (d₀ * q) :=
      h2.trans ((mul_le_mul_of_nonneg_left hexp1 (by positivity)).trans (by rw [mul_one]; gcongr))
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  have hG_meas : AEStronglyMeasurable G (volume.restrict (Set.Ioc a b)) :=
    ((evalMultilinear v).continuous.comp (continuous_iteratedFDeriv_gaussian 8 q x))
      |>.comp_aestronglyMeasurable hγ_meas
  have hrepr : ∀ w ∈ Metric.ball w₀ (2 * r),
      iteratedFDeriv ℝ q (F w) x v = ∫ t in Set.Ioc a b, wt w t * G t := by
    intro w hw
    obtain ⟨f, hfx, _, hfd, _⟩ := exists_schwartzMap_seg hab hlam hC
      (hwt_meas w hw) (hwt_bd w hw) hγ_meas hγ_im hγ_norm
    have hFf : F w = f := by ext y; rw [hF_eq w hw y, hfx y]
    rw [hFf, ← evalMultilinear_apply v, hfd q x]
    have hint_vec : IntegrableOn (fun t : ℝ =>
        wt w t • iteratedFDeriv ℝ q
          (fun y : E8 => cexp (π * I * γ t * ((‖y‖ ^ 2 : ℝ) : ℂ))) x)
        (Set.Ioc a b) volume := by
      refine (integrableOn_const (hs := measure_Ioc_lt_top.ne)
        (C := C * (K * (1 + π * max 0 Mγ) ^ q * (1 + ‖x‖) ^ (d₀ * q)))).mono'
        ((hwt_meas w hw).smul
          ((continuous_iteratedFDeriv_gaussian 8 q x).comp_aestronglyMeasurable hγ_meas)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [norm_smul]
      have him : 0 < (γ t).im := lt_of_lt_of_le hlam (hγ_im t ht)
      have h2 := hK (γ t) him x
      have hexp1 : Real.exp (-π * (γ t).im * ‖x‖ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          have := mul_nonneg (mul_pos Real.pi_pos him).le (sq_nonneg ‖x‖); linarith)
      have hp : (1 + π * ‖γ t‖) ^ q ≤ (1 + π * max 0 Mγ) ^ q :=
        pow_le_pow_left₀ (by positivity)
          (by gcongr; exact (hγ_norm t ht).trans (le_max_right 0 Mγ)) q
      have h3 : ‖iteratedFDeriv ℝ q (fun y : E8 =>
          cexp (π * I * γ t * ((‖y‖ ^ 2 : ℝ) : ℂ))) x‖ ≤
          K * (1 + π * max 0 Mγ) ^ q * (1 + ‖x‖) ^ (d₀ * q) :=
        h2.trans ((mul_le_mul_of_nonneg_left hexp1 (by positivity)).trans (by rw [mul_one]; gcongr))
      exact mul_le_mul (hwt_bd w hw t ht) h3 (norm_nonneg _) hC
    rw [← (evalMultilinear v).integral_comp_comm hint_vec]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
    simp only [evalMultilinear_apply, smul_apply, smul_eq_mul, G]
  have hdiff_int := differentiableAt_integral_of_holomorphic_dominated measurableSet_Ioc hr
    (f := fun w t => wt w t * G t) (B := fun _ => C * C_G)
    (fun w hw => (hwt_meas w hw).mul hG_meas)
    (fun t ht => (hwt_diff t ht).mul (differentiableOn_const _))
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (fun w hw t ht => by
      rw [norm_mul]
      exact mul_le_mul (hwt_bd w hw t ht) (hG_bd t ht) (norm_nonneg _) hC)
  exact hdiff_int.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Metric.ball_mem_nhds w₀ (by linarith)) hrepr)

/-- Universal parametric holomorphy of `w ↦ iteratedFDeriv ℝ q (F w) x v` for a `TrectVal`
family on `ball w₀ (2 * r)`. -/
private lemma differentiableAt_Trect_deriv (s : Sector) {Y C r : ℝ} (hY : 0 < Y) (hC : 0 ≤ C)
    (hr : 0 < r) {w₀ : ℂ} {φ g3 : ℂ → ℍ → ℂ} {F : ℂ → 𝓢(E8, ℂ)}
    (hF_eq : ∀ w ∈ Metric.ball w₀ (2 * r), ∀ x : E8,
      F w x = TrectVal s Y (φ w) (g3 w) (‖x‖ ^ 2))
    (hφ_meas : ∀ w ∈ Metric.ball w₀ (2 * r),
      AEStronglyMeasurable (fun u : ℝ => φ w (ofComplex (I * (u : ℂ))))
        (volume.restrict (Set.Ioi (min Y⁻¹ Y))))
    (hφ_diff : ∀ u ∈ Set.Ioi (min Y⁻¹ Y),
      DifferentiableOn ℂ (fun w => φ w (ofComplex (I * (u : ℂ)))) (Metric.ball w₀ (2 * r)))
    (hφ_bd : ∀ w ∈ Metric.ball w₀ (2 * r), ∀ u ∈ Set.Ioi (min Y⁻¹ Y),
      ‖φ w (ofComplex (I * (u : ℂ)))‖ ≤ C * Real.exp (-π * u))
    (hg3_meas : ∀ w ∈ Metric.ball w₀ (2 * r),
      AEStronglyMeasurable (fun x : ℝ => g3 w (ofComplex ((x : ℂ) + (Y : ℂ) * I)))
        (volume.restrict (Set.Icc (-1) 1)))
    (hg3_diff : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      DifferentiableOn ℂ (fun w => g3 w (ofComplex ((x : ℂ) + (Y : ℂ) * I)))
        (Metric.ball w₀ (2 * r)))
    (hg3_bd : ∀ w ∈ Metric.ball w₀ (2 * r), ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖g3 w (ofComplex ((x : ℂ) + (Y : ℂ) * I))‖ ≤ C)
    (q : ℕ) (x : E8) (v : Fin q → E8) :
    DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (F w) x v) w₀ := by
  classical
  have hYinv : 0 < Y⁻¹ := inv_pos.mpr hY
  have hsub_inv : Set.Ioi Y⁻¹ ⊆ Set.Ioi (min Y⁻¹ Y) := Set.Ioi_subset_Ioi (min_le_left _ _)
  have hsub_Y : Set.Ioi Y ⊆ Set.Ioi (min Y⁻¹ Y) := Set.Ioi_subset_Ioi (min_le_right _ _)
  let mkV : ℝ → ℂ → 𝓢(E8, ℂ) := fun c w =>
    if hw : w ∈ Metric.ball w₀ (2 * r) then
      (exists_schwartzMap_vertPiece hYinv hC c ((hφ_meas w hw).mono_set hsub_inv)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
            exact hφ_bd w hw u (hsub_inv hu))).choose
    else 0
  have hmkV_eq : ∀ c w (hw : w ∈ Metric.ball w₀ (2 * r)) (y : E8),
      mkV c w y = ∫ u in Set.Ioi Y⁻¹, ((u : ℂ) ^ 4)⁻¹ * φ w (ofComplex (I * (u : ℂ))) *
        cexp (π * I * ((c : ℂ) + I / (u : ℂ)) * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
    intro c w hw y
    simp only [mkV, hw, ↓reduceDIte]
    exact (exists_schwartzMap_vertPiece hYinv hC c ((hφ_meas w hw).mono_set hsub_inv)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          exact hφ_bd w hw u (hsub_inv hu))).choose_spec.1 y
  let mkUp : ℂ → 𝓢(E8, ℂ) := fun w =>
    if hw : w ∈ Metric.ball w₀ (2 * r) then
      (exists_schwartzMap_upPiece hY hC ((hφ_meas w hw).mono_set hsub_Y)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            exact hφ_bd w hw t (hsub_Y ht))).choose
    else 0
  have hmkUp_eq : ∀ w (hw : w ∈ Metric.ball w₀ (2 * r)) (y : E8),
      mkUp w y = ∫ t in Set.Ioi Y, φ w (ofComplex (I * (t : ℂ))) *
        cexp (-π * (t : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
    intro w hw y
    simp only [mkUp, hw, ↓reduceDIte]
    exact (exists_schwartzMap_upPiece hY hC ((hφ_meas w hw).mono_set hsub_Y)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact hφ_bd w hw t (hsub_Y ht))).choose_spec.1 y
  have hmeasL : ∀ w ∈ Metric.ball w₀ (2 * r),
      AEStronglyMeasurable (fun s : ℝ => g3 w (ofComplex (((s + 1 : ℝ) : ℂ) + (Y : ℂ) * I)))
        (volume.restrict (Set.Ioc (-1) 0)) := fun w hw =>
    (hg3_meas w hw).comp_quasiMeasurePreserving qmp_add_one_Ioc_Icc
  have hmeasR : ∀ w ∈ Metric.ball w₀ (2 * r),
      AEStronglyMeasurable (fun s : ℝ => g3 w (ofComplex (((s - 1 : ℝ) : ℂ) + (Y : ℂ) * I)))
        (volume.restrict (Set.Ioc 0 1)) := fun w hw =>
    (hg3_meas w hw).comp_quasiMeasurePreserving qmp_sub_one_Ioc_Icc
  let mkL : ℂ → 𝓢(E8, ℂ) := fun w =>
    if hw : w ∈ Metric.ball w₀ (2 * r) then
      (exists_schwartzMap_seg (γ := fun t : ℝ => (t : ℂ) + (Y : ℂ) * I)
          (a := -1) (b := 0) (lam := Y) (Mγ := 1 + Y) (C := C)
        (by norm_num) hY hC (hmeasL w hw)
        (fun t ht => hg3_bd w hw (t + 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
        (fun _ _ => by simp)
        (fun t ht => by
          calc ‖(t : ℂ) + (Y : ℂ) * I‖ ≤ ‖(t : ℂ)‖ + ‖(Y : ℂ) * I‖ := norm_add_le _ _
            _ = |t| + Y := by simp [Complex.norm_real, Real.norm_of_nonneg hY.le]
            _ ≤ 1 + Y := by
                have : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
                linarith)).choose
    else 0
  have hmkL_eq : ∀ w (hw : w ∈ Metric.ball w₀ (2 * r)) (y : E8),
      mkL w y = ∫ t in (-1 : ℝ)..0, g3 w (ofComplex (((t + 1 : ℝ) : ℂ) + (Y : ℂ) * I)) *
        cexp (π * I * ((t : ℂ) + (Y : ℂ) * I) * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
    intro w hw y; simp only [mkL, hw, ↓reduceDIte]
    exact (exists_schwartzMap_seg (γ := fun t : ℝ => (t : ℂ) + (Y : ℂ) * I)
        (a := -1) (b := 0) (lam := Y) (Mγ := 1 + Y) (C := C)
      (by norm_num) hY hC (hmeasL w hw)
      (fun t ht => hg3_bd w hw (t + 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
      (fun _ _ => by simp)
      (fun t ht => by
        calc ‖(t : ℂ) + (Y : ℂ) * I‖ ≤ ‖(t : ℂ)‖ + ‖(Y : ℂ) * I‖ := norm_add_le _ _
          _ = |t| + Y := by simp [Complex.norm_real, Real.norm_of_nonneg hY.le]
          _ ≤ 1 + Y := by
              have : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
              linarith)).choose_spec.1 y
  let mkR : ℂ → 𝓢(E8, ℂ) := fun w =>
    if hw : w ∈ Metric.ball w₀ (2 * r) then
      (exists_schwartzMap_seg (γ := fun t : ℝ => (t : ℂ) + (Y : ℂ) * I)
          (a := 0) (b := 1) (lam := Y) (Mγ := 1 + Y) (C := C)
        (by norm_num) hY hC (hmeasR w hw)
        (fun t ht => hg3_bd w hw (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
        (fun _ _ => by simp)
        (fun t ht => by
          calc ‖(t : ℂ) + (Y : ℂ) * I‖ ≤ ‖(t : ℂ)‖ + ‖(Y : ℂ) * I‖ := norm_add_le _ _
            _ = |t| + Y := by simp [Complex.norm_real, Real.norm_of_nonneg hY.le]
            _ ≤ 1 + Y := by
                have : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
                linarith)).choose
    else 0
  have hmkR_eq : ∀ w (hw : w ∈ Metric.ball w₀ (2 * r)) (y : E8),
      mkR w y = ∫ t in (0 : ℝ)..1, g3 w (ofComplex (((t - 1 : ℝ) : ℂ) + (Y : ℂ) * I)) *
        cexp (π * I * ((t : ℂ) + (Y : ℂ) * I) * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
    intro w hw y; simp only [mkR, hw, ↓reduceDIte]
    exact (exists_schwartzMap_seg (γ := fun t : ℝ => (t : ℂ) + (Y : ℂ) * I)
        (a := 0) (b := 1) (lam := Y) (Mγ := 1 + Y) (C := C)
      (by norm_num) hY hC (hmeasR w hw)
      (fun t ht => hg3_bd w hw (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
      (fun _ _ => by simp)
      (fun t ht => by
        calc ‖(t : ℂ) + (Y : ℂ) * I‖ ≤ ‖(t : ℂ)‖ + ‖(Y : ℂ) * I‖ := norm_add_le _ _
          _ = |t| + Y := by simp [Complex.norm_real, Real.norm_of_nonneg hY.le]
          _ ≤ 1 + Y := by
              have : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
              linarith)).choose_spec.1 y
  have hdV : ∀ c : ℝ, DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (mkV c w) x v) w₀ := fun c =>
    differentiableAt_vertPiece_deriv hYinv hC hr c (hmkV_eq c)
      (fun w hw => (hφ_meas w hw).mono_set hsub_inv)
      (fun u hu => hφ_diff u (hsub_inv hu))
      (fun w hw u hu => hφ_bd w hw u (hsub_inv hu)) q x v
  have hdUp : DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (mkUp w) x v) w₀ :=
    differentiableAt_upPiece_deriv hY hC hr hmkUp_eq
      (fun w hw => (hφ_meas w hw).mono_set hsub_Y)
      (fun t ht => hφ_diff t (hsub_Y ht))
      (fun w hw t ht => hφ_bd w hw t (hsub_Y ht)) q x v
  have hdL : DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (mkL w) x v) w₀ :=
    differentiableAt_seg_deriv (a := -1) (b := 0) (lam := Y) (Mγ := 1 + Y)
      (by norm_num) hY hC hr hmkL_eq hmeasL
      (fun t ht => hg3_diff (t + 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (fun w hw t ht => hg3_bd w hw (t + 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
      (fun _ _ => by simp)
      (fun t ht => by
        calc ‖(t : ℂ) + (Y : ℂ) * I‖ ≤ ‖(t : ℂ)‖ + ‖(Y : ℂ) * I‖ := norm_add_le _ _
          _ = |t| + Y := by simp [Complex.norm_real, Real.norm_of_nonneg hY.le]
          _ ≤ 1 + Y := by
              have : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩; linarith)
      q x v
  have hdR : DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (mkR w) x v) w₀ :=
    differentiableAt_seg_deriv (a := 0) (b := 1) (lam := Y) (Mγ := 1 + Y)
      (by norm_num) hY hC hr hmkR_eq hmeasR
      (fun t ht => hg3_diff (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (fun w hw t ht => hg3_bd w hw (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
      (fun _ _ => by simp)
      (fun t ht => by
        calc ‖(t : ℂ) + (Y : ℂ) * I‖ ≤ ‖(t : ℂ)‖ + ‖(Y : ℂ) * I‖ := norm_add_le _ _
          _ = |t| + Y := by simp [Complex.norm_real, Real.norm_of_nonneg hY.le]
          _ ≤ 1 + Y := by
              have : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩; linarith)
      q x v
  have hcomb : DifferentiableAt ℂ (fun w =>
      (1 / 2 : ℂ) * ((-s.sign * I) * (iteratedFDeriv ℝ q (mkV (-1) w) x v +
        iteratedFDeriv ℝ q (mkV 1 w) x v - 2 * iteratedFDeriv ℝ q (mkV 0 w) x v) +
        iteratedFDeriv ℝ q (mkL w) x v - iteratedFDeriv ℝ q (mkR w) x v +
        (2 * I : ℂ) * iteratedFDeriv ℝ q (mkUp w) x v)) w₀ :=
    (differentiableAt_const _).mul
      ((((((differentiableAt_const _).mul (((hdV (-1)).add (hdV 1)).sub
        ((differentiableAt_const _).mul (hdV 0)))).add hdL).sub hdR).add
        ((differentiableAt_const _).mul hdUp)))
  refine hcomb.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds w₀ (by linarith : 0 < 2 * r)] with w hw
  have hFw : F w = (1 / 2 : ℂ) •
      ((-s.sign * I) • (mkV (-1) w + mkV 1 w - (2 : ℂ) • mkV 0 w) +
        mkL w - mkR w + (2 * I : ℂ) • mkUp w) := by
    ext y
    rw [hF_eq w hw y]
    simp only [smul_apply, add_apply, sub_apply, smul_eq_mul, hmkV_eq _ w hw, hmkUp_eq w hw,
      hmkL_eq w hw, hmkR_eq w hw, TrectVal, TraysVal, TvertVal, ThorLVal, ThorRVal, TupVal]
    have hpull_v : ∀ c : ℝ,
        cexp (π * I * (c : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) *
          (∫ u in Set.Ioi Y⁻¹, ((u : ℂ) ^ 4)⁻¹ * φ w (ofComplex (I * (u : ℂ))) *
            cexp (-π * ((‖y‖ ^ 2 : ℝ) : ℂ) / (u : ℂ))) =
          ∫ u in Set.Ioi Y⁻¹, ((u : ℂ) ^ 4)⁻¹ * φ w (ofComplex (I * (u : ℂ))) *
            cexp (π * I * ((c : ℂ) + I / (u : ℂ)) * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
      intro c; rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hYinv.trans hu).ne'
      have he : cexp (π * I * (c : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) *
          cexp (-π * ((‖y‖ ^ 2 : ℝ) : ℂ) / (u : ℂ)) =
          cexp (π * I * ((c : ℂ) + I / (u : ℂ)) * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1
        field_simp [huC]; ring_nf; rw [Complex.I_sq]; ring
      rw [← he]; ring
    have h0 : cexp (π * I * ((0 : ℝ) : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) = 1 := by simp
    have hm : cexp (π * I * ((-1 : ℝ) : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) =
        cexp (-π * I * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by congr 1; push_cast; ring
    have hp : cexp (π * I * ((1 : ℝ) : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) =
        cexp (π * I * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by congr 1; push_cast; ring
    rw [← hpull_v (-1), ← hpull_v 1, ← hpull_v 0, h0, hm, hp]; ring
  rw [hFw]
  have hlin : ∀ (f₁ f₂ : 𝓢(E8, ℂ)),
      iteratedFDeriv ℝ q (f₁ + f₂ : 𝓢(E8, ℂ)) x v =
        iteratedFDeriv ℝ q f₁ x v + iteratedFDeriv ℝ q f₂ x v := fun f₁ f₂ =>
    iteratedFDeriv_schwartz_add q f₁ f₂ x v
  have hsub_l : ∀ (f₁ f₂ : 𝓢(E8, ℂ)),
      iteratedFDeriv ℝ q (f₁ - f₂ : 𝓢(E8, ℂ)) x v =
        iteratedFDeriv ℝ q f₁ x v - iteratedFDeriv ℝ q f₂ x v := fun f₁ f₂ =>
    iteratedFDeriv_schwartz_sub q f₁ f₂ x v
  have hsmul_l : ∀ (a : ℂ) (f₁ : 𝓢(E8, ℂ)),
      iteratedFDeriv ℝ q (a • f₁ : 𝓢(E8, ℂ)) x v = a * iteratedFDeriv ℝ q f₁ x v := fun a f₁ =>
    iteratedFDeriv_schwartz_smul q a f₁ x v
  simp only [hlin, hsub_l, hsmul_l]

/-- Universal parametric holomorphy of `w ↦ iteratedFDeriv ℝ q (F w) x v` for a
`TrectDetourVertVal` family on `ball w₀ (2 * r)`. -/
private lemma differentiableAt_TrectDetourVert_deriv (s : Sector) {Y Ytop C r : ℝ}
    (hY : 0 < Y) (hYtop : Y⁻¹ < Ytop) (hC : 0 ≤ C) (hr : 0 < r)
    {w₀ : ℂ} {φ g3 : ℂ → ℍ → ℂ} {F : ℂ → 𝓢(E8, ℂ)}
    (hF_eq : ∀ w ∈ Metric.ball w₀ (2 * r), ∀ x : E8,
      F w x = TrectDetourVertVal s Y Ytop (φ w) (g3 w) (‖x‖ ^ 2))
    (hbot_meas : ∀ w ∈ Metric.ball w₀ (2 * r),
      AEStronglyMeasurable (fun x : ℝ => φ w (ofComplex ((x : ℂ) + (Y⁻¹ : ℂ) * I)))
        (volume.restrict (Set.Ioc (-1 / 3 : ℝ) 0)))
    (hbot_diff : ∀ x ∈ Set.Ioc (-1 / 3 : ℝ) 0,
      DifferentiableOn ℂ (fun w => φ w (ofComplex ((x : ℂ) + (Y⁻¹ : ℂ) * I)))
        (Metric.ball w₀ (2 * r)))
    (hbot_bd : ∀ w ∈ Metric.ball w₀ (2 * r), ∀ x ∈ Set.Ioc (-1 / 3 : ℝ) 0,
      ‖φ w (ofComplex ((x : ℂ) + (Y⁻¹ : ℂ) * I))‖ ≤ C)
    (hleft_meas : ∀ w ∈ Metric.ball w₀ (2 * r),
      AEStronglyMeasurable (fun y : ℝ => φ w (ofComplex ((-1 / 3 : ℂ) + (y : ℂ) * I)))
        (volume.restrict (Set.Ioc Y⁻¹ Ytop)))
    (hleft_diff : ∀ y ∈ Set.Ioc Y⁻¹ Ytop,
      DifferentiableOn ℂ (fun w => φ w (ofComplex ((-1 / 3 : ℂ) + (y : ℂ) * I)))
        (Metric.ball w₀ (2 * r)))
    (hleft_bd : ∀ w ∈ Metric.ball w₀ (2 * r), ∀ y ∈ Set.Ioc Y⁻¹ Ytop,
      ‖φ w (ofComplex ((-1 / 3 : ℂ) + (y : ℂ) * I))‖ ≤ C)
    (htop_meas : ∀ w ∈ Metric.ball w₀ (2 * r),
      AEStronglyMeasurable (fun x : ℝ => φ w (ofComplex ((x : ℂ) + (Ytop : ℂ) * I)))
        (volume.restrict (Set.Ioc (-1 / 3 : ℝ) 0)))
    (htop_diff : ∀ x ∈ Set.Ioc (-1 / 3 : ℝ) 0,
      DifferentiableOn ℂ (fun w => φ w (ofComplex ((x : ℂ) + (Ytop : ℂ) * I)))
        (Metric.ball w₀ (2 * r)))
    (htop_bd : ∀ w ∈ Metric.ball w₀ (2 * r), ∀ x ∈ Set.Ioc (-1 / 3 : ℝ) 0,
      ‖φ w (ofComplex ((x : ℂ) + (Ytop : ℂ) * I))‖ ≤ C)
    (hray_meas : ∀ w ∈ Metric.ball w₀ (2 * r),
      AEStronglyMeasurable (fun u : ℝ => φ w (ofComplex (I * (u : ℂ))))
        (volume.restrict (Set.Ioi (min Ytop Y))))
    (hray_diff : ∀ u ∈ Set.Ioi (min Ytop Y),
      DifferentiableOn ℂ (fun w => φ w (ofComplex (I * (u : ℂ)))) (Metric.ball w₀ (2 * r)))
    (hray_bd : ∀ w ∈ Metric.ball w₀ (2 * r), ∀ u ∈ Set.Ioi (min Ytop Y),
      ‖φ w (ofComplex (I * (u : ℂ)))‖ ≤ C * Real.exp (-π * u))
    (hg3_meas : ∀ w ∈ Metric.ball w₀ (2 * r),
      AEStronglyMeasurable (fun x : ℝ => g3 w (ofComplex ((x : ℂ) + (Y : ℂ) * I)))
        (volume.restrict (Set.Icc (-1) 1)))
    (hg3_diff : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      DifferentiableOn ℂ (fun w => g3 w (ofComplex ((x : ℂ) + (Y : ℂ) * I)))
        (Metric.ball w₀ (2 * r)))
    (hg3_bd : ∀ w ∈ Metric.ball w₀ (2 * r), ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖g3 w (ofComplex ((x : ℂ) + (Y : ℂ) * I))‖ ≤ C)
    (q : ℕ) (x : E8) (v : Fin q → E8) :
    DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (F w) x v) w₀ := by
  classical
  have hYinv : 0 < Y⁻¹ := inv_pos.mpr hY
  have hYtop0 : 0 < Ytop := hYinv.trans hYtop
  have hsign1 : ‖s.sign‖ = 1 := by cases s <;> simp [Sector.sign]
  have hsub_top : Set.Ioi Ytop ⊆ Set.Ioi (min Ytop Y) := Set.Ioi_subset_Ioi (min_le_left _ _)
  have hsub_Y : Set.Ioi Y ⊆ Set.Ioi (min Ytop Y) := Set.Ioi_subset_Ioi (min_le_right _ _)
  let lam_v : ℝ := Y⁻¹ / ((1 / 3 : ℝ) ^ 2 + Ytop ^ 2)
  have hlam_v : 0 < lam_v := by positivity
  -- Helper building a holomorphic detoured vertical piece for shift `c`
  have hpiece_V : ∀ c : ℝ, ∃ FV : ℂ → 𝓢(E8, ℂ),
      (∀ w ∈ Metric.ball w₀ (2 * r), ∀ y : E8,
        FV w y = cexp (π * I * (c : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) *
          TvertDetourVal s Y Ytop (φ w) (‖y‖ ^ 2)) ∧
      DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (FV w) x v) w₀ := by
    intro c
    let mkB : ℂ → 𝓢(E8, ℂ) := fun w =>
      if hw : w ∈ Metric.ball w₀ (2 * r) then
        (exists_schwartzMap_seg (a := -1 / 3) (b := 0) (lam := lam_v) (Mγ := |c| + Y)
          (C := Y ^ 4 * C) (by norm_num) hlam_v (by positivity)
          (w := fun t : ℝ => -s.sign * (((t : ℂ) + (Y⁻¹ : ℂ) * I) ^ 4)⁻¹ *
            φ w (ofComplex ((t : ℂ) + (Y⁻¹ : ℂ) * I)))
          (γ := fun t : ℝ => (c : ℂ) - ((t : ℂ) + (Y⁻¹ : ℂ) * I)⁻¹)
          (by
            refine (continuous_const.mul (Continuous.inv₀
              ((Complex.continuous_ofReal.add continuous_const).pow 4) fun t => pow_ne_zero 4 ?_))
              |>.aestronglyMeasurable.mul (hbot_meas w hw)
            intro h; have := congrArg Complex.im h; simp at this; linarith)
          (fun t ht => by
            have hp := inv_detour_props hY Ytop c ((t : ℂ) + (Y⁻¹ : ℂ) * I)
              (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
              (by simp) (by simp; exact hYtop.le)
            rw [norm_mul, norm_mul, norm_neg, hsign1, one_mul]
            exact mul_le_mul hp.2.2 (hbot_bd w hw t ht) (norm_nonneg _) (by positivity))
          (by
            refine (continuous_const.sub (Continuous.inv₀
              (Complex.continuous_ofReal.add continuous_const) fun t => ?_)).aestronglyMeasurable
            intro h; have := congrArg Complex.im h; simp at this; linarith)
          (fun t ht => (inv_detour_props hY Ytop c ((t : ℂ) + (Y⁻¹ : ℂ) * I)
            (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
            (by simp) (by simp; exact hYtop.le)).1)
          (fun t ht => (inv_detour_props hY Ytop c ((t : ℂ) + (Y⁻¹ : ℂ) * I)
            (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
            (by simp) (by simp; exact hYtop.le)).2.1)).choose
      else 0
    have hmkB_eq : ∀ w (hw : w ∈ Metric.ball w₀ (2 * r)) (y : E8), mkB w y =
        ∫ t in (-1 / 3 : ℝ)..0, (-s.sign * (((t : ℂ) + (Y⁻¹ : ℂ) * I) ^ 4)⁻¹ *
          φ w (ofComplex ((t : ℂ) + (Y⁻¹ : ℂ) * I))) *
          cexp (π * I * ((c : ℂ) - ((t : ℂ) + (Y⁻¹ : ℂ) * I)⁻¹) * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
      intro w hw y; simp only [mkB, hw, ↓reduceDIte]
      exact (exists_schwartzMap_seg (a := -1 / 3) (b := 0) (lam := lam_v) (Mγ := |c| + Y)
        (C := Y ^ 4 * C) (by norm_num) hlam_v (by positivity)
        (w := fun t : ℝ => -s.sign * (((t : ℂ) + (Y⁻¹ : ℂ) * I) ^ 4)⁻¹ *
          φ w (ofComplex ((t : ℂ) + (Y⁻¹ : ℂ) * I)))
        (γ := fun t : ℝ => (c : ℂ) - ((t : ℂ) + (Y⁻¹ : ℂ) * I)⁻¹)
        (by
          refine (continuous_const.mul (Continuous.inv₀
            ((Complex.continuous_ofReal.add continuous_const).pow 4) fun t => pow_ne_zero 4 ?_))
            |>.aestronglyMeasurable.mul (hbot_meas w hw)
          intro h; have := congrArg Complex.im h; simp at this; linarith)
        (fun t ht => by
          have hp := inv_detour_props hY Ytop c ((t : ℂ) + (Y⁻¹ : ℂ) * I)
            (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
            (by simp) (by simp; exact hYtop.le)
          rw [norm_mul, norm_mul, norm_neg, hsign1, one_mul]
          exact mul_le_mul hp.2.2 (hbot_bd w hw t ht) (norm_nonneg _) (by positivity))
        (by
          refine (continuous_const.sub (Continuous.inv₀
            (Complex.continuous_ofReal.add continuous_const) fun t => ?_)).aestronglyMeasurable
          intro h; have := congrArg Complex.im h; simp at this; linarith)
        (fun t ht => (inv_detour_props hY Ytop c ((t : ℂ) + (Y⁻¹ : ℂ) * I)
          (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
          (by simp) (by simp; exact hYtop.le)).1)
        (fun t ht => (inv_detour_props hY Ytop c ((t : ℂ) + (Y⁻¹ : ℂ) * I)
          (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
          (by simp) (by simp; exact hYtop.le)).2.1)).choose_spec.1 y
    let mkLf : ℂ → 𝓢(E8, ℂ) := fun w =>
      if hw : w ∈ Metric.ball w₀ (2 * r) then
        (exists_schwartzMap_seg (a := Y⁻¹) (b := Ytop) (lam := lam_v) (Mγ := |c| + Y)
          (C := Y ^ 4 * C) hYtop.le hlam_v (by positivity)
          (w := fun t : ℝ => -s.sign * (((-1 / 3 : ℂ) + (t : ℂ) * I) ^ 4)⁻¹ *
            φ w (ofComplex ((-1 / 3 : ℂ) + (t : ℂ) * I)))
          (γ := fun t : ℝ => (c : ℂ) - ((-1 / 3 : ℂ) + (t : ℂ) * I)⁻¹)
          (by
            refine (continuous_const.mul (Continuous.inv₀
              ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).pow 4)
              fun t => pow_ne_zero 4 ?_)).aestronglyMeasurable.mul (hleft_meas w hw)
            intro h; have := congrArg Complex.re h; norm_num at this)
          (fun t ht => by
            have hp := inv_detour_props hY Ytop c ((-1 / 3 : ℂ) + (t : ℂ) * I)
              (by simp; norm_num) (by simp; exact ht.1.le) (by simp; exact ht.2)
            rw [norm_mul, norm_mul, norm_neg, hsign1, one_mul]
            exact mul_le_mul hp.2.2 (hleft_bd w hw t ht) (norm_nonneg _) (by positivity))
          (by
            refine (continuous_const.sub (Continuous.inv₀
              (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun t => ?_))
              |>.aestronglyMeasurable
            intro h; have := congrArg Complex.re h; norm_num at this)
          (fun t ht => (inv_detour_props hY Ytop c ((-1 / 3 : ℂ) + (t : ℂ) * I)
            (by simp; norm_num) (by simp; exact ht.1.le) (by simp; exact ht.2)).1)
          (fun t ht => (inv_detour_props hY Ytop c ((-1 / 3 : ℂ) + (t : ℂ) * I)
            (by simp; norm_num) (by simp; exact ht.1.le) (by simp; exact ht.2)).2.1)).choose
      else 0
    have hmkLf_eq : ∀ w (hw : w ∈ Metric.ball w₀ (2 * r)) (y : E8), mkLf w y =
        ∫ t in Y⁻¹..Ytop, (-s.sign * (((-1 / 3 : ℂ) + (t : ℂ) * I) ^ 4)⁻¹ *
          φ w (ofComplex ((-1 / 3 : ℂ) + (t : ℂ) * I))) *
          cexp (π * I * ((c : ℂ) - ((-1 / 3 : ℂ) + (t : ℂ) * I)⁻¹) * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
      intro w hw y; simp only [mkLf, hw, ↓reduceDIte]
      exact (exists_schwartzMap_seg (a := Y⁻¹) (b := Ytop) (lam := lam_v) (Mγ := |c| + Y)
        (C := Y ^ 4 * C) hYtop.le hlam_v (by positivity)
        (w := fun t : ℝ => -s.sign * (((-1 / 3 : ℂ) + (t : ℂ) * I) ^ 4)⁻¹ *
          φ w (ofComplex ((-1 / 3 : ℂ) + (t : ℂ) * I)))
        (γ := fun t : ℝ => (c : ℂ) - ((-1 / 3 : ℂ) + (t : ℂ) * I)⁻¹)
        (by
          refine (continuous_const.mul (Continuous.inv₀
            ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).pow 4)
            fun t => pow_ne_zero 4 ?_)).aestronglyMeasurable.mul (hleft_meas w hw)
          intro h; have := congrArg Complex.re h; norm_num at this)
        (fun t ht => by
          have hp := inv_detour_props hY Ytop c ((-1 / 3 : ℂ) + (t : ℂ) * I)
            (by simp; norm_num) (by simp; exact ht.1.le) (by simp; exact ht.2)
          rw [norm_mul, norm_mul, norm_neg, hsign1, one_mul]
          exact mul_le_mul hp.2.2 (hleft_bd w hw t ht) (norm_nonneg _) (by positivity))
        (by
          refine (continuous_const.sub (Continuous.inv₀
            (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun t => ?_))
            |>.aestronglyMeasurable
          intro h; have := congrArg Complex.re h; norm_num at this)
        (fun t ht => (inv_detour_props hY Ytop c ((-1 / 3 : ℂ) + (t : ℂ) * I)
          (by simp; norm_num) (by simp; exact ht.1.le) (by simp; exact ht.2)).1)
        (fun t ht => (inv_detour_props hY Ytop c ((-1 / 3 : ℂ) + (t : ℂ) * I)
          (by simp; norm_num) (by simp; exact ht.1.le) (by simp; exact ht.2)).2.1)).choose_spec.1 y
    let mkT : ℂ → 𝓢(E8, ℂ) := fun w =>
      if hw : w ∈ Metric.ball w₀ (2 * r) then
        (exists_schwartzMap_seg (a := -1 / 3) (b := 0) (lam := lam_v) (Mγ := |c| + Y)
          (C := Y ^ 4 * C) (by norm_num) hlam_v (by positivity)
          (w := fun t : ℝ => -s.sign * (((t : ℂ) + (Ytop : ℂ) * I) ^ 4)⁻¹ *
            φ w (ofComplex ((t : ℂ) + (Ytop : ℂ) * I)))
          (γ := fun t : ℝ => (c : ℂ) - ((t : ℂ) + (Ytop : ℂ) * I)⁻¹)
          (by
            refine (continuous_const.mul (Continuous.inv₀
              ((Complex.continuous_ofReal.add continuous_const).pow 4) fun t => pow_ne_zero 4 ?_))
              |>.aestronglyMeasurable.mul (htop_meas w hw)
            intro h; have := congrArg Complex.im h; simp at this; linarith)
          (fun t ht => by
            have hp := inv_detour_props hY Ytop c ((t : ℂ) + (Ytop : ℂ) * I)
              (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
              (by simp; exact hYtop.le) (by simp)
            rw [norm_mul, norm_mul, norm_neg, hsign1, one_mul]
            exact mul_le_mul hp.2.2 (htop_bd w hw t ht) (norm_nonneg _) (by positivity))
          (by
            refine (continuous_const.sub (Continuous.inv₀
              (Complex.continuous_ofReal.add continuous_const) fun t => ?_)).aestronglyMeasurable
            intro h; have := congrArg Complex.im h; simp at this; linarith)
          (fun t ht => (inv_detour_props hY Ytop c ((t : ℂ) + (Ytop : ℂ) * I)
            (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
            (by simp; exact hYtop.le) (by simp)).1)
          (fun t ht => (inv_detour_props hY Ytop c ((t : ℂ) + (Ytop : ℂ) * I)
            (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
            (by simp; exact hYtop.le) (by simp)).2.1)).choose
      else 0
    have hmkT_eq : ∀ w (hw : w ∈ Metric.ball w₀ (2 * r)) (y : E8), mkT w y =
        ∫ t in (-1 / 3 : ℝ)..0, (-s.sign * (((t : ℂ) + (Ytop : ℂ) * I) ^ 4)⁻¹ *
          φ w (ofComplex ((t : ℂ) + (Ytop : ℂ) * I))) *
          cexp (π * I * ((c : ℂ) - ((t : ℂ) + (Ytop : ℂ) * I)⁻¹) * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
      intro w hw y; simp only [mkT, hw, ↓reduceDIte]
      exact (exists_schwartzMap_seg (a := -1 / 3) (b := 0) (lam := lam_v) (Mγ := |c| + Y)
        (C := Y ^ 4 * C) (by norm_num) hlam_v (by positivity)
        (w := fun t : ℝ => -s.sign * (((t : ℂ) + (Ytop : ℂ) * I) ^ 4)⁻¹ *
          φ w (ofComplex ((t : ℂ) + (Ytop : ℂ) * I)))
        (γ := fun t : ℝ => (c : ℂ) - ((t : ℂ) + (Ytop : ℂ) * I)⁻¹)
        (by
          refine (continuous_const.mul (Continuous.inv₀
            ((Complex.continuous_ofReal.add continuous_const).pow 4) fun t => pow_ne_zero 4 ?_))
            |>.aestronglyMeasurable.mul (htop_meas w hw)
          intro h; have := congrArg Complex.im h; simp at this; linarith)
        (fun t ht => by
          have hp := inv_detour_props hY Ytop c ((t : ℂ) + (Ytop : ℂ) * I)
            (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
            (by simp; exact hYtop.le) (by simp)
          rw [norm_mul, norm_mul, norm_neg, hsign1, one_mul]
          exact mul_le_mul hp.2.2 (htop_bd w hw t ht) (norm_nonneg _) (by positivity))
        (by
          refine (continuous_const.sub (Continuous.inv₀
            (Complex.continuous_ofReal.add continuous_const) fun t => ?_)).aestronglyMeasurable
          intro h; have := congrArg Complex.im h; simp at this; linarith)
        (fun t ht => (inv_detour_props hY Ytop c ((t : ℂ) + (Ytop : ℂ) * I)
          (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
          (by simp; exact hYtop.le) (by simp)).1)
        (fun t ht => (inv_detour_props hY Ytop c ((t : ℂ) + (Ytop : ℂ) * I)
          (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
          (by simp; exact hYtop.le) (by simp)).2.1)).choose_spec.1 y
    let mkRay : ℂ → 𝓢(E8, ℂ) := fun w =>
      if hw : w ∈ Metric.ball w₀ (2 * r) then
        (exists_schwartzMap_vertPiece hYtop0 hC c ((hray_meas w hw).mono_set hsub_top)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
              exact hray_bd w hw u (hsub_top hu))).choose
      else 0
    have hmkRay_eq : ∀ w (hw : w ∈ Metric.ball w₀ (2 * r)) (y : E8), mkRay w y =
        ∫ u in Set.Ioi Ytop, ((u : ℂ) ^ 4)⁻¹ * φ w (ofComplex (I * (u : ℂ))) *
          cexp (π * I * ((c : ℂ) + I / (u : ℂ)) * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
      intro w hw y; simp only [mkRay, hw, ↓reduceDIte]
      exact (exists_schwartzMap_vertPiece hYtop0 hC c ((hray_meas w hw).mono_set hsub_top)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
            exact hray_bd w hw u (hsub_top hu))).choose_spec.1 y
    have hdB : DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (mkB w) x v) w₀ :=
      differentiableAt_seg_deriv (a := -1 / 3) (b := 0) (lam := lam_v) (Mγ := |c| + Y)
        (C := Y ^ 4 * C) (by norm_num) hlam_v (by positivity) hr hmkB_eq
        (fun w hw => by
          refine (continuous_const.mul (Continuous.inv₀
            ((Complex.continuous_ofReal.add continuous_const).pow 4) fun t => pow_ne_zero 4 ?_))
            |>.aestronglyMeasurable.mul (hbot_meas w hw)
          intro h; have := congrArg Complex.im h; simp at this; linarith)
        (fun t ht => (differentiableOn_const _).mul (hbot_diff t ht))
        (fun w hw t ht => by
          have hp := inv_detour_props hY Ytop c ((t : ℂ) + (Y⁻¹ : ℂ) * I)
            (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
            (by simp) (by simp; exact hYtop.le)
          rw [norm_mul, norm_mul, norm_neg, hsign1, one_mul]
          exact mul_le_mul hp.2.2 (hbot_bd w hw t ht) (norm_nonneg _) (by positivity))
        (by
          refine (continuous_const.sub (Continuous.inv₀
            (Complex.continuous_ofReal.add continuous_const) fun t => ?_)).aestronglyMeasurable
          intro h; have := congrArg Complex.im h; simp at this; linarith)
        (fun t ht => (inv_detour_props hY Ytop c ((t : ℂ) + (Y⁻¹ : ℂ) * I)
          (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
          (by simp) (by simp; exact hYtop.le)).1)
        (fun t ht => (inv_detour_props hY Ytop c ((t : ℂ) + (Y⁻¹ : ℂ) * I)
          (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
          (by simp) (by simp; exact hYtop.le)).2.1) q x v
    have hdLf : DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (mkLf w) x v) w₀ :=
      differentiableAt_seg_deriv (a := Y⁻¹) (b := Ytop) (lam := lam_v) (Mγ := |c| + Y)
        (C := Y ^ 4 * C) hYtop.le hlam_v (by positivity) hr hmkLf_eq
        (fun w hw => by
          refine (continuous_const.mul (Continuous.inv₀
            ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).pow 4)
            fun t => pow_ne_zero 4 ?_)).aestronglyMeasurable.mul (hleft_meas w hw)
          intro h; have := congrArg Complex.re h; norm_num at this)
        (fun t ht => (differentiableOn_const _).mul (hleft_diff t ht))
        (fun w hw t ht => by
          have hp := inv_detour_props hY Ytop c ((-1 / 3 : ℂ) + (t : ℂ) * I)
            (by simp; norm_num) (by simp; exact ht.1.le) (by simp; exact ht.2)
          rw [norm_mul, norm_mul, norm_neg, hsign1, one_mul]
          exact mul_le_mul hp.2.2 (hleft_bd w hw t ht) (norm_nonneg _) (by positivity))
        (by
          refine (continuous_const.sub (Continuous.inv₀
            (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun t => ?_))
            |>.aestronglyMeasurable
          intro h; have := congrArg Complex.re h; norm_num at this)
        (fun t ht => (inv_detour_props hY Ytop c ((-1 / 3 : ℂ) + (t : ℂ) * I)
          (by simp; norm_num) (by simp; exact ht.1.le) (by simp; exact ht.2)).1)
        (fun t ht => (inv_detour_props hY Ytop c ((-1 / 3 : ℂ) + (t : ℂ) * I)
          (by simp; norm_num) (by simp; exact ht.1.le) (by simp; exact ht.2)).2.1) q x v
    have hdT : DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (mkT w) x v) w₀ :=
      differentiableAt_seg_deriv (a := -1 / 3) (b := 0) (lam := lam_v) (Mγ := |c| + Y)
        (C := Y ^ 4 * C) (by norm_num) hlam_v (by positivity) hr hmkT_eq
        (fun w hw => by
          refine (continuous_const.mul (Continuous.inv₀
            ((Complex.continuous_ofReal.add continuous_const).pow 4) fun t => pow_ne_zero 4 ?_))
            |>.aestronglyMeasurable.mul (htop_meas w hw)
          intro h; have := congrArg Complex.im h; simp at this; linarith)
        (fun t ht => (differentiableOn_const _).mul (htop_diff t ht))
        (fun w hw t ht => by
          have hp := inv_detour_props hY Ytop c ((t : ℂ) + (Ytop : ℂ) * I)
            (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
            (by simp; exact hYtop.le) (by simp)
          rw [norm_mul, norm_mul, norm_neg, hsign1, one_mul]
          exact mul_le_mul hp.2.2 (htop_bd w hw t ht) (norm_nonneg _) (by positivity))
        (by
          refine (continuous_const.sub (Continuous.inv₀
            (Complex.continuous_ofReal.add continuous_const) fun t => ?_)).aestronglyMeasurable
          intro h; have := congrArg Complex.im h; simp at this; linarith)
        (fun t ht => (inv_detour_props hY Ytop c ((t : ℂ) + (Ytop : ℂ) * I)
          (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
          (by simp; exact hYtop.le) (by simp)).1)
        (fun t ht => (inv_detour_props hY Ytop c ((t : ℂ) + (Ytop : ℂ) * I)
          (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
          (by simp; exact hYtop.le) (by simp)).2.1) q x v
    have hdRay : DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (mkRay w) x v) w₀ :=
      differentiableAt_vertPiece_deriv hYtop0 hC hr c hmkRay_eq
        (fun w hw => (hray_meas w hw).mono_set hsub_top)
        (fun u hu => hray_diff u (hsub_top hu))
        (fun w hw u hu => hray_bd w hw u (hsub_top hu)) q x v
    let FV : ℂ → 𝓢(E8, ℂ) := fun w => -mkB w + (I : ℂ) • mkLf w + mkT w + (-s.sign * I) • mkRay w
    refine ⟨FV, fun w hw y => ?_, ?_⟩
    · simp only [FV, add_apply, neg_apply, smul_apply, smul_eq_mul, hmkB_eq w hw, hmkLf_eq w hw,
        hmkT_eq w hw, hmkRay_eq w hw, TvertDetourVal]
      have hpull : ∀ (a b : ℝ) (g γ : ℝ → ℂ),
          cexp (π * I * (c : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) *
            (∫ t in a..b, g t * cexp (π * I * γ t * ((‖y‖ ^ 2 : ℝ) : ℂ))) =
            ∫ t in a..b, g t * cexp (π * I * ((c : ℂ) + γ t) * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
        intro a b g γ; rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ => ?_
        have he : cexp (π * I * (c : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) *
            cexp (π * I * γ t * ((‖y‖ ^ 2 : ℝ) : ℂ)) =
            cexp (π * I * ((c : ℂ) + γ t) * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; ring
        rw [← he]; ring
      have hpull_r : cexp (π * I * (c : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) *
          (∫ u in Set.Ioi Ytop, ((u : ℂ) ^ 4)⁻¹ * φ w (ofComplex (I * (u : ℂ))) *
            cexp (-π * ((‖y‖ ^ 2 : ℝ) : ℂ) / (u : ℂ))) =
          ∫ u in Set.Ioi Ytop, ((u : ℂ) ^ 4)⁻¹ * φ w (ofComplex (I * (u : ℂ))) *
            cexp (π * I * ((c : ℂ) + I / (u : ℂ)) * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hYtop0.trans hu).ne'
        have he : cexp (π * I * (c : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) *
            cexp (-π * ((‖y‖ ^ 2 : ℝ) : ℂ) / (u : ℂ)) =
            cexp (π * I * ((c : ℂ) + I / (u : ℂ)) * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1
          field_simp [huC]; ring_nf; rw [Complex.I_sq]; ring
        rw [← he]; ring
      have hb := hpull (-1 / 3) 0
        (fun t => -s.sign * (((t : ℂ) + (Y⁻¹ : ℂ) * I) ^ 4)⁻¹ *
          φ w (ofComplex ((t : ℂ) + (Y⁻¹ : ℂ) * I)))
        (fun t => -((t : ℂ) + (Y⁻¹ : ℂ) * I)⁻¹)
      have hl := hpull Y⁻¹ Ytop
        (fun t => -s.sign * (((-1 / 3 : ℂ) + (t : ℂ) * I) ^ 4)⁻¹ *
          φ w (ofComplex ((-1 / 3 : ℂ) + (t : ℂ) * I)))
        (fun t => -((-1 / 3 : ℂ) + (t : ℂ) * I)⁻¹)
      have ht := hpull (-1 / 3) 0
        (fun t => -s.sign * (((t : ℂ) + (Ytop : ℂ) * I) ^ 4)⁻¹ *
          φ w (ofComplex ((t : ℂ) + (Ytop : ℂ) * I)))
        (fun t => -((t : ℂ) + (Ytop : ℂ) * I)⁻¹)
      simp only [← sub_eq_add_neg] at hb hl ht
      rw [mul_add, mul_add, mul_add, mul_neg, hb, mul_left_comm _ I, hl, ht,
        mul_left_comm _ (-s.sign * I), hpull_r]
    · have hlin : ∀ (f₁ f₂ : 𝓢(E8, ℂ)),
          iteratedFDeriv ℝ q (f₁ + f₂ : 𝓢(E8, ℂ)) x v =
            iteratedFDeriv ℝ q f₁ x v + iteratedFDeriv ℝ q f₂ x v := fun f₁ f₂ =>
        iteratedFDeriv_schwartz_add q f₁ f₂ x v
      have hneg_l : ∀ (f₁ : 𝓢(E8, ℂ)),
          iteratedFDeriv ℝ q (-f₁ : 𝓢(E8, ℂ)) x v = -iteratedFDeriv ℝ q f₁ x v := fun f₁ =>
        iteratedFDeriv_schwartz_neg q f₁ x v
      have hsmul_l : ∀ (a : ℂ) (f₁ : 𝓢(E8, ℂ)),
          iteratedFDeriv ℝ q (a • f₁ : 𝓢(E8, ℂ)) x v = a * iteratedFDeriv ℝ q f₁ x v := fun a f₁ =>
        iteratedFDeriv_schwartz_smul q a f₁ x v
      have heq : (fun w => iteratedFDeriv ℝ q (FV w) x v) = fun w =>
          -iteratedFDeriv ℝ q (mkB w) x v + I * iteratedFDeriv ℝ q (mkLf w) x v +
            iteratedFDeriv ℝ q (mkT w) x v + (-s.sign * I) * iteratedFDeriv ℝ q (mkRay w) x v := by
        ext w; simp only [FV, hlin, hneg_l, hsmul_l]
      rw [heq]
      exact (((hdB.neg.add ((differentiableAt_const _).mul hdLf)).add hdT).add
        ((differentiableAt_const _).mul hdRay))
  obtain ⟨FVm, hFVm_eq, hdVm⟩ := hpiece_V (-1)
  obtain ⟨FVp, hFVp_eq, hdVp⟩ := hpiece_V 1
  obtain ⟨FV0, hFV0_eq, hdV0⟩ := hpiece_V 0
  -- Upper ray and horizontal segments
  let mkUp : ℂ → 𝓢(E8, ℂ) := fun w =>
    if hw : w ∈ Metric.ball w₀ (2 * r) then
      (exists_schwartzMap_upPiece hY hC ((hray_meas w hw).mono_set hsub_Y)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            exact hray_bd w hw t (hsub_Y ht))).choose
    else 0
  have hmkUp_eq : ∀ w (hw : w ∈ Metric.ball w₀ (2 * r)) (y : E8),
      mkUp w y = ∫ t in Set.Ioi Y, φ w (ofComplex (I * (t : ℂ))) *
        cexp (-π * (t : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
    intro w hw y; simp only [mkUp, hw, ↓reduceDIte]
    exact (exists_schwartzMap_upPiece hY hC ((hray_meas w hw).mono_set hsub_Y)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact hray_bd w hw t (hsub_Y ht))).choose_spec.1 y
  have hmeasL : ∀ w ∈ Metric.ball w₀ (2 * r),
      AEStronglyMeasurable (fun t : ℝ => g3 w (ofComplex (((t + 1 : ℝ) : ℂ) + (Y : ℂ) * I)))
        (volume.restrict (Set.Ioc (-1) 0)) := fun w hw =>
    (hg3_meas w hw).comp_quasiMeasurePreserving qmp_add_one_Ioc_Icc
  have hmeasR : ∀ w ∈ Metric.ball w₀ (2 * r),
      AEStronglyMeasurable (fun t : ℝ => g3 w (ofComplex (((t - 1 : ℝ) : ℂ) + (Y : ℂ) * I)))
        (volume.restrict (Set.Ioc 0 1)) := fun w hw =>
    (hg3_meas w hw).comp_quasiMeasurePreserving qmp_sub_one_Ioc_Icc
  let mkL : ℂ → 𝓢(E8, ℂ) := fun w =>
    if hw : w ∈ Metric.ball w₀ (2 * r) then
      (exists_schwartzMap_seg (γ := fun t : ℝ => (t : ℂ) + (Y : ℂ) * I)
          (a := -1) (b := 0) (lam := Y) (Mγ := 1 + Y) (C := C)
        (by norm_num) hY hC (hmeasL w hw)
        (fun t ht => hg3_bd w hw (t + 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
        (fun _ _ => by simp)
        (fun t ht => by
          calc ‖(t : ℂ) + (Y : ℂ) * I‖ ≤ ‖(t : ℂ)‖ + ‖(Y : ℂ) * I‖ := norm_add_le _ _
            _ = |t| + Y := by simp [Complex.norm_real, Real.norm_of_nonneg hY.le]
            _ ≤ 1 + Y := by
                have : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
                linarith)).choose
    else 0
  have hmkL_eq : ∀ w (hw : w ∈ Metric.ball w₀ (2 * r)) (y : E8),
      mkL w y = ∫ t in (-1 : ℝ)..0, g3 w (ofComplex (((t + 1 : ℝ) : ℂ) + (Y : ℂ) * I)) *
        cexp (π * I * ((t : ℂ) + (Y : ℂ) * I) * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
    intro w hw y; simp only [mkL, hw, ↓reduceDIte]
    exact (exists_schwartzMap_seg (γ := fun t : ℝ => (t : ℂ) + (Y : ℂ) * I)
        (a := -1) (b := 0) (lam := Y) (Mγ := 1 + Y) (C := C)
      (by norm_num) hY hC (hmeasL w hw)
      (fun t ht => hg3_bd w hw (t + 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
      (fun _ _ => by simp)
      (fun t ht => by
        calc ‖(t : ℂ) + (Y : ℂ) * I‖ ≤ ‖(t : ℂ)‖ + ‖(Y : ℂ) * I‖ := norm_add_le _ _
          _ = |t| + Y := by simp [Complex.norm_real, Real.norm_of_nonneg hY.le]
          _ ≤ 1 + Y := by
              have : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
              linarith)).choose_spec.1 y
  let mkR : ℂ → 𝓢(E8, ℂ) := fun w =>
    if hw : w ∈ Metric.ball w₀ (2 * r) then
      (exists_schwartzMap_seg (γ := fun t : ℝ => (t : ℂ) + (Y : ℂ) * I)
          (a := 0) (b := 1) (lam := Y) (Mγ := 1 + Y) (C := C)
        (by norm_num) hY hC (hmeasR w hw)
        (fun t ht => hg3_bd w hw (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
        (fun _ _ => by simp)
        (fun t ht => by
          calc ‖(t : ℂ) + (Y : ℂ) * I‖ ≤ ‖(t : ℂ)‖ + ‖(Y : ℂ) * I‖ := norm_add_le _ _
            _ = |t| + Y := by simp [Complex.norm_real, Real.norm_of_nonneg hY.le]
            _ ≤ 1 + Y := by
                have : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
                linarith)).choose
    else 0
  have hmkR_eq : ∀ w (hw : w ∈ Metric.ball w₀ (2 * r)) (y : E8),
      mkR w y = ∫ t in (0 : ℝ)..1, g3 w (ofComplex (((t - 1 : ℝ) : ℂ) + (Y : ℂ) * I)) *
        cexp (π * I * ((t : ℂ) + (Y : ℂ) * I) * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
    intro w hw y; simp only [mkR, hw, ↓reduceDIte]
    exact (exists_schwartzMap_seg (γ := fun t : ℝ => (t : ℂ) + (Y : ℂ) * I)
        (a := 0) (b := 1) (lam := Y) (Mγ := 1 + Y) (C := C)
      (by norm_num) hY hC (hmeasR w hw)
      (fun t ht => hg3_bd w hw (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
      (fun _ _ => by simp)
      (fun t ht => by
        calc ‖(t : ℂ) + (Y : ℂ) * I‖ ≤ ‖(t : ℂ)‖ + ‖(Y : ℂ) * I‖ := norm_add_le _ _
          _ = |t| + Y := by simp [Complex.norm_real, Real.norm_of_nonneg hY.le]
          _ ≤ 1 + Y := by
              have : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
              linarith)).choose_spec.1 y
  have hdUp : DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (mkUp w) x v) w₀ :=
    differentiableAt_upPiece_deriv hY hC hr hmkUp_eq
      (fun w hw => (hray_meas w hw).mono_set hsub_Y)
      (fun t ht => hray_diff t (hsub_Y ht))
      (fun w hw t ht => hray_bd w hw t (hsub_Y ht)) q x v
  have hdL : DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (mkL w) x v) w₀ :=
    differentiableAt_seg_deriv (a := -1) (b := 0) (lam := Y) (Mγ := 1 + Y)
      (by norm_num) hY hC hr hmkL_eq hmeasL
      (fun t ht => hg3_diff (t + 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (fun w hw t ht => hg3_bd w hw (t + 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
      (fun _ _ => by simp)
      (fun t ht => by
        calc ‖(t : ℂ) + (Y : ℂ) * I‖ ≤ ‖(t : ℂ)‖ + ‖(Y : ℂ) * I‖ := norm_add_le _ _
          _ = |t| + Y := by simp [Complex.norm_real, Real.norm_of_nonneg hY.le]
          _ ≤ 1 + Y := by
              have : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩; linarith)
      q x v
  have hdR : DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (mkR w) x v) w₀ :=
    differentiableAt_seg_deriv (a := 0) (b := 1) (lam := Y) (Mγ := 1 + Y)
      (by norm_num) hY hC hr hmkR_eq hmeasR
      (fun t ht => hg3_diff (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (fun w hw t ht => hg3_bd w hw (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
      (fun _ _ => by simp)
      (fun t ht => by
        calc ‖(t : ℂ) + (Y : ℂ) * I‖ ≤ ‖(t : ℂ)‖ + ‖(Y : ℂ) * I‖ := norm_add_le _ _
          _ = |t| + Y := by simp [Complex.norm_real, Real.norm_of_nonneg hY.le]
          _ ≤ 1 + Y := by
              have : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩; linarith)
      q x v
  have hcomb : DifferentiableAt ℂ (fun w =>
      (1 / 2 : ℂ) * (iteratedFDeriv ℝ q (FVm w) x v + iteratedFDeriv ℝ q (FVp w) x v -
        2 * iteratedFDeriv ℝ q (FV0 w) x v + iteratedFDeriv ℝ q (mkL w) x v -
        iteratedFDeriv ℝ q (mkR w) x v +
        (2 * I : ℂ) * iteratedFDeriv ℝ q (mkUp w) x v)) w₀ :=
    (differentiableAt_const _).mul
      (((((hdVm.add hdVp).sub ((differentiableAt_const _).mul hdV0)).add hdL).sub hdR).add
        ((differentiableAt_const _).mul hdUp))
  refine hcomb.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds w₀ (by linarith : 0 < 2 * r)] with w hw
  have hFw : F w = (1 / 2 : ℂ) •
      (FVm w + FVp w - (2 : ℂ) • FV0 w + mkL w - mkR w + (2 * I : ℂ) • mkUp w) := by
    ext y
    rw [hF_eq w hw y]
    simp only [smul_apply, add_apply, sub_apply, smul_eq_mul, hFVm_eq w hw, hFVp_eq w hw,
      hFV0_eq w hw, hmkL_eq w hw, hmkR_eq w hw, hmkUp_eq w hw, TrectDetourVertVal,
      ThorLVal, ThorRVal, TupVal]
    have h0 : cexp (π * I * ((0 : ℝ) : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) = 1 := by simp
    have hm : cexp (π * I * ((-1 : ℝ) : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) =
        cexp (-π * I * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by congr 1; push_cast; ring
    have hp : cexp (π * I * ((1 : ℝ) : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) =
        cexp (π * I * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by congr 1; push_cast; ring
    rw [h0, hm, hp]; ring
  rw [hFw]
  have hlin : ∀ (f₁ f₂ : 𝓢(E8, ℂ)),
      iteratedFDeriv ℝ q (f₁ + f₂ : 𝓢(E8, ℂ)) x v =
        iteratedFDeriv ℝ q f₁ x v + iteratedFDeriv ℝ q f₂ x v := fun f₁ f₂ =>
    iteratedFDeriv_schwartz_add q f₁ f₂ x v
  have hsub_l : ∀ (f₁ f₂ : 𝓢(E8, ℂ)),
      iteratedFDeriv ℝ q (f₁ - f₂ : 𝓢(E8, ℂ)) x v =
        iteratedFDeriv ℝ q f₁ x v - iteratedFDeriv ℝ q f₂ x v := fun f₁ f₂ =>
    iteratedFDeriv_schwartz_sub q f₁ f₂ x v
  have hsmul_l : ∀ (a : ℂ) (f₁ : 𝓢(E8, ℂ)),
      iteratedFDeriv ℝ q (a • f₁ : 𝓢(E8, ℂ)) x v = a * iteratedFDeriv ℝ q f₁ x v := fun a f₁ =>
    iteratedFDeriv_schwartz_smul q a f₁ x v
  simp only [hlin, hsub_l, hsmul_l]

/-- Universal parametric holomorphy of `w ↦ iteratedFDeriv ℝ q (F w) x v` for a
`TrectDetourBothVal` family at height `Y = 1` on `ball w₀ (2 * r)`. -/
private lemma differentiableAt_TrectDetourBoth_one_deriv (s : Sector) {Ytop C r : ℝ}
    (hYtop : 1 < Ytop) (hC : 0 ≤ C) (hr : 0 < r)
    {w₀ : ℂ} {φ g3 : ℂ → ℍ → ℂ} {F : ℂ → 𝓢(E8, ℂ)}
    (hF_eq : ∀ w ∈ Metric.ball w₀ (2 * r), ∀ x : E8,
      F w x = TrectDetourBothVal s 1 Ytop (φ w) (g3 w) (‖x‖ ^ 2))
    (hbot_meas : ∀ w ∈ Metric.ball w₀ (2 * r),
      AEStronglyMeasurable (fun x : ℝ => φ w (ofComplex ((x : ℂ) + I)))
        (volume.restrict (Set.Ioc (-1 / 3 : ℝ) 0)))
    (hbot_diff : ∀ x ∈ Set.Ioc (-1 / 3 : ℝ) 0,
      DifferentiableOn ℂ (fun w => φ w (ofComplex ((x : ℂ) + I))) (Metric.ball w₀ (2 * r)))
    (hbot_bd : ∀ w ∈ Metric.ball w₀ (2 * r), ∀ x ∈ Set.Ioc (-1 / 3 : ℝ) 0,
      ‖φ w (ofComplex ((x : ℂ) + I))‖ ≤ C)
    (hleft_meas : ∀ w ∈ Metric.ball w₀ (2 * r),
      AEStronglyMeasurable (fun y : ℝ => φ w (ofComplex ((-1 / 3 : ℂ) + (y : ℂ) * I)))
        (volume.restrict (Set.Ioc 1 Ytop)))
    (hleft_diff : ∀ y ∈ Set.Ioc 1 Ytop,
      DifferentiableOn ℂ (fun w => φ w (ofComplex ((-1 / 3 : ℂ) + (y : ℂ) * I)))
        (Metric.ball w₀ (2 * r)))
    (hleft_bd : ∀ w ∈ Metric.ball w₀ (2 * r), ∀ y ∈ Set.Ioc 1 Ytop,
      ‖φ w (ofComplex ((-1 / 3 : ℂ) + (y : ℂ) * I))‖ ≤ C)
    (htop_meas : ∀ w ∈ Metric.ball w₀ (2 * r),
      AEStronglyMeasurable (fun x : ℝ => φ w (ofComplex ((x : ℂ) + (Ytop : ℂ) * I)))
        (volume.restrict (Set.Ioc (-1 / 3 : ℝ) 0)))
    (htop_diff : ∀ x ∈ Set.Ioc (-1 / 3 : ℝ) 0,
      DifferentiableOn ℂ (fun w => φ w (ofComplex ((x : ℂ) + (Ytop : ℂ) * I)))
        (Metric.ball w₀ (2 * r)))
    (htop_bd : ∀ w ∈ Metric.ball w₀ (2 * r), ∀ x ∈ Set.Ioc (-1 / 3 : ℝ) 0,
      ‖φ w (ofComplex ((x : ℂ) + (Ytop : ℂ) * I))‖ ≤ C)
    (hray_meas : ∀ w ∈ Metric.ball w₀ (2 * r),
      AEStronglyMeasurable (fun u : ℝ => φ w (ofComplex (I * (u : ℂ))))
        (volume.restrict (Set.Ioi Ytop)))
    (hray_diff : ∀ u ∈ Set.Ioi Ytop,
      DifferentiableOn ℂ (fun w => φ w (ofComplex (I * (u : ℂ)))) (Metric.ball w₀ (2 * r)))
    (hray_bd : ∀ w ∈ Metric.ball w₀ (2 * r), ∀ u ∈ Set.Ioi Ytop,
      ‖φ w (ofComplex (I * (u : ℂ)))‖ ≤ C * Real.exp (-π * u))
    (hg3_meas : ∀ w ∈ Metric.ball w₀ (2 * r),
      AEStronglyMeasurable (fun x : ℝ => g3 w (ofComplex ((x : ℂ) + I)))
        (volume.restrict (Set.Icc (-1) 1)))
    (hg3_diff : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      DifferentiableOn ℂ (fun w => g3 w (ofComplex ((x : ℂ) + I))) (Metric.ball w₀ (2 * r)))
    (hg3_bd : ∀ w ∈ Metric.ball w₀ (2 * r), ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖g3 w (ofComplex ((x : ℂ) + I))‖ ≤ C)
    (q : ℕ) (x : E8) (v : Fin q → E8) :
    DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (F w) x v) w₀ := by
  classical
  have hYtop0 : 0 < Ytop := zero_lt_one.trans hYtop
  -- Decompose `F w` as a `TrectDetourVertVal` family for a modified kernel `φ_mod` (vanishing on
  -- the ray segment `i (1, Ytop)`) plus the three segments of the upper detour.
  have hnorm_u : ∀ z : ℂ, |z.re| ≤ 1 / 3 → 0 ≤ z.im → z.im ≤ Ytop → ‖z‖ ≤ 1 / 3 + Ytop := by
    intro z hre hz1 hz2
    calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      _ = |z.re| + z.im := by rw [abs_of_nonneg hz1]
      _ ≤ 1 / 3 + Ytop := by linarith
  let mkUB : ℂ → 𝓢(E8, ℂ) := fun w =>
    if hw : w ∈ Metric.ball w₀ (2 * r) then
      (exists_schwartzMap_seg (γ := fun t : ℝ => (t : ℂ) + I)
          (a := -1 / 3) (b := 0) (lam := 1) (Mγ := 1 / 3 + Ytop) (C := C)
        (by norm_num) zero_lt_one hC (hbot_meas w hw) (hbot_bd w hw)
        (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
        (fun _ _ => by simp)
        (fun t ht => hnorm_u _ (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
          (by simp) (by simp; exact hYtop.le))).choose
    else 0
  have hmkUB_eq : ∀ w (hw : w ∈ Metric.ball w₀ (2 * r)) (y : E8), mkUB w y =
      ∫ t in (-1 / 3 : ℝ)..0, φ w (ofComplex ((t : ℂ) + I)) *
        cexp (π * I * ((t : ℂ) + I) * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
    intro w hw y; simp only [mkUB, hw, ↓reduceDIte]
    exact (exists_schwartzMap_seg (γ := fun t : ℝ => (t : ℂ) + I)
        (a := -1 / 3) (b := 0) (lam := 1) (Mγ := 1 / 3 + Ytop) (C := C)
      (by norm_num) zero_lt_one hC (hbot_meas w hw) (hbot_bd w hw)
      (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
      (fun _ _ => by simp)
      (fun t ht => hnorm_u _ (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
        (by simp) (by simp; exact hYtop.le))).choose_spec.1 y
  let mkUL : ℂ → 𝓢(E8, ℂ) := fun w =>
    if hw : w ∈ Metric.ball w₀ (2 * r) then
      (exists_schwartzMap_seg (γ := fun t : ℝ => (-1 / 3 : ℂ) + (t : ℂ) * I)
          (a := 1) (b := Ytop) (lam := 1) (Mγ := 1 / 3 + Ytop) (C := C)
        hYtop.le zero_lt_one hC (hleft_meas w hw) (hleft_bd w hw)
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).aestronglyMeasurable
        (fun t ht => by simp; exact ht.1.le)
        (fun t ht => hnorm_u _ (by simp; norm_num) (by simp; exact (zero_lt_one.trans ht.1).le)
          (by simp; exact ht.2))).choose
    else 0
  have hmkUL_eq : ∀ w (hw : w ∈ Metric.ball w₀ (2 * r)) (y : E8), mkUL w y =
      ∫ t in (1 : ℝ)..Ytop, φ w (ofComplex ((-1 / 3 : ℂ) + (t : ℂ) * I)) *
        cexp (π * I * ((-1 / 3 : ℂ) + (t : ℂ) * I) * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
    intro w hw y; simp only [mkUL, hw, ↓reduceDIte]
    exact (exists_schwartzMap_seg (γ := fun t : ℝ => (-1 / 3 : ℂ) + (t : ℂ) * I)
        (a := 1) (b := Ytop) (lam := 1) (Mγ := 1 / 3 + Ytop) (C := C)
      hYtop.le zero_lt_one hC (hleft_meas w hw) (hleft_bd w hw)
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).aestronglyMeasurable
      (fun t ht => by simp; exact ht.1.le)
      (fun t ht => hnorm_u _ (by simp; norm_num) (by simp; exact (zero_lt_one.trans ht.1).le)
        (by simp; exact ht.2))).choose_spec.1 y
  let mkUT : ℂ → 𝓢(E8, ℂ) := fun w =>
    if hw : w ∈ Metric.ball w₀ (2 * r) then
      (exists_schwartzMap_seg (γ := fun t : ℝ => (t : ℂ) + (Ytop : ℂ) * I)
          (a := -1 / 3) (b := 0) (lam := 1) (Mγ := 1 / 3 + Ytop) (C := C)
        (by norm_num) zero_lt_one hC (htop_meas w hw) (htop_bd w hw)
        (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
        (fun _ _ => by simp; exact hYtop.le)
        (fun t ht => hnorm_u _ (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
          (by simp; exact hYtop0.le) (by simp))).choose
    else 0
  have hmkUT_eq : ∀ w (hw : w ∈ Metric.ball w₀ (2 * r)) (y : E8), mkUT w y =
      ∫ t in (-1 / 3 : ℝ)..0, φ w (ofComplex ((t : ℂ) + (Ytop : ℂ) * I)) *
        cexp (π * I * ((t : ℂ) + (Ytop : ℂ) * I) * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
    intro w hw y; simp only [mkUT, hw, ↓reduceDIte]
    exact (exists_schwartzMap_seg (γ := fun t : ℝ => (t : ℂ) + (Ytop : ℂ) * I)
        (a := -1 / 3) (b := 0) (lam := 1) (Mγ := 1 / 3 + Ytop) (C := C)
      (by norm_num) zero_lt_one hC (htop_meas w hw) (htop_bd w hw)
      (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
      (fun _ _ => by simp; exact hYtop.le)
      (fun t ht => hnorm_u _ (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
        (by simp; exact hYtop0.le) (by simp))).choose_spec.1 y
  have hdUB := differentiableAt_seg_deriv (a := -1 / 3) (b := 0) (lam := 1) (Mγ := 1 / 3 + Ytop)
    (by norm_num) zero_lt_one hC hr hmkUB_eq hbot_meas hbot_diff hbot_bd
    (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
    (fun _ _ => by simp)
    (fun t ht => hnorm_u _ (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
      (by simp) (by simp; exact hYtop.le)) q x v
  have hdUL := differentiableAt_seg_deriv (a := 1) (b := Ytop) (lam := 1) (Mγ := 1 / 3 + Ytop)
    hYtop.le zero_lt_one hC hr hmkUL_eq hleft_meas hleft_diff hleft_bd
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).aestronglyMeasurable
    (fun t ht => by simp; exact ht.1.le)
    (fun t ht => hnorm_u _ (by simp; norm_num) (by simp; exact (zero_lt_one.trans ht.1).le)
      (by simp; exact ht.2)) q x v
  have hdUT := differentiableAt_seg_deriv (a := -1 / 3) (b := 0) (lam := 1) (Mγ := 1 / 3 + Ytop)
    (by norm_num) zero_lt_one hC hr hmkUT_eq htop_meas htop_diff htop_bd
    (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
    (fun _ _ => by simp; exact hYtop.le)
    (fun t ht => hnorm_u _ (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
      (by simp; exact hYtop0.le) (by simp)) q x v
  let φ_mod : ℂ → ℍ → ℂ := fun w z =>
    if z.re = 0 ∧ 1 < z.im ∧ z.im < Ytop then 0 else φ w z
  have hmod_bot : ∀ w (t : ℝ), φ_mod w (ofComplex ((t : ℂ) + I)) = φ w (ofComplex ((t : ℂ) + I)) :=
    fun w t => by
      have him : (ofComplex ((t : ℂ) + I)).im = 1 := by
        rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simp)]; simp
      simp [φ_mod, him]
  have hmod_left : ∀ w (t : ℝ), 0 < t →
      φ_mod w (ofComplex ((-1 / 3 : ℂ) + (t : ℂ) * I)) =
        φ w (ofComplex ((-1 / 3 : ℂ) + (t : ℂ) * I)) := fun w t ht => by
    have hre : (ofComplex ((-1 / 3 : ℂ) + (t : ℂ) * I)).re = -1 / 3 := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using ht)]; simp
    have hne : (-1 / 3 : ℝ) ≠ 0 := by norm_num
    simp [φ_mod, hre, hne]
  have hmod_top : ∀ w (t : ℝ),
      φ_mod w (ofComplex ((t : ℂ) + (Ytop : ℂ) * I)) =
        φ w (ofComplex ((t : ℂ) + (Ytop : ℂ) * I)) := fun w t => by
    have him : (ofComplex ((t : ℂ) + (Ytop : ℂ) * I)).im = Ytop := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using hYtop0)]; simp
    simp [φ_mod, him]
  have hmod_ray_gt : ∀ w (u : ℝ), Ytop < u →
      φ_mod w (ofComplex (I * (u : ℂ))) = φ w (ofComplex (I * (u : ℂ))) := fun w u hu => by
    have him : (ofComplex (I * (u : ℂ))).im = u := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using hYtop0.trans hu)]; simp
    simp [φ_mod, him, not_lt.mpr hu.le]
  have hmod_ray_lt : ∀ w (u : ℝ), 1 < u → u < Ytop →
      φ_mod w (ofComplex (I * (u : ℂ))) = 0 := fun w u hu1 hu2 => by
    have hre : (ofComplex (I * (u : ℂ))).re = 0 := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using zero_lt_one.trans hu1)]; simp
    have him : (ofComplex (I * (u : ℂ))).im = u := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using zero_lt_one.trans hu1)]; simp
    simp [φ_mod, hre, him, hu1, hu2]
  have hmod_ray_eq : ∀ w, φ_mod w (ofComplex (I * (Ytop : ℂ))) =
      φ w (ofComplex ((0 : ℂ) + (Ytop : ℂ) * I)) := fun w => by
    have h1 : I * (Ytop : ℂ) = (0 : ℂ) + (Ytop : ℂ) * I := by ring
    rw [h1]; simpa using hmod_top w 0
  -- With `φ_mod`, the upper ray term of `TrectDetourVertVal` is exactly the ray part of the
  -- detour, so `TrectDetourBothVal s 1 Ytop φ g3` is `TrectDetourVertVal s 1 Ytop φ_mod g3`
  -- minus the bottom segment plus `I` times the left segment plus the top segment.
  let F_rem : ℂ → 𝓢(E8, ℂ) := fun w => F w - (-mkUB w + (I : ℂ) • mkUL w + mkUT w)
  have hF_rem_eq : ∀ w ∈ Metric.ball w₀ (2 * r), ∀ y : E8,
      F_rem w y = TrectDetourVertVal s 1 Ytop (φ_mod w) (g3 w) (‖y‖ ^ 2) := by
    intro w hw y
    simp only [F_rem, sub_apply, add_apply, neg_apply, smul_apply, smul_eq_mul,
      hF_eq w hw, hmkUB_eq w hw, hmkUL_eq w hw, hmkUT_eq w hw,
      TrectDetourBothVal, TrectDetourVertVal, TvertDetourVal, TupDetourVal, TupVal,
      inv_one, Complex.ofReal_one, one_mul]
    have hbot_c : (∫ t in (-1 / 3 : ℝ)..0,
        -s.sign * (((t : ℂ) + I) ^ 4)⁻¹ * φ_mod w (ofComplex ((t : ℂ) + I)) *
          cexp (π * I * -((t : ℂ) + I)⁻¹ * ((‖y‖ ^ 2 : ℝ) : ℂ))) =
        ∫ t in (-1 / 3 : ℝ)..0,
          -s.sign * (((t : ℂ) + I) ^ 4)⁻¹ * φ w (ofComplex ((t : ℂ) + I)) *
            cexp (π * I * -((t : ℂ) + I)⁻¹ * ((‖y‖ ^ 2 : ℝ) : ℂ)) :=
      intervalIntegral.integral_congr fun t _ => by rw [hmod_bot]
    have hleft_c : (∫ t in (1 : ℝ)..Ytop,
        -s.sign * (((-1 / 3 : ℂ) + (t : ℂ) * I) ^ 4)⁻¹ *
          φ_mod w (ofComplex ((-1 / 3 : ℂ) + (t : ℂ) * I)) *
          cexp (π * I * -((-1 / 3 : ℂ) + (t : ℂ) * I)⁻¹ * ((‖y‖ ^ 2 : ℝ) : ℂ))) =
        ∫ t in (1 : ℝ)..Ytop,
          -s.sign * (((-1 / 3 : ℂ) + (t : ℂ) * I) ^ 4)⁻¹ *
            φ w (ofComplex ((-1 / 3 : ℂ) + (t : ℂ) * I)) *
            cexp (π * I * -((-1 / 3 : ℂ) + (t : ℂ) * I)⁻¹ * ((‖y‖ ^ 2 : ℝ) : ℂ)) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [Set.uIcc_of_le hYtop.le] at ht
        rw [hmod_left w t (zero_lt_one.trans_le ht.1)]
    have htop_c : (∫ t in (-1 / 3 : ℝ)..0,
        -s.sign * (((t : ℂ) + (Ytop : ℂ) * I) ^ 4)⁻¹ *
          φ_mod w (ofComplex ((t : ℂ) + (Ytop : ℂ) * I)) *
          cexp (π * I * -((t : ℂ) + (Ytop : ℂ) * I)⁻¹ * ((‖y‖ ^ 2 : ℝ) : ℂ))) =
        ∫ t in (-1 / 3 : ℝ)..0,
          -s.sign * (((t : ℂ) + (Ytop : ℂ) * I) ^ 4)⁻¹ *
            φ w (ofComplex ((t : ℂ) + (Ytop : ℂ) * I)) *
            cexp (π * I * -((t : ℂ) + (Ytop : ℂ) * I)⁻¹ * ((‖y‖ ^ 2 : ℝ) : ℂ)) :=
      intervalIntegral.integral_congr fun t _ => by rw [hmod_top]
    have hray_v : (∫ u in Set.Ioi Ytop,
        ((u : ℂ) ^ 4)⁻¹ * φ_mod w (ofComplex (I * (u : ℂ))) *
          cexp (-π * ((‖y‖ ^ 2 : ℝ) : ℂ) / (u : ℂ))) =
        ∫ u in Set.Ioi Ytop,
          ((u : ℂ) ^ 4)⁻¹ * φ w (ofComplex (I * (u : ℂ))) *
            cexp (-π * ((‖y‖ ^ 2 : ℝ) : ℂ) / (u : ℂ)) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [hmod_ray_gt w u hu]
    have hray_u : (∫ t in Set.Ioi (1 : ℝ),
        φ_mod w (ofComplex (I * (t : ℂ))) *
          cexp (-π * (t : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ))) =
        ∫ t in Set.Ioi Ytop,
          φ w (ofComplex (I * (t : ℂ))) *
            cexp (-π * (t : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
      have hunion : Set.Ioi (1 : ℝ) = Set.Ioc 1 Ytop ∪ Set.Ioi Ytop :=
        (Set.Ioc_union_Ioi_eq_Ioi hYtop.le).symm
      have hzero_Ioc : (∫ t in Set.Ioc 1 Ytop,
          φ_mod w (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ))) = 0 := by
        rw [setIntegral_congr_ae measurableSet_Ioc (g := fun _ => (0 : ℂ)) ?_]
        · simp
        · have hne : ∀ᵐ (t : ℝ) ∂volume, t ≠ Ytop := by
            rw [ae_iff]; simp
          filter_upwards [hne] with t hnt ht
          rw [hmod_ray_lt w t ht.1 (lt_of_le_of_ne ht.2 hnt), zero_mul]
      have hint_Ioc : IntegrableOn (fun t : ℝ =>
          φ_mod w (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)))
          (Set.Ioc 1 Ytop) volume := by
        refine (integrableOn_zero (μ := volume) (s := Set.Ioc 1 Ytop)).congr_fun_ae ?_
        have hne : ∀ᵐ (t : ℝ) ∂volume, t ≠ Ytop := by rw [ae_iff]; simp
        filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with t ht hnt
        rw [hmod_ray_lt w t ht.1 (lt_of_le_of_ne ht.2 hnt), zero_mul]
      have hint_Ioi : IntegrableOn (fun t : ℝ =>
          φ_mod w (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)))
          (Set.Ioi Ytop) volume := by
        refine ((integrableOn_exp_mul_Ioi (a := -π) (by linarith [Real.pi_pos]) Ytop).const_mul
          C).mono' ?_ ?_
        · refine ((hray_meas w hw).congr ?_).mul
            ((Complex.continuous_exp.comp
              ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
              ).aestronglyMeasurable)
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact (hmod_ray_gt w t ht).symm
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [hmod_ray_gt w t ht, norm_mul, Complex.norm_exp]
          have hre : (-π * (t : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)).re = -π * t * ‖y‖ ^ 2 := by
            rw [show (-π * (t : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) = ((-π * t * ‖y‖ ^ 2 : ℝ) : ℂ) by
              push_cast; ring, Complex.ofReal_re]
          rw [hre]
          have he1 : Real.exp (-π * t * ‖y‖ ^ 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by
              have := mul_nonneg (mul_pos Real.pi_pos (hYtop0.trans ht)).le (sq_nonneg ‖y‖)
              linarith)
          calc ‖φ w (ofComplex (I * (t : ℂ)))‖ * Real.exp (-π * t * ‖y‖ ^ 2)
              ≤ (C * Real.exp (-π * t)) * 1 :=
                mul_le_mul (hray_bd w hw t ht) he1 (Real.exp_pos _).le (by positivity)
            _ = C * Real.exp (-π * t) := mul_one _
      rw [hunion, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_Ioc hint_Ioi, hzero_Ioc, zero_add]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [hmod_ray_gt w t ht]
    rw [hbot_c, hleft_c, htop_c, hray_v, hray_u]; ring
  have hC_mod : ∀ w ∈ Metric.ball w₀ (2 * r),
      ‖φ w (ofComplex ((0 : ℂ) + (Ytop : ℂ) * I))‖ ≤
        (C * Real.exp (π * Ytop)) * Real.exp (-π * Ytop) := by
    intro w hw
    have hprod : Real.exp (π * Ytop) * Real.exp (-π * Ytop) = 1 := by rw [← Real.exp_add]; simp
    rw [mul_assoc, hprod, mul_one]
    exact htop_bd w hw 0 ⟨by norm_num, le_rfl⟩
  let C' : ℝ := C * Real.exp (π * Ytop)
  have hC_le_C' : C ≤ C' := by
    have : 1 ≤ Real.exp (π * Ytop) := Real.one_le_exp (by positivity)
    dsimp only [C']; nlinarith
  have hd_rem : DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (F_rem w) x v) w₀ := by
    refine differentiableAt_TrectDetourVert_deriv s (Y := 1) (Ytop := Ytop) (C := C')
      zero_lt_one (by simpa using hYtop) (by positivity) hr hF_rem_eq
      (fun w hw => by simpa [hmod_bot] using hbot_meas w hw)
      (fun t ht => by simpa [hmod_bot] using hbot_diff t ht)
      (fun w hw t ht => by
        simpa [hmod_bot] using (hbot_bd w hw t ht).trans hC_le_C')
      (fun w hw => by
        simp only [inv_one]
        refine (hleft_meas w hw).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact (hmod_left w t (zero_lt_one.trans ht.1)).symm)
      (fun t ht => by
        simp only [inv_one] at ht
        have h0 : 0 < t := zero_lt_one.trans ht.1
        simpa [hmod_left _ t h0] using hleft_diff t ht)
      (fun w hw t ht => by
        simp only [inv_one] at ht
        have h0 : 0 < t := zero_lt_one.trans ht.1
        rw [hmod_left w t h0]; exact (hleft_bd w hw t ht).trans hC_le_C')
      (fun w hw => by simpa [hmod_top] using htop_meas w hw)
      (fun t ht => by simpa [hmod_top] using htop_diff t ht)
      (fun w hw t ht => by simpa [hmod_top] using (htop_bd w hw t ht).trans hC_le_C')
      (fun w hw => by
        rw [min_eq_right hYtop.le]
        have hunion : Set.Ioi (1 : ℝ) = Set.Ioc 1 Ytop ∪ Set.Ioi Ytop :=
          (Set.Ioc_union_Ioi_eq_Ioi hYtop.le).symm
        rw [hunion]
        refine aestronglyMeasurable_union_iff.mpr ⟨?_, ?_⟩
        · refine aestronglyMeasurable_zero.congr ?_
          have hne : ∀ᵐ (t : ℝ) ∂volume, t ≠ Ytop := by rw [ae_iff]; simp
          filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with t ht hnt
          exact (hmod_ray_lt w t ht.1 (lt_of_le_of_ne ht.2 hnt)).symm
        · refine (hray_meas w hw).congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact (hmod_ray_gt w t ht).symm)
      (fun u hu => by
        rw [min_eq_right hYtop.le] at hu
        rcases lt_trichotomy u Ytop with hlt | rfl | hgt
        · simp [hmod_ray_lt _ u hu hlt]
        · simpa [hmod_ray_eq] using htop_diff 0 ⟨by norm_num, le_rfl⟩
        · simpa [hmod_ray_gt _ u hgt] using hray_diff u hgt)
      (fun w hw u hu => by
        rw [min_eq_right hYtop.le] at hu
        rcases lt_trichotomy u Ytop with hlt | rfl | hgt
        · rw [hmod_ray_lt w u hu hlt, norm_zero]; positivity
        · rw [hmod_ray_eq]; exact hC_mod w hw
        · rw [hmod_ray_gt w u hgt]
          exact (hray_bd w hw u hgt).trans
            (mul_le_mul_of_nonneg_right hC_le_C' (Real.exp_pos _).le))
      (fun w hw => by simpa using hg3_meas w hw)
      (fun t ht => by simpa using hg3_diff t ht)
      (fun w hw t ht => by simpa using (hg3_bd w hw t ht).trans hC_le_C') q x v
  have hlin : ∀ (f₁ f₂ : 𝓢(E8, ℂ)),
      iteratedFDeriv ℝ q (f₁ + f₂ : 𝓢(E8, ℂ)) x v =
        iteratedFDeriv ℝ q f₁ x v + iteratedFDeriv ℝ q f₂ x v := fun f₁ f₂ =>
    iteratedFDeriv_schwartz_add q f₁ f₂ x v
  have hneg_l : ∀ (f₁ : 𝓢(E8, ℂ)),
      iteratedFDeriv ℝ q (-f₁ : 𝓢(E8, ℂ)) x v = -iteratedFDeriv ℝ q f₁ x v := fun f₁ =>
    iteratedFDeriv_schwartz_neg q f₁ x v
  have hsmul_l : ∀ (a : ℂ) (f₁ : 𝓢(E8, ℂ)),
      iteratedFDeriv ℝ q (a • f₁ : 𝓢(E8, ℂ)) x v = a * iteratedFDeriv ℝ q f₁ x v := fun a f₁ =>
    iteratedFDeriv_schwartz_smul q a f₁ x v
  have hFeq : (fun w => iteratedFDeriv ℝ q (F w) x v) = fun w =>
      iteratedFDeriv ℝ q (F_rem w) x v +
        (-iteratedFDeriv ℝ q (mkUB w) x v + I * iteratedFDeriv ℝ q (mkUL w) x v +
          iteratedFDeriv ℝ q (mkUT w) x v) := by
    ext w
    have h1 : F w = F_rem w + (-mkUB w + (I : ℂ) • mkUL w + mkUT w) := by
      simp [F_rem]
    rw [h1, hlin, hlin, hlin, hneg_l, hsmul_l]
  rw [hFeq]
  exact hd_rem.add ((hdUB.neg.add ((differentiableAt_const _).mul hdUL)).add hdUT)

/-- Identity theorem on an open rectangle `Ioo a b ×ℂ Ioo y₁ y₂`: if `f, g` are holomorphic on the
rectangle and agree on a nonempty open sub-rectangle contained inside it, they agree everywhere on
the rectangle. -/
private lemma eqOn_of_differentiableOn_reProdIm {a b y₁ y₂ a' b' y₁' y₂' : ℝ}
    (ha : a ≤ a') (hb : b' ≤ b) (hy₁ : y₁ ≤ y₁') (hy₂ : y₂' ≤ y₂)
    (ha'b' : a' < b') (hy₁'y₂' : y₁' < y₂')
    {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Set.Ioo a b ×ℂ Set.Ioo y₁ y₂))
    (hg : DifferentiableOn ℂ g (Set.Ioo a b ×ℂ Set.Ioo y₁ y₂))
    (heq : Set.EqOn f g (Set.Ioo a' b' ×ℂ Set.Ioo y₁' y₂')) :
    Set.EqOn f g (Set.Ioo a b ×ℂ Set.Ioo y₁ y₂) := by
  let Ω : Set ℂ := Set.Ioo a b ×ℂ Set.Ioo y₁ y₂
  let U : Set ℂ := Set.Ioo a' b' ×ℂ Set.Ioo y₁' y₂'
  have hΩ_open : IsOpen Ω := isOpen_Ioo.reProdIm isOpen_Ioo
  have hU_open : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have hΩ_conn : IsPreconnected Ω :=
    (((convex_Ioo a b).linear_preimage Complex.reLm).inter
      ((convex_Ioo y₁ y₂).linear_preimage Complex.imLm)).isPreconnected
  let w₀ : ℂ := (((a' + b') / 2 : ℝ) : ℂ) + (((y₁' + y₂') / 2 : ℝ) : ℂ) * I
  have hw₀_U : w₀ ∈ U := ⟨⟨by simp [w₀]; linarith, by simp [w₀]; linarith⟩,
    ⟨by simp [w₀]; linarith, by simp [w₀]; linarith⟩⟩
  have hw₀_Ω : w₀ ∈ Ω := ⟨⟨lt_of_le_of_lt ha hw₀_U.1.1, lt_of_lt_of_le hw₀_U.1.2 hb⟩,
    ⟨lt_of_le_of_lt hy₁ hw₀_U.2.1, lt_of_lt_of_le hw₀_U.2.2 hy₂⟩⟩
  have hev : f =ᶠ[𝓝 w₀] g := Filter.eventually_of_mem (hU_open.mem_nhds hw₀_U) heq
  exact (hf.analyticOnNhd hΩ_open).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd hΩ_open) hΩ_conn hw₀_Ω hev

/-- Uniform exponential decay of `BPlusKer` and `BMinusKer` on the vertical ray `z = i t`
(`t ≥ 2/3`) for `τ` in `1/25 ≤ |Re τ| ≤ 7/8, 7/10 ≤ Im τ ≤ 7/5`. -/
private lemma exists_bound_lo_Bker_on_ray :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, 1 / 25 ≤ |τ.re| → |τ.re| ≤ 7 / 8 →
      7 / 10 ≤ τ.im → τ.im ≤ 7 / 5 →
      ∀ (t : ℝ) (ht : 0 < t), 2 / 3 ≤ t →
        ‖BPlusKer τ (imPt t ht)‖ ≤ C * Real.exp (-π * t) ∧
        ‖BMinusKer τ (imPt t ht)‖ ≤ C * Real.exp (-π * t) := by
  let K_out : Set ℍ :=
    boxSet (-7 / 8) (-1 / 25) (7 / 10) (7 / 5) ∪
    boxSet (1 / 25) (7 / 8) (7 / 10) (7 / 5)
  have hKout_cpt : IsCompact K_out :=
    (isCompact_boxSet (by norm_num)).union (isCompact_boxSet (by norm_num))
  obtain ⟨c_out, hc_out, hD_out⟩ := exists_denom_bounds_compact_tau hKout_cpt
    (fun τ hτ => by rcases hτ with hτ | hτ <;> linarith [hτ.2.2.1])
    (a₂ := 0) (b₂ := 0) (y₂ := 2 / 3) (by norm_num)
    (fun τ hτ z ha hb _ γ heq => by
      have hne_int : ∀ m : ℤ, τ.re ≠ m := fun m hm => by
        rcases hτ with hτ | hτ
        · have hmR : (m : ℝ) = τ.re := hm.symm
          have : -(1 : ℝ) < (m : ℝ) ∧ (m : ℝ) < 0 := ⟨by linarith [hτ.1], by linarith [hτ.2.1]⟩
          have h1 : (-1 : ℤ) < m := by exact_mod_cast this.1
          have h2 : m < (0 : ℤ) := by exact_mod_cast this.2
          omega
        · have hmR : (m : ℝ) = τ.re := hm.symm
          have : (0 : ℝ) < (m : ℝ) ∧ (m : ℝ) < 1 := ⟨by linarith [hτ.1], by linarith [hτ.2.1]⟩
          have h1 : (0 : ℤ) < m := by exact_mod_cast this.1
          have h2 : m < (1 : ℤ) := by exact_mod_cast this.2
          omega
      have hτ_im : 1 / 2 < τ.im := by rcases hτ with hτ | hτ <;> linarith [hτ.2.2.1]
      have h0 : (γ • τ).re = 0 := by rw [← heq]; linarith
      exact sl2z_re_ne_int_of_im_gt_half hτ_im hne_int γ 0 (by simpa using h0))
  obtain ⟨C, hC, hK⟩ := kernel_bounds_of_denom_bounds (R := 7 / 8) (by norm_num) hc_out
  refine ⟨C, hC, fun τ hre1 hre2 hτ1 hτ2 t ht ht23 => ?_⟩
  have hmem : τ ∈ K_out := by
    have hle := abs_le.mp hre2
    rcases le_or_gt 0 τ.re with h0 | h0
    · right; rw [abs_of_nonneg h0] at hre1; exact ⟨hre1, hle.2, hτ1, hτ2⟩
    · left; rw [abs_of_neg h0] at hre1; exact ⟨by linarith [hle.1], by linarith, hτ1, hτ2⟩
  have hbd := hK τ (imPt t ht) (by linarith) (by simp only [imPt_im]; linarith) hre2
    (hD_out τ hmem (imPt t ht) (by simp) (by simp) (by simp only [imPt_im]; exact ht23))
  simp only [imPt_im] at hbd
  exact ⟨hbd.2.1, hbd.2.2.2.2.1⟩

/-- Sector-uniform bound on `Im w = 1, Re w ∈ [-1, 1]` for `|Re τ| ≤ 1/2, Im τ ≥ 11/10`. -/
private lemma Sector.exists_bound_on_line_one (s : Sector) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, |τ.re| ≤ 1 / 2 → 11 / 10 ≤ τ.im →
      ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
        let w : ℍ := ⟨(x : ℂ) + I, by simp⟩
        ‖s.g3A τ w‖ ≤ C ∧ ‖s.g3B τ w‖ ≤ C ∧ ‖s.g3 τ w‖ ≤ C := by
  obtain ⟨C, hC, hbd⟩ := CKMRVDimEightKernels.exists_bound_on_line_one
  refine ⟨2 * C, by positivity, fun τ hre hτ x hx1 hx2 => ?_⟩
  let w : ℍ := ⟨(x : ℂ) + I, by simp⟩
  have h := hbd τ hre hτ x hx1 hx2
  have hw2 : ‖(w : ℂ)‖ ^ 2 ≤ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hwr : (w : ℂ).re = x := by simp [w]
    have hwi : (w : ℂ).im = 1 := by simp [w]
    rw [hwr, hwi]; nlinarith
  have hsign1 : ‖s.sign‖ = 1 := by cases s <;> simp [Sector.sign]
  have hA : ‖s.Aker τ (ModularGroup.S • w)‖ ≤ C := by cases s; exact h.1; exact h.2.2.2.1
  have hg3A : ‖s.g3A τ w‖ ≤ 2 * C := by
    unfold Sector.g3A
    rw [norm_mul, norm_mul, hsign1, one_mul, norm_pow]
    nlinarith [norm_nonneg (s.Aker τ (ModularGroup.S • w))]
  cases s
  · exact ⟨hg3A, h.2.2.2.2.2.2.2.2.1.trans (by linarith),
      h.2.2.2.2.2.2.1.trans (by linarith)⟩
  · exact ⟨hg3A, h.2.2.2.2.2.2.2.2.2.trans (by linarith),
      h.2.2.2.2.2.2.2.1.trans (by linarith)⟩

/-- Sector-uniform bound on `Im w = 3/2, Re w ∈ [-1, 1]` for `|Re τ| ≤ 1, 7/10 ≤ Im τ ≤ 7/5`. -/
private lemma Sector.exists_bound_on_line_three_halves (s : Sector) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, |τ.re| ≤ 1 → 7 / 10 ≤ τ.im → τ.im ≤ 7 / 5 →
      ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
        let w : ℍ := ⟨(x : ℂ) + (3 / 2 : ℝ) * I, by simp⟩
        ‖s.g3 τ w‖ ≤ C ∧ ‖s.g3B τ w‖ ≤ C := by
  obtain ⟨C, hC, hbd⟩ := CKMRVDimEightKernels.exists_bound_on_line_three_halves
  refine ⟨C, hC, fun τ hre hτ1 hτ2 x hx1 hx2 => ?_⟩
  have h := hbd τ hre hτ1 hτ2 x hx1 hx2
  cases s
  · exact ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩
  · exact ⟨h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

/-- Sector-uniform bound on the vertical ray `z = i t` (`t ≥ 1, i t ≠ τ`) for
`|Re τ| ≤ 1/2, Im τ ≥ 11/10`. -/
private lemma Sector.exists_bound_hi_on_ray (s : Sector) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, |τ.re| ≤ 1 / 2 → 11 / 10 ≤ τ.im →
      ∀ (t : ℝ) (ht : 0 < t), 1 ≤ t → imPt t ht ≠ τ →
        ‖s.Aker τ (imPt t ht)‖ ≤ C * Real.exp (-π * t) ∧
        ‖s.Bker τ (imPt t ht)‖ ≤ C * Real.exp (-π * t) ∧
        ‖s.phi τ (imPt t ht)‖ ≤ C * Real.exp (-π * t) := by
  obtain ⟨C, hC, hbd⟩ := CKMRVDimEightKernels.exists_bound_hi_on_ray
  refine ⟨C, hC, fun τ hre hτ t ht ht1 hne => ?_⟩
  have h := hbd τ hre hτ t ht ht1 hne
  cases s
  · exact ⟨h.1, h.2.1, h.2.2.1⟩
  · exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

end UpperHalfStripFamily

end

end MathlibExt.Analysis.Fourier.CKMRVDimEight
