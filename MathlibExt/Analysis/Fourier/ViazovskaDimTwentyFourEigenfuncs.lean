/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
public import MathlibExt.Analysis.Fourier.ViazovskaDimEightEigenfuncs
public import MathlibExt.Analysis.Fourier.ViazovskaDimTwentyFourKernels

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Dimension-24 radial Fourier `±1` eigenfunctions and Cohn–Elkies magic function

This file formalizes the Cohn–Kumar–Miller–Radchenko–Viazovska construction
(Ann. of Math. 185 (2017), 1017–1033, arXiv:1603.06518) of the radial real Schwartz Fourier `±1`
eigenfunctions `a24`, `b24` on `ℝ²⁴` and the optimal Cohn–Elkies magic function `magicFunction24`
for the Leech lattice sphere packing in dimension 24.

Building on the modular-form kernels and imaginary-axis sign inequalities proved in
`MathlibExt.Analysis.Fourier.ViazovskaDimTwentyFourKernels`, we establish:

* `a24`, `b24 : 𝓢(E24, ℝ)` with `𝓕 a24 = a24`, `𝓕 b24 = -b24`, `a24 0 = 113218560 / π`,
  `b24 0 = 0`;
* `magicFunction24 := (π / 113218560) • a24 - (1 / (262080 * π)) • b24` with
  `magicFunction24 0 = 1`, `𝓕 magicFunction24 0 = 1`, `magicFunction24 x ≤ 0` for `2 ≤ ‖x‖`, and
  `0 ≤ (𝓕 magicFunction24 ξ).re` (with zero imaginary part) for all `ξ ∈ ℝ²⁴`;
* `exists_cohnElkiesFunction_dimTwentyFour`, closing `cohnElkiesFunctionDimTwentyFour_holds`.
-/

open Complex Real Filter Topology MeasureTheory
open UpperHalfPlane hiding I
open ModularForm ModularGroup
open MathlibExt.Analysis.Fourier.ViazovskaDimEight
open scoped Real Topology MatrixGroups Manifold UpperHalfPlane FourierTransform SchwartzMap

noncomputable section

namespace MathlibExt.Analysis.Fourier.ViazovskaDimTwentyFour

@[expose] public section

/-! ### Section 1: Analytic, Schwartz, and 24D Fourier machinery for Gaussian contour integrals -/

/-- Abbreviation for the 24-dimensional Euclidean space `ℝ²⁴`. -/
abbrev E24 := EuclideanSpace ℝ (Fin 24)

end

public section

/-! #### Global holomorphic antiderivatives on the upper half-plane -/

private lemma exists_hasDerivAt_on_upperHalfPlaneSet {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h upperHalfPlaneSet) :
    ∃ H : ℂ → ℂ, ∀ w ∈ upperHalfPlaneSet, HasDerivAt H (h w) w := by
  let H : ℂ → ℂ := fun w =>
    (∫ x : ℝ in (0 : ℝ)..w.re, h (x + I)) +
      I * (∫ y : ℝ in (1 : ℝ)..w.im, h (w.re + y * I))
  refine ⟨H, fun w₀ hw₀ => ?_⟩
  have hrect : ∀ w ∈ upperHalfPlaneSet,
      H w - H w₀ =
        (∫ x : ℝ in w₀.re..w.re, h (x + w₀.im * I)) +
          I * (∫ y : ℝ in w₀.im..w.im, h (w.re + y * I)) := by
    intro w hw
    have hbox : Set.uIcc w₀.re w.re ×ℂ Set.uIcc (1 : ℝ) w₀.im ⊆ upperHalfPlaneSet := by
      intro z hz
      have hy : min (1 : ℝ) w₀.im ≤ z.im := hz.2.1
      have hmin : (0 : ℝ) < min 1 w₀.im := lt_min zero_lt_one hw₀
      exact lt_of_lt_of_le hmin hy
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn h
      (w₀.re + I) (w.re + w₀.im * I) (by
        have heq1 : (w₀.re + I).re = w₀.re := by simp
        have heq2 : (w₀.re + I).im = 1 := by simp
        have heq3 : (w.re + w₀.im * I).re = w.re := by simp
        have heq4 : (w.re + w₀.im * I).im = w₀.im := by simp
        rw [heq1, heq2, heq3, heq4]
        exact hh.mono hbox)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero, Complex.add_im,
      Complex.ofReal_im, Complex.I_im, zero_add, Complex.mul_re, Complex.mul_im, mul_zero,
      sub_zero, mul_one, smul_eq_mul] at hcauchy
    have hcont_line : ∀ (a b : ℝ) (y : ℝ), 0 < y →
        IntervalIntegrable (fun x : ℝ => h (x + y * I)) volume a b := by
      intro a b y hy
      refine ContinuousOn.intervalIntegrable ?_
      have hsub : (fun x : ℝ => (x : ℂ) + y * I) '' Set.uIcc a b ⊆ upperHalfPlaneSet := by
        rintro _ ⟨x, _, rfl⟩
        simpa [upperHalfPlaneSet] using hy
      exact (hh.continuousOn.comp (by fun_prop) (fun x hx => hsub ⟨x, hx, rfl⟩))
    have hcont_vert : ∀ (x a b : ℝ), 0 < a → 0 < b →
        IntervalIntegrable (fun y : ℝ => h (x + y * I)) volume a b := by
      intro x a b ha hb
      refine ContinuousOn.intervalIntegrable ?_
      have hsub : (fun y : ℝ => (x : ℂ) + y * I) '' Set.uIcc a b ⊆ upperHalfPlaneSet := by
        rintro _ ⟨y, hy, rfl⟩
        have hmin : 0 < min a b := lt_min ha hb
        simpa [upperHalfPlaneSet] using lt_of_lt_of_le hmin hy.1
      exact (hh.continuousOn.comp (by fun_prop) (fun y hy => hsub ⟨y, hy, rfl⟩))
    have hx_split := intervalIntegral.integral_add_adjacent_intervals
      (hcont_line 0 w₀.re 1 zero_lt_one) (hcont_line w₀.re w.re 1 zero_lt_one)
    have hy_split := intervalIntegral.integral_add_adjacent_intervals
      (hcont_vert w.re 1 w₀.im zero_lt_one hw₀) (hcont_vert w.re w₀.im w.im hw₀ hw)
    have hsub_x : (∫ x : ℝ in (0 : ℝ)..w.re, h (x + I)) -
        (∫ x : ℝ in (0 : ℝ)..w₀.re, h (x + I)) = ∫ x : ℝ in w₀.re..w.re, h (x + I) := by
      simp only [Complex.ofReal_one, one_mul] at hx_split
      linear_combination hx_split.symm
    have hsub_y : (∫ y : ℝ in (1 : ℝ)..w.im, h (w.re + y * I)) -
        (∫ y : ℝ in (1 : ℝ)..w₀.im, h (w.re + y * I)) =
        ∫ y : ℝ in w₀.im..w.im, h (w.re + y * I) := by
      linear_combination hy_split.symm
    simp only [Complex.ofReal_one, one_mul] at hcauchy
    simp only [H]
    linear_combination hsub_x + I * hsub_y + hcauchy
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hcont_at : ContinuousAt h w₀ :=
    (hh.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hw₀)).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_at (ε / 2) (half_pos hε)
  have hw0_im : 0 < w₀.im := hw₀
  let r : ℝ := min (δ / 2) (w₀.im / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (half_pos hw0_im)
  filter_upwards [Metric.ball_mem_nhds w₀ hr_pos] with w hw
  rw [Metric.mem_ball, Complex.dist_eq] at hw
  have hw_re : |w.re - w₀.re| ≤ ‖w - w₀‖ := by
    simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - w₀)
  have hw_im : |w.im - w₀.im| ≤ ‖w - w₀‖ := by
    simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - w₀)
  have hw_mem : w ∈ upperHalfPlaneSet := by
    have : |w.im - w₀.im| < w₀.im / 2 := lt_of_le_of_lt hw_im (lt_of_lt_of_le hw (min_le_right _ _))
    have h1 := (abs_lt.mp this).1
    change 0 < w.im; linarith
  rw [hrect w hw_mem]
  have hlin : h w₀ * (w - w₀) =
      (∫ _x : ℝ in w₀.re..w.re, h w₀) + I * (∫ _y : ℝ in w₀.im..w.im, h w₀) := by
    simp only [intervalIntegral.integral_const, Complex.real_smul]
    have hzw : w - w₀ = ((w.re - w₀.re : ℝ) : ℂ) + I * ((w.im - w₀.im : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [hzw]; ring
  have hcont1 : IntervalIntegrable (fun x : ℝ => h (x + w₀.im * I)) volume w₀.re w.re := by
    refine ContinuousOn.intervalIntegrable ?_
    exact hh.continuousOn.comp (by fun_prop) fun x _ => by simpa [upperHalfPlaneSet] using hw₀
  have hcont2 : IntervalIntegrable (fun y : ℝ => h (w.re + y * I)) volume w₀.im w.im := by
    refine ContinuousOn.intervalIntegrable ?_
    exact hh.continuousOn.comp (by fun_prop) fun y hy => by
      have hmin : 0 < min w₀.im w.im := lt_min hw₀ hw_mem
      simpa [upperHalfPlaneSet] using lt_of_lt_of_le hmin hy.1
  have hdiff_eq :
      ((∫ x : ℝ in w₀.re..w.re, h (x + w₀.im * I)) +
          I * (∫ y : ℝ in w₀.im..w.im, h (w.re + y * I))) -
        h w₀ * (w - w₀) =
      (∫ x : ℝ in w₀.re..w.re, (h (x + w₀.im * I) - h w₀)) +
        I * (∫ y : ℝ in w₀.im..w.im, (h (w.re + y * I) - h w₀)) := by
    rw [hlin, intervalIntegral.integral_sub hcont1 intervalIntegrable_const,
      intervalIntegral.integral_sub hcont2 intervalIntegrable_const]
    ring
  rw [show ((∫ x : ℝ in w₀.re..w.re, h (x + w₀.im * I)) +
      I * (∫ y : ℝ in w₀.im..w.im, h (w.re + y * I))) - (w - w₀) • h w₀ =
      (∫ x : ℝ in w₀.re..w.re, (h (x + w₀.im * I) - h w₀)) +
        I * (∫ y : ℝ in w₀.im..w.im, (h (w.re + y * I) - h w₀)) by
    rw [smul_eq_mul, mul_comm (w - w₀)]; exact hdiff_eq]
  have hb1 : ‖∫ x : ℝ in w₀.re..w.re, (h (x + w₀.im * I) - h w₀)‖ ≤
      (ε / 2) * |w.re - w₀.re| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    have hdist : dist ((x : ℂ) + w₀.im * I) w₀ < δ := by
      rw [Complex.dist_eq]
      have hsub : (x : ℂ) + w₀.im * I - w₀ = ((x - w₀.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      rw [hsub, Complex.norm_real, Real.norm_eq_abs]
      have hle : |x - w₀.re| ≤ |w.re - w₀.re| := by
        rcases le_total w₀.re w.re with hle | hle
        · rw [Set.uIoc_of_le hle] at hx
          rw [abs_of_nonneg (by linarith [hx.1]), abs_of_nonneg (by linarith)]
          linarith [hx.2]
        · rw [Set.uIoc_of_ge hle] at hx
          rw [abs_of_nonpos (by linarith [hx.2]), abs_of_nonpos (by linarith)]
          linarith [hx.1]
      have hlt : ‖w - w₀‖ < δ / 2 := lt_of_lt_of_le hw (min_le_left _ _)
      linarith
    rw [← Complex.dist_eq]; exact (hδ hdist).le
  have hb2 : ‖∫ y : ℝ in w₀.im..w.im, (h (w.re + y * I) - h w₀)‖ ≤
      (ε / 2) * |w.im - w₀.im| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
    have hdist : dist ((w.re : ℂ) + y * I) w₀ < δ := by
      rw [Complex.dist_eq]
      have hsub : (w.re : ℂ) + y * I - w₀ =
          ((w.re - w₀.re : ℝ) : ℂ) + ((y - w₀.im : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp
      rw [hsub]
      have htri := norm_add_le ((w.re - w₀.re : ℝ) : ℂ) (((y - w₀.im : ℝ) : ℂ) * I)
      rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs] at htri
      have hle : |y - w₀.im| ≤ |w.im - w₀.im| := by
        rcases le_total w₀.im w.im with hle | hle
        · rw [Set.uIoc_of_le hle] at hy
          rw [abs_of_nonneg (by linarith [hy.1]), abs_of_nonneg (by linarith)]
          linarith [hy.2]
        · rw [Set.uIoc_of_ge hle] at hy
          rw [abs_of_nonpos (by linarith [hy.2]), abs_of_nonpos (by linarith)]
          linarith [hy.1]
      have hlt : ‖w - w₀‖ < δ / 2 := lt_of_lt_of_le hw (min_le_left _ _)
      linarith
    rw [← Complex.dist_eq]; exact (hδ hdist).le
  have htri := norm_add_le (∫ x : ℝ in w₀.re..w.re, (h (x + w₀.im * I) - h w₀))
    (I * (∫ y : ℝ in w₀.im..w.im, (h (w.re + y * I) - h w₀)))
  rw [norm_mul, Complex.norm_I, one_mul] at htri
  nlinarith

/-! #### Gaussian derivatives and Schwartz-class parametric contour integrals on `ℝ²⁴` -/

private lemma iteratedDeriv_cexp_const_mul (c : ℂ) (i : ℕ) (r : ℝ) :
    iteratedDeriv i (fun u : ℝ => cexp (c * (u : ℂ))) r = c ^ i * cexp (c * (r : ℂ)) := by
  induction i generalizing r with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, funext ih, deriv_const_mul]
    · have h1 : HasDerivAt (fun u : ℝ => cexp (c * (u : ℂ))) (cexp (c * (r : ℂ)) * c) r := by
        have hlin : HasDerivAt (fun u : ℝ => c * (u : ℂ)) c r := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).const_mul c
        exact hlin.cexp
      rw [h1.deriv]
      ring
    · exact ((Complex.ofRealCLM.differentiableAt (x := r)).const_mul c).cexp

private lemma norm_iteratedFDeriv_gaussian_E24_le (n : ℕ) :
    ∃ (d : ℕ) (K : ℝ), 0 < K ∧ ∀ (z : ℂ), 0 < z.im → ∀ (x : E24),
      ‖iteratedFDeriv ℝ n (fun y : E24 => cexp (π * I * z * (‖y‖ ^ 2 : ℂ))) x‖ ≤
        K * (1 + π * ‖z‖) ^ n * (1 + ‖x‖) ^ (d * n) * Real.exp (-π * z.im * ‖x‖ ^ 2) := by
  let q : E24 → ℝ := fun y => ‖y‖ ^ 2
  have hq : q.HasTemperateGrowth := Function.hasTemperateGrowth_norm_sq E24
  obtain ⟨d, C, hC, hq_bound⟩ := hq.norm_iteratedFDeriv_le_uniform n
  refine ⟨d, n.factorial * (1 + C) ^ n, by positivity, fun z hz x => ?_⟩
  let g : ℝ → ℂ := fun u => cexp (π * I * z * (u : ℂ))
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g :=
    Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hcomp : (fun y : E24 => cexp (π * I * z * (‖y‖ ^ 2 : ℂ))) = g ∘ q := by
    ext y; simp [g, q]
  rw [hcomp]
  have hderiv : ‖iteratedFDeriv ℝ n (g ∘ q) x‖ ≤
      n.factorial * ((1 + π * ‖z‖) ^ n * Real.exp (-π * z.im * ‖x‖ ^ 2)) *
        ((1 + C) * (1 + ‖x‖) ^ d) ^ n := by
    apply norm_iteratedFDeriv_comp_le hg_smooth hq.1 (mod_cast le_top) x
    · intro i hin
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_cexp_const_mul,
        norm_mul, norm_pow, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_exp]
      have hre : (π * I * z * (q x : ℂ)).re = -π * z.im * ‖x‖ ^ 2 := by
        have : (π * I * z * (q x : ℂ)) = ((π * ‖x‖ ^ 2 : ℝ) : ℂ) * (I * z) := by
          simp only [q]; push_cast; ring
        rw [this, Complex.re_ofReal_mul, Complex.I_mul_re]; ring
      rw [hre]
      have hp : (π * ‖z‖) ^ i ≤ (1 + π * ‖z‖) ^ n := by
        have hnn : 0 ≤ π * ‖z‖ := mul_nonneg Real.pi_pos.le (norm_nonneg z)
        calc (π * ‖z‖) ^ i ≤ (1 + π * ‖z‖) ^ i :=
              pow_le_pow_left₀ hnn (by linarith) i
          _ ≤ (1 + π * ‖z‖) ^ n := pow_le_pow_right₀ (by linarith) hin
      exact mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
    · intro i hi hin
      calc ‖iteratedFDeriv ℝ i q x‖ ≤ C * (1 + ‖x‖) ^ d := hq_bound i hin x
        _ ≤ (1 + C) * (1 + ‖x‖) ^ d := by gcongr; linarith
        _ ≤ ((1 + C) * (1 + ‖x‖) ^ d) ^ i :=
            le_self_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith)
              (one_le_pow₀ (by linarith [norm_nonneg x]))) (by omega)
  calc ‖iteratedFDeriv ℝ n (g ∘ q) x‖
      ≤ n.factorial * ((1 + π * ‖z‖) ^ n * Real.exp (-π * z.im * ‖x‖ ^ 2)) *
          ((1 + C) * (1 + ‖x‖) ^ d) ^ n := hderiv
    _ = (n.factorial * (1 + C) ^ n) * (1 + π * ‖z‖) ^ n * (1 + ‖x‖) ^ (d * n) *
          Real.exp (-π * z.im * ‖x‖ ^ 2) := by
        rw [mul_pow, ← pow_mul]; ring

private lemma poly_mul_exp_neg_quad_le (m : ℕ) {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    (1 + r) ^ m * Real.exp (-a * r ^ 2) ≤
      (2 : ℝ) ^ m * (1 + (m.factorial : ℝ) * a⁻¹ ^ m) := by
  have hpow : (1 + r) ^ m ≤ (2 : ℝ) ^ m * (1 + r ^ (2 * m)) := by
    rcases le_total r 1 with h1 | h1
    · have : (1 + r) ^ m ≤ (2 : ℝ) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      have : (1 : ℝ) ≤ 1 + r ^ (2 * m) := by linarith [pow_nonneg hr (2 * m)]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m]
    · have h1r : 1 + r ≤ 2 * r := by linarith
      have hrm : r ^ m ≤ r ^ (2 * m) := pow_le_pow_right₀ h1 (by omega)
      calc (1 + r) ^ m ≤ (2 * r) ^ m := pow_le_pow_left₀ (by linarith) h1r m
        _ = (2 : ℝ) ^ m * r ^ m := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ m * (1 + r ^ (2 * m)) := by gcongr; linarith
  have hexp_le1 : Real.exp (-a * r ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r])
  have hexp_pow : r ^ (2 * m) * Real.exp (-a * r ^ 2) ≤ (m.factorial : ℝ) * a⁻¹ ^ m := by
    have hfac := Real.pow_div_factorial_le_exp (a * r ^ 2) (by positivity) m
    have hmul : (a * r ^ 2) ^ m ≤ (m.factorial : ℝ) * Real.exp (a * r ^ 2) := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < m.factorial)).mp hfac
      linarith
    have hrewrite : (a * r ^ 2) ^ m = a ^ m * r ^ (2 * m) := by
      rw [mul_pow, ← pow_mul]
    rw [hrewrite] at hmul
    have h1 : a ^ m * (r ^ (2 * m) * Real.exp (-a * r ^ 2)) ≤ m.factorial := by
      have he : Real.exp (a * r ^ 2) * Real.exp (-a * r ^ 2) = 1 := by
        rw [← Real.exp_add]; simp
      calc a ^ m * (r ^ (2 * m) * Real.exp (-a * r ^ 2))
          = (a ^ m * r ^ (2 * m)) * Real.exp (-a * r ^ 2) := by ring
        _ ≤ ((m.factorial : ℝ) * Real.exp (a * r ^ 2)) * Real.exp (-a * r ^ 2) := by gcongr
        _ = m.factorial := by rw [mul_assoc, he, mul_one]
    have hap : 0 < a ^ m := pow_pos ha m
    calc r ^ (2 * m) * Real.exp (-a * r ^ 2)
        = (a ^ m)⁻¹ * (a ^ m * (r ^ (2 * m) * Real.exp (-a * r ^ 2))) := by field_simp
      _ ≤ (a ^ m)⁻¹ * m.factorial := by gcongr
      _ = (m.factorial : ℝ) * a⁻¹ ^ m := by rw [inv_pow]; ring
  calc (1 + r) ^ m * Real.exp (-a * r ^ 2)
      ≤ ((2 : ℝ) ^ m * (1 + r ^ (2 * m))) * Real.exp (-a * r ^ 2) := by gcongr
    _ = (2 : ℝ) ^ m * (Real.exp (-a * r ^ 2) + r ^ (2 * m) * Real.exp (-a * r ^ 2)) := by ring
    _ ≤ (2 : ℝ) ^ m * (1 + (m.factorial : ℝ) * a⁻¹ ^ m) := by gcongr

private lemma poly_mul_exp_neg_lin_le (m : ℕ) {lam r : ℝ} (hlam : 0 < lam) (hr : 0 ≤ r) :
    (1 + r) ^ m * Real.exp (-lam * r) ≤
      (2 : ℝ) ^ m * (1 + (m.factorial : ℝ) * lam⁻¹ ^ m) := by
  have hpow : (1 + r) ^ m ≤ (2 : ℝ) ^ m * (1 + r ^ m) := by
    rcases le_total r 1 with h1 | h1
    · have : (1 + r) ^ m ≤ (2 : ℝ) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      have : (1 : ℝ) ≤ 1 + r ^ m := by linarith [pow_nonneg hr m]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m]
    · have h1r : 1 + r ≤ 2 * r := by linarith
      calc (1 + r) ^ m ≤ (2 * r) ^ m := pow_le_pow_left₀ (by linarith) h1r m
        _ = (2 : ℝ) ^ m * r ^ m := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ m * (1 + r ^ m) := by gcongr; linarith
  have hexp_le1 : Real.exp (-lam * r) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hexp_pow : r ^ m * Real.exp (-lam * r) ≤ (m.factorial : ℝ) * lam⁻¹ ^ m := by
    have hfac := Real.pow_div_factorial_le_exp (lam * r) (by positivity) m
    have hmul : lam ^ m * r ^ m ≤ (m.factorial : ℝ) * Real.exp (lam * r) := by
      rw [← mul_pow]
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < m.factorial)).mp hfac
      linarith
    have h1 : lam ^ m * (r ^ m * Real.exp (-lam * r)) ≤ m.factorial := by
      have he : Real.exp (lam * r) * Real.exp (-lam * r) = 1 := by
        rw [← Real.exp_add]; simp
      calc lam ^ m * (r ^ m * Real.exp (-lam * r))
          = (lam ^ m * r ^ m) * Real.exp (-lam * r) := by ring
        _ ≤ ((m.factorial : ℝ) * Real.exp (lam * r)) * Real.exp (-lam * r) := by gcongr
        _ = m.factorial := by rw [mul_assoc, he, mul_one]
    have hlp : 0 < lam ^ m := pow_pos hlam m
    calc r ^ m * Real.exp (-lam * r)
        = (lam ^ m)⁻¹ * (lam ^ m * (r ^ m * Real.exp (-lam * r))) := by field_simp
      _ ≤ (lam ^ m)⁻¹ * m.factorial := by gcongr
      _ = (m.factorial : ℝ) * lam⁻¹ ^ m := by rw [inv_pow]; ring
  calc (1 + r) ^ m * Real.exp (-lam * r)
      ≤ ((2 : ℝ) ^ m * (1 + r ^ m)) * Real.exp (-lam * r) := by gcongr
    _ = (2 : ℝ) ^ m * (Real.exp (-lam * r) + r ^ m * Real.exp (-lam * r)) := by ring
    _ ≤ (2 : ℝ) ^ m * (1 + (m.factorial : ℝ) * lam⁻¹ ^ m) := by gcongr

private lemma contDiff_ofReal_norm_sq_E24 :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : E24 => ((‖y‖ ^ 2 : ℝ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (Function.hasTemperateGrowth_norm_sq E24).1

private lemma continuous_iteratedFDeriv_gaussian_E24 (i : ℕ) (x : E24) :
    Continuous (fun z : ℂ =>
      iteratedFDeriv ℝ i (fun y : E24 => cexp (π * I * z * ((‖y‖ ^ 2 : ℝ) : ℂ))) x) := by
  let F : ℂ × E24 → ℂ := fun p => cexp (π * I * p.1 * ((‖p.2‖ ^ 2 : ℝ) : ℂ))
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℂ × E24 => π * I * p.1) :=
      contDiff_const.mul contDiff_fst
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℂ × E24 => ((‖p.2‖ ^ 2 : ℝ) : ℂ)) :=
      contDiff_ofReal_norm_sq_E24.comp contDiff_snd
    exact Complex.contDiff_exp.comp (h1.mul h2)
  have heq : ∀ z : ℂ,
      iteratedFDeriv ℝ i (fun y : E24 => cexp (π * I * z * ((‖y‖ ^ 2 : ℝ) : ℂ))) x =
        (iteratedFDeriv ℝ i F (z, x)).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inr ℝ ℂ E24) := by
    intro z
    have hcomp : (fun y : E24 => cexp (π * I * z * ((‖y‖ ^ 2 : ℝ) : ℂ))) =
        F ∘ (fun y : E24 => (z, y)) := rfl
    rw [hcomp]
    have hshift := (ContinuousLinearMap.inr ℝ ℂ E24).iteratedFDeriv_comp_right
      (f := fun p : ℂ × E24 => F ((z, 0) + p)) (hF.comp (contDiff_const.add contDiff_id)) x (i := i)
    have htr : ∀ y : E24, F (z, y) = F ((z, 0) + ContinuousLinearMap.inr ℝ ℂ E24 y) := by
      intro y; simp
    have hfun : (F ∘ fun y : E24 => (z, y)) =
        (fun p : ℂ × E24 => F ((z, 0) + p)) ∘ ContinuousLinearMap.inr ℝ ℂ E24 := by
      ext y; exact htr y
    rw [hfun, hshift (mod_cast le_top)]
    have hadd := iteratedFDeriv_comp_add_left (𝕜 := ℝ) i (f := F) (z, (0 : E24))
      (ContinuousLinearMap.inr ℝ ℂ E24 x)
    simp only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] at hadd ⊢
    rw [hadd]
  simp_rw [heq]
  have hcontF : Continuous (fun z : ℂ => iteratedFDeriv ℝ i F (z, x)) :=
    (hF.continuous_iteratedFDeriv (mod_cast le_top)).comp (continuous_id.prodMk continuous_const)
  exact (ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _ : Fin i => ContinuousLinearMap.inr ℝ ℂ E24)).continuous.comp hcontF

/-- General Schwartz-class constructor for parametric Gaussian contour integrals on `ℝ²⁴`. -/
private lemma exists_schwartzMap_gaussianIntegral_E24
    {s : Set ℝ} (hs : MeasurableSet s)
    {h γ : ℝ → ℂ}
    (hh_meas : AEStronglyMeasurable h (volume.restrict s))
    (hγ_meas : AEStronglyMeasurable γ (volume.restrict s))
    (hγ_im : ∀ t ∈ s, 0 < (γ t).im)
    (h_unif : ∀ p q : ℕ,
      IntegrableOn (fun t => ‖h t‖ * (1 + π * ‖γ t‖) ^ p * (1 + ((γ t).im)⁻¹ ^ q)) s volume)
    (h_decay : ∃ (lam : ℝ) (w : ℝ → ℝ), 0 < lam ∧
      (∀ p : ℕ, IntegrableOn (fun t => w t * (1 + π * ‖γ t‖) ^ p) s volume) ∧
      ∀ t ∈ s, ∀ r : ℝ, 0 ≤ r →
        ‖h t‖ * Real.exp (-π * (γ t).im * r ^ 2) ≤ w t * Real.exp (-lam * r)) :
    ∃ f : 𝓢(E24, ℂ), ∀ x : E24, f x = ∫ t in s, h t * cexp (π * I * γ t * (‖x‖ ^ 2 : ℂ)) := by
  let F : E24 → ℂ := fun x => ∫ t in s, h t * cexp (π * I * γ t * ((‖x‖ ^ 2 : ℝ) : ℂ))
  let p : E24 → ℝ → FormalMultilinearSeries ℝ E24 ℂ := fun x t i =>
    h t • iteratedFDeriv ℝ i (fun y : E24 => cexp (π * I * γ t * ((‖y‖ ^ 2 : ℝ) : ℂ))) x
  have hbound_exists : ∀ i : ℕ, ∃ (d : ℕ) (K : ℝ), 0 < K ∧
      ∀ t ∈ s, ∀ x : E24,
        ‖p x t i‖ ≤ K * ‖h t‖ * (1 + π * ‖γ t‖) ^ i * (1 + ‖x‖) ^ (d * i) *
          Real.exp (-π * (γ t).im * ‖x‖ ^ 2) := by
    intro i
    obtain ⟨d, K, hK, hb⟩ := norm_iteratedFDeriv_gaussian_E24_le i
    refine ⟨d, K, hK, fun t ht x => ?_⟩
    simp only [p, norm_smul]
    have h1 := hb (γ t) (hγ_im t ht) x
    simp only [Complex.ofReal_pow] at h1 ⊢
    calc ‖h t‖ * ‖iteratedFDeriv ℝ i (fun y : E24 => cexp (π * I * γ t * (‖y‖ : ℂ) ^ 2)) x‖
        ≤ ‖h t‖ * (K * (1 + π * ‖γ t‖) ^ i * (1 + ‖x‖) ^ (d * i) *
            Real.exp (-π * (γ t).im * ‖x‖ ^ 2)) := by gcongr
      _ = K * ‖h t‖ * (1 + π * ‖γ t‖) ^ i * (1 + ‖x‖) ^ (d * i) *
            Real.exp (-π * (γ t).im * ‖x‖ ^ 2) := by ring
  choose d K hK hpb using hbound_exists
  let bound : ℕ → ℝ → ℝ := fun i t =>
    K i * ((2 : ℝ) ^ (d i * i) * (1 + ((d i * i).factorial : ℝ) * π⁻¹ ^ (d i * i))) *
      (‖h t‖ * (1 + π * ‖γ t‖) ^ i * (1 + ((γ t).im)⁻¹ ^ (d i * i)))
  have hFT : HasFTaylorSeriesUpToOn (⊤ : ℕ∞) F (fun x i => ∫ t in s, p x t i) Set.univ := by
    apply hasFTaylorSeriesUpToOn_integral_of_le_bound isOpen_univ (bound := bound)
    · intro x _ i _
      exact hh_meas.smul ((continuous_iteratedFDeriv_gaussian_E24 i x).comp_aestronglyMeasurable
        hγ_meas)
    · filter_upwards [ae_restrict_mem hs] with t ht x _ i _
      have h1 := hpb i t ht x
      have h2 := poly_mul_exp_neg_quad_le (d i * i)
        (mul_pos Real.pi_pos (hγ_im t ht)) (norm_nonneg x)
      have h3 : (1 + ((d i * i).factorial : ℝ) * (π * (γ t).im)⁻¹ ^ (d i * i)) ≤
          (1 + ((d i * i).factorial : ℝ) * π⁻¹ ^ (d i * i)) *
            (1 + ((γ t).im)⁻¹ ^ (d i * i)) := by
        rw [mul_inv, mul_pow]
        have hpos1 : 0 ≤ ((d i * i).factorial : ℝ) * π⁻¹ ^ (d i * i) := by positivity
        have hpos2 : 0 ≤ ((γ t).im)⁻¹ ^ (d i * i) :=
          pow_nonneg (inv_nonneg.mpr (hγ_im t ht).le) _
        nlinarith
      have hpref : 0 ≤ K i * ‖h t‖ * (1 + π * ‖γ t‖) ^ i := by
        have hKi := (hK i).le
        have hpi := Real.pi_pos.le
        positivity
      calc ‖p x t i‖
          ≤ K i * ‖h t‖ * (1 + π * ‖γ t‖) ^ i *
              ((1 + ‖x‖) ^ (d i * i) * Real.exp (-(π * (γ t).im) * ‖x‖ ^ 2)) := by
            simpa [neg_mul, mul_assoc] using h1
        _ ≤ K i * ‖h t‖ * (1 + π * ‖γ t‖) ^ i *
              ((2 : ℝ) ^ (d i * i) *
                (1 + ((d i * i).factorial : ℝ) * (π * (γ t).im)⁻¹ ^ (d i * i))) := by
            gcongr
        _ ≤ K i * ‖h t‖ * (1 + π * ‖γ t‖) ^ i *
              ((2 : ℝ) ^ (d i * i) *
                ((1 + ((d i * i).factorial : ℝ) * π⁻¹ ^ (d i * i)) *
                  (1 + ((γ t).im)⁻¹ ^ (d i * i)))) := by gcongr
        _ = bound i t := by simp only [bound]; ring
    · intro i _
      exact (h_unif i (d i * i)).const_mul _
    · filter_upwards [ae_restrict_mem hs] with t _
      have hsm : ContDiff ℝ (⊤ : ℕ∞)
          (fun y : E24 => h t * cexp (π * I * γ t * ((‖y‖ ^ 2 : ℝ) : ℂ))) :=
        contDiff_const.mul (Complex.contDiff_exp.comp
          (contDiff_const.mul contDiff_ofReal_norm_sq_E24))
      have hft := (hsm.contDiffOn (s := Set.univ)).ftaylorSeriesWithin uniqueDiffOn_univ
      refine hft.congr_series (fun i _ x _ => ?_)
      simp only [p, ftaylorSeriesWithin, iteratedFDerivWithin_univ]
      have hsmul : (fun y : E24 => h t * cexp (π * I * γ t * ((‖y‖ ^ 2 : ℝ) : ℂ))) =
          h t • (fun y : E24 => cexp (π * I * γ t * ((‖y‖ ^ 2 : ℝ) : ℂ))) := rfl
      have hsm1 : ContDiffAt ℝ i
          (fun y : E24 => cexp (π * I * γ t * ((‖y‖ ^ 2 : ℝ) : ℂ))) x :=
        ((Complex.contDiff_exp.comp
          (contDiff_const.mul contDiff_ofReal_norm_sq_E24)).of_le (mod_cast le_top)).contDiffAt
      rw [hsmul, iteratedFDeriv_const_smul_apply hsm1]
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) F := contDiffOn_univ.mp hFT.contDiffOn
  obtain ⟨lam, w, hlam, hw_int, hw_le⟩ := h_decay
  refine ⟨⟨F, hsmooth, fun k n => ?_⟩, fun x => by
    change F x = _
    simp only [F, Complex.ofReal_pow]⟩
  have hderiv_eq : ∀ x : E24, iteratedFDeriv ℝ n F x = ∫ t in s, p x t n := fun x => by
    have h := hFT.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := n) (mod_cast le_top)
      uniqueDiffOn_univ (Set.mem_univ x)
    simpa [iteratedFDerivWithin_univ] using h.symm
  let M : ℝ := K n * ((2 : ℝ) ^ (k + d n * n) *
    (1 + ((k + d n * n).factorial : ℝ) * lam⁻¹ ^ (k + d n * n)))
  refine ⟨M * ∫ t in s, w t * (1 + π * ‖γ t‖) ^ n, fun x => ?_⟩
  rw [hderiv_eq x]
  have hpt : ∀ t ∈ s,
      ‖x‖ ^ k * ‖p x t n‖ ≤ M * (w t * (1 + π * ‖γ t‖) ^ n) := by
    intro t ht
    have h1 := hpb n t ht x
    have h2 := hw_le t ht ‖x‖ (norm_nonneg x)
    have h3 := poly_mul_exp_neg_lin_le (k + d n * n) hlam (norm_nonneg x)
    have hxk : ‖x‖ ^ k ≤ (1 + ‖x‖) ^ k :=
      pow_le_pow_left₀ (norm_nonneg x) (by linarith) k
    have hkn : 0 ≤ K n := (hK n).le
    calc ‖x‖ ^ k * ‖p x t n‖
        ≤ (1 + ‖x‖) ^ k * (K n * ‖h t‖ * (1 + π * ‖γ t‖) ^ n * (1 + ‖x‖) ^ (d n * n) *
            Real.exp (-π * (γ t).im * ‖x‖ ^ 2)) := by gcongr
      _ = K n * (1 + π * ‖γ t‖) ^ n * (1 + ‖x‖) ^ (k + d n * n) *
            (‖h t‖ * Real.exp (-π * (γ t).im * ‖x‖ ^ 2)) := by rw [pow_add]; ring
      _ ≤ K n * (1 + π * ‖γ t‖) ^ n * (1 + ‖x‖) ^ (k + d n * n) *
            (w t * Real.exp (-lam * ‖x‖)) := by gcongr
      _ = K n * ((1 + ‖x‖) ^ (k + d n * n) * Real.exp (-lam * ‖x‖)) *
            (w t * (1 + π * ‖γ t‖) ^ n) := by ring
      _ ≤ K n * ((2 : ℝ) ^ (k + d n * n) *
            (1 + ((k + d n * n).factorial : ℝ) * lam⁻¹ ^ (k + d n * n))) *
            (w t * (1 + π * ‖γ t‖) ^ n) := by
          have hw_nn : 0 ≤ w t := by
            have h0 := hw_le t ht 0 le_rfl
            simp only [sq, mul_zero, Real.exp_zero, mul_one] at h0
            exact (norm_nonneg _).trans h0
          gcongr
      _ = M * (w t * (1 + π * ‖γ t‖) ^ n) := rfl
  have hint_norm : IntegrableOn (fun t => ‖p x t n‖) s volume := by
    refine Integrable.mono'
      ((h_unif n (d n * n)).const_mul
        (K n * ((2 : ℝ) ^ (d n * n) * (1 + ((d n * n).factorial : ℝ) * π⁻¹ ^ (d n * n)))))
      (hh_meas.smul ((continuous_iteratedFDeriv_gaussian_E24 n x).comp_aestronglyMeasurable
        hγ_meas)).norm ?_
    filter_upwards [ae_restrict_mem hs] with t ht
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have h1 := hpb n t ht x
    have h2 := poly_mul_exp_neg_quad_le (d n * n)
      (mul_pos Real.pi_pos (hγ_im t ht)) (norm_nonneg x)
    have h3 : (1 + ((d n * n).factorial : ℝ) * (π * (γ t).im)⁻¹ ^ (d n * n)) ≤
        (1 + ((d n * n).factorial : ℝ) * π⁻¹ ^ (d n * n)) *
          (1 + ((γ t).im)⁻¹ ^ (d n * n)) := by
      rw [mul_inv, mul_pow]
      have hpos1 : 0 ≤ ((d n * n).factorial : ℝ) * π⁻¹ ^ (d n * n) := by positivity
      have hpos2 : 0 ≤ ((γ t).im)⁻¹ ^ (d n * n) :=
        pow_nonneg (inv_nonneg.mpr (hγ_im t ht).le) _
      nlinarith
    have hpref : 0 ≤ K n * ‖h t‖ * (1 + π * ‖γ t‖) ^ n := by
      have hKn := (hK n).le
      have hpi := Real.pi_pos.le
      positivity
    calc ‖p x t n‖
        ≤ K n * ‖h t‖ * (1 + π * ‖γ t‖) ^ n *
            ((1 + ‖x‖) ^ (d n * n) * Real.exp (-(π * (γ t).im) * ‖x‖ ^ 2)) := by
          simpa [neg_mul, mul_assoc] using h1
      _ ≤ K n * ‖h t‖ * (1 + π * ‖γ t‖) ^ n *
            ((2 : ℝ) ^ (d n * n) *
              (1 + ((d n * n).factorial : ℝ) * (π * (γ t).im)⁻¹ ^ (d n * n))) := by gcongr
      _ ≤ K n * ‖h t‖ * (1 + π * ‖γ t‖) ^ n *
            ((2 : ℝ) ^ (d n * n) *
              ((1 + ((d n * n).factorial : ℝ) * π⁻¹ ^ (d n * n)) *
                (1 + ((γ t).im)⁻¹ ^ (d n * n)))) := by gcongr
      _ = (K n * ((2 : ℝ) ^ (d n * n) *
            (1 + ((d n * n).factorial : ℝ) * π⁻¹ ^ (d n * n)))) *
            (‖h t‖ * (1 + π * ‖γ t‖) ^ n * (1 + ((γ t).im)⁻¹ ^ (d n * n))) := by ring
  calc ‖x‖ ^ k * ‖∫ t in s, p x t n‖
      ≤ ‖x‖ ^ k * ∫ t in s, ‖p x t n‖ := by gcongr; exact norm_integral_le_integral_norm _
    _ = ∫ t in s, ‖x‖ ^ k * ‖p x t n‖ := (integral_const_mul _ _).symm
    _ ≤ ∫ t in s, M * (w t * (1 + π * ‖γ t‖) ^ n) := by
        refine setIntegral_mono_on (hint_norm.const_mul _) ((hw_int n).const_mul M) hs hpt
    _ = M * ∫ t in s, w t * (1 + π * ‖γ t‖) ^ n := integral_const_mul _ _

/-! #### 24D Gaussian Fourier transform, Fubini swap, and `s = 1 / t` substitution -/

private lemma fourier_gaussian_E24 {z : ℂ} (hz : 0 < z.im) (ξ : E24) :
    𝓕 (fun x : E24 => cexp (π * I * z * (‖x‖ ^ 2 : ℂ))) ξ =
      (z ^ 12)⁻¹ * cexp (π * I * (-1 / z) * (‖ξ‖ ^ 2 : ℂ)) := by
  have hb : 0 < (-((π : ℂ) * I * z)).re := by
    have : (-((π : ℂ) * I * z)).re = π * z.im := by
      rw [show -((π : ℂ) * I * z) = ((π : ℝ) : ℂ) * (-I * z) by ring,
        Complex.re_ofReal_mul]
      simp
    rw [this]
    exact mul_pos Real.pi_pos hz
  have h := fourier_gaussian_innerProductSpace (V := E24) hb ξ
  have hfin : Module.finrank ℝ E24 = 24 := by simp [E24]
  rw [hfin] at h
  have hfn : (fun v : E24 => cexp (-(-((π : ℂ) * I * z)) * (‖v‖ : ℂ) ^ 2)) =
      fun x : E24 => cexp (π * I * z * (‖x‖ ^ 2 : ℂ)) := by
    ext x; congr 1; ring
  rw [hfn] at h
  rw [h]
  have hzne : z ≠ 0 := by intro h0; simp [h0] at hz
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hdiv : (π : ℂ) / -((π : ℂ) * I * z) = I / z := by
    field_simp
    ring_nf
    simp
  have hI12 : (I : ℂ) ^ 12 = 1 := by
    calc (I : ℂ) ^ 12 = ((I : ℂ) ^ 4) ^ 3 := by ring
      _ = 1 ^ 3 := by rw [Complex.I_pow_four]
      _ = 1 := one_pow 3
  have hpow : ((π : ℂ) / -((π : ℂ) * I * z)) ^ (((24 : ℕ) : ℂ) / 2) = (z ^ 12)⁻¹ := by
    rw [hdiv, show ((24 : ℕ) : ℂ) / 2 = ((12 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast, div_pow,
      hI12, one_div]
  have hexp : -(π : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / -((π : ℂ) * I * z) =
      π * I * (-1 / z) * (‖ξ‖ ^ 2 : ℂ) := by
    field_simp
    ring_nf
    simp
  rw [hpow, hexp]

private lemma fourier_gaussianIntegral_E24
    {s : Set ℝ} (hs : MeasurableSet s)
    {h γ : ℝ → ℂ}
    (hh_meas : AEStronglyMeasurable h (volume.restrict s))
    (hγ_meas : AEStronglyMeasurable γ (volume.restrict s))
    (hγ_im : ∀ t ∈ s, 0 < (γ t).im)
    (hint : IntegrableOn (fun t => ‖h t‖ * ((γ t).im ^ 12)⁻¹) s volume) (ξ : E24) :
    𝓕 (fun x : E24 => ∫ t in s, h t * cexp (π * I * γ t * (‖x‖ ^ 2 : ℂ))) ξ =
      ∫ t in s, h t * (γ t ^ 12)⁻¹ * cexp (π * I * (-1 / γ t) * (‖ξ‖ ^ 2 : ℂ)) := by
  rw [Real.fourier_eq]
  let K : E24 → ℝ → ℂ := fun x t =>
    Real.fourierChar (-(inner ℝ x ξ)) • (h t * cexp (π * I * γ t * (‖x‖ ^ 2 : ℂ)))
  have hsmul : ∀ x : E24,
      Real.fourierChar (-(inner ℝ x ξ)) •
          (∫ t in s, h t * cexp (π * I * γ t * (‖x‖ ^ 2 : ℂ))) =
        ∫ t in s, K x t := fun x => by
    simp only [K, Circle.smul_def, smul_eq_mul]
    exact (integral_const_mul _ _).symm
  simp_rw [hsmul]
  have hK_norm : ∀ x : E24, ∀ t : ℝ,
      ‖K x t‖ = ‖h t‖ * Real.exp (-π * (γ t).im * ‖x‖ ^ 2) := by
    intro x t
    simp only [K, Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul,
      Complex.norm_exp]
    congr 2
    have : (π * I * γ t * (‖x‖ ^ 2 : ℂ)) = ((π * ‖x‖ ^ 2 : ℝ) : ℂ) * (I * γ t) := by
      push_cast; ring
    rw [this, Complex.re_ofReal_mul, Complex.I_mul_re]; ring
  have hK_meas : AEStronglyMeasurable (Function.uncurry K) (volume.prod (volume.restrict s)) := by
    have h1 : AEStronglyMeasurable (fun p : E24 × ℝ =>
        (Real.fourierChar (-(inner ℝ p.1 ξ)) : ℂ)) (volume.prod (volume.restrict s)) :=
      (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
        (continuous_inner.comp (continuous_fst.prodMk continuous_const)).neg)).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun p : E24 × ℝ => h p.2) (volume.prod (volume.restrict s)) :=
      hh_meas.comp_snd
    have h3 : AEStronglyMeasurable (fun p : E24 × ℝ =>
        cexp (π * I * γ p.2 * (‖p.1‖ ^ 2 : ℂ))) (volume.prod (volume.restrict s)) := by
      have hg : AEStronglyMeasurable (fun p : E24 × ℝ => γ p.2)
          (volume.prod (volume.restrict s)) := hγ_meas.comp_snd
      have hx : AEStronglyMeasurable (fun p : E24 × ℝ => (‖p.1‖ ^ 2 : ℂ))
          (volume.prod (volume.restrict s)) :=
        ((Complex.continuous_ofReal.comp (continuous_norm.comp continuous_fst)).pow
          2).aestronglyMeasurable
      exact Complex.continuous_exp.comp_aestronglyMeasurable ((hg.const_mul (π * I)).mul hx)
    change AEStronglyMeasurable (fun p : E24 × ℝ =>
      (Real.fourierChar (-(inner ℝ p.1 ξ)) : ℂ) *
        (h p.2 * cexp (π * I * γ p.2 * (‖p.1‖ ^ 2 : ℂ)))) (volume.prod (volume.restrict s))
    exact h1.mul (h2.mul h3)
  have hjoint : Integrable (Function.uncurry K) (volume.prod (volume.restrict s)) := by
    rw [integrable_prod_iff' hK_meas]
    constructor
    · filter_upwards [ae_restrict_mem hs] with t ht
      have hre : 0 < π * (γ t).im := mul_pos Real.pi_pos (hγ_im t ht)
      have hint_g :
          Integrable (fun x : E24 => ‖h t‖ * Real.exp (-(π * (γ t).im) * ‖x‖ ^ 2)) volume := by
        have hgauss := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E24)
          (b := ((π * (γ t).im : ℝ) : ℂ)) (by simpa using hre) 0 0
        have hgn : Integrable (fun x : E24 => Real.exp (-(π * (γ t).im) * ‖x‖ ^ 2)) volume := by
          refine hgauss.norm.congr (Filter.Eventually.of_forall fun x => ?_)
          simp only [zero_mul, add_zero, Complex.norm_exp]
          congr 1
          have : (-((π * (γ t).im : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2) =
              ((-(π * (γ t).im) * ‖x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
          rw [this, Complex.ofReal_re]
        exact hgn.const_mul ‖h t‖
      refine hint_g.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
      · change AEStronglyMeasurable (fun x : E24 =>
          (Real.fourierChar (-(inner ℝ x ξ)) : ℂ) *
            (h t * cexp (π * I * γ t * (‖x‖ ^ 2 : ℂ)))) volume
        have hc1 : Continuous (fun x : E24 => (Real.fourierChar (-(inner ℝ x ξ)) : ℂ)) :=
          continuous_subtype_val.comp (Real.continuous_fourierChar.comp
            (continuous_inner.comp (continuous_id.prodMk continuous_const)).neg)
        have hc2 : Continuous (fun x : E24 => h t * cexp (π * I * γ t * (‖x‖ ^ 2 : ℂ))) :=
          continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul ((Complex.continuous_ofReal.comp continuous_norm).pow 2)))
        exact (hc1.mul hc2).aestronglyMeasurable
      · simp only [Function.uncurry, hK_norm, neg_mul]; exact le_rfl
    · refine hint.congr ?_
      filter_upwards [ae_restrict_mem hs] with t ht
      have hre : 0 < π * (γ t).im := mul_pos Real.pi_pos (hγ_im t ht)
      have hfin : Module.finrank ℝ E24 = 24 := by simp [E24]
      have hgauss := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E24) hre
      rw [hfin] at hgauss
      have heval : ∫ x : E24, ‖K x t‖ = ‖h t‖ * ((γ t).im ^ 12)⁻¹ := by
        simp_rw [hK_norm, show ∀ x : E24, -π * (γ t).im * ‖x‖ ^ 2 = -(π * (γ t).im) * ‖x‖ ^ 2 by
          intro x; ring]
        rw [integral_const_mul, hgauss]
        have hpi : π ≠ 0 := Real.pi_ne_zero
        have him : (γ t).im ≠ 0 := (hγ_im t ht).ne'
        rw [show ((24 : ℕ) : ℝ) / 2 = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        congr 1
        field_simp
      exact heval.symm
  rw [integral_integral_swap hjoint]
  refine setIntegral_congr_fun hs fun t ht => ?_
  have h1 : (∫ x : E24, K x t) = h t * 𝓕 (fun x : E24 => cexp (π * I * γ t * (‖x‖ ^ 2 : ℂ))) ξ := by
    rw [Real.fourier_eq, ← integral_const_mul]
    congr 1; ext x
    simp only [K, Circle.smul_def, smul_eq_mul]
    ring
  rw [h1, fourier_gaussian_E24 (hγ_im t ht) ξ]
  ring

private lemma integral_Ioi_one_eq_Ioc_zero_one_inv (F : ℝ → ℂ) :
    ∫ s in Set.Ioi (1 : ℝ), F s = ∫ t in Set.Ioc (0 : ℝ) 1, (((t ^ 2)⁻¹ : ℝ) : ℂ) * F t⁻¹ := by
  have himg : Inv.inv '' Set.Ioo (0 : ℝ) 1 = Set.Ioi (1 : ℝ) := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
      exact one_lt_inv_iff₀.mpr ⟨hx0, hx1⟩
    · intro hy
      refine ⟨y⁻¹, ⟨inv_pos.mpr (zero_lt_one.trans hy), inv_lt_one_of_one_lt₀ hy⟩, inv_inv y⟩
  have hinv := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Set.Ioo (0 : ℝ) 1) (f := fun t : ℝ => t⁻¹) (f' := fun t : ℝ => -(t ^ 2)⁻¹)
    measurableSet_Ioo
    (fun t ht => (hasDerivAt_inv ht.1.ne').hasDerivWithinAt)
    (fun _ _ _ _ hxy => inv_injective hxy) F
  rw [himg] at hinv
  rw [hinv, MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  rw [abs_neg, abs_of_pos (inv_pos.mpr (pow_pos ht.1 2)), Complex.real_smul]

private lemma integral_Ioc_zero_one_eq_Ioi_one_inv (F : ℝ → ℂ) :
    ∫ t in Set.Ioc (0 : ℝ) 1, F t = ∫ s in Set.Ioi (1 : ℝ), (((s ^ 2)⁻¹ : ℝ) : ℂ) * F s⁻¹ := by
  have h := integral_Ioi_one_eq_Ioc_zero_one_inv (fun s => (((s ^ 2)⁻¹ : ℝ) : ℂ) * F s⁻¹)
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
  rw [inv_inv, inv_pow, inv_inv]
  push_cast
  field_simp

/-! #### Unit-semicircle contours and master Cauchy deformation theorem -/

private def gamma1 (α : ℝ) : ℂ := -cexp (-I * (α : ℂ))
private def gamma1' (α : ℝ) : ℂ := I * cexp (-I * (α : ℂ))
private def gamma2 (α : ℝ) : ℂ := cexp (I * (α : ℂ))
private def gamma2' (α : ℝ) : ℂ := I * cexp (I * (α : ℂ))

private lemma gamma1_eq (α : ℝ) :
    gamma1 α = ((-Real.cos α : ℝ) : ℂ) + (Real.sin α : ℂ) * I := by
  unfold gamma1
  rw [show -I * (α : ℂ) = ((-α : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
  have h1 : Complex.cos ((-α : ℝ) : ℂ) = (Real.cos α : ℂ) := by
    rw [← Complex.ofReal_cos, Real.cos_neg]
  have h2 : Complex.sin ((-α : ℝ) : ℂ) = -(Real.sin α : ℂ) := by
    rw [← Complex.ofReal_sin, Real.sin_neg, Complex.ofReal_neg]
  rw [h1, h2]
  push_cast
  ring

private lemma gamma2_eq (α : ℝ) :
    gamma2 α = (Real.cos α : ℂ) + (Real.sin α : ℂ) * I := by
  unfold gamma2
  rw [show I * (α : ℂ) = (α : ℂ) * I by ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma gamma1_re (α : ℝ) : (gamma1 α).re = -Real.cos α := by
  rw [gamma1_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im]
  ring

private lemma gamma1_im (α : ℝ) : (gamma1 α).im = Real.sin α := by
  rw [gamma1_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re]
  ring

private lemma gamma2_re (α : ℝ) : (gamma2 α).re = Real.cos α := by
  rw [gamma2_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im]
  ring

private lemma gamma2_im (α : ℝ) : (gamma2 α).im = Real.sin α := by
  rw [gamma2_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re]
  ring

private lemma norm_gamma1 (α : ℝ) : ‖gamma1 α‖ = 1 := by
  unfold gamma1
  rw [norm_neg, show -I * (α : ℂ) = ((-α : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_gamma1' (α : ℝ) : ‖gamma1' α‖ = 1 := by
  unfold gamma1'
  rw [norm_mul, Complex.norm_I, one_mul,
    show -I * (α : ℂ) = ((-α : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_gamma2 (α : ℝ) : ‖gamma2 α‖ = 1 := by
  unfold gamma2
  rw [show I * (α : ℂ) = (α : ℂ) * I by ring, Complex.norm_exp_ofReal_mul_I]

private lemma norm_gamma2' (α : ℝ) : ‖gamma2' α‖ = 1 := by
  unfold gamma2'
  rw [norm_mul, Complex.norm_I, one_mul, show I * (α : ℂ) = (α : ℂ) * I by ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma hasDerivAt_gamma1 (α : ℝ) : HasDerivAt gamma1 (gamma1' α) α := by
  have h1 : HasDerivAt (fun t : ℝ => -I * (t : ℂ)) (-I) α := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := α)).const_mul (-I)
  have h2 := h1.cexp.neg
  change HasDerivAt (fun t : ℝ => -cexp (-I * (t : ℂ))) (gamma1' α) α
  convert h2 using 1
  unfold gamma1'; ring

private lemma hasDerivAt_gamma2 (α : ℝ) : HasDerivAt gamma2 (gamma2' α) α := by
  have h1 : HasDerivAt (fun t : ℝ => I * (t : ℂ)) I α := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := α)).const_mul I
  have h2 := h1.cexp
  change HasDerivAt (fun t : ℝ => cexp (I * (t : ℂ))) (gamma2' α) α
  convert h2 using 1
  unfold gamma2'; ring

private lemma gamma1_pi_div_two : gamma1 (π / 2) = I := by
  rw [gamma1_eq, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp

private lemma gamma2_pi_div_two : gamma2 (π / 2) = I := by
  rw [gamma2_eq, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp

private lemma neg_one_div_gamma1 (α : ℝ) : -1 / gamma1 α = gamma2 α := by
  unfold gamma1 gamma2
  rw [div_neg, neg_div, neg_neg, one_div, ← Complex.exp_neg]
  congr 1; ring

private lemma neg_one_div_gamma2 (α : ℝ) : -1 / gamma2 α = gamma1 α := by
  unfold gamma1 gamma2
  rw [neg_div, one_div, ← Complex.exp_neg]
  congr 2; ring

private lemma gamma1'_mul_inv_pow_twelve (α : ℝ) :
    gamma1' α * (gamma1 α ^ 12)⁻¹ = gamma2 α ^ 10 * gamma2' α := by
  unfold gamma1 gamma1' gamma2 gamma2'
  have h12 : (-cexp (-I * (α : ℂ))) ^ 12 = cexp (-12 * I * (α : ℂ)) := by
    rw [neg_pow, show (-1 : ℂ) ^ 12 = 1 by norm_num, one_mul, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  rw [h12, ← Complex.exp_neg, ← Complex.exp_nat_mul]
  calc I * cexp (-I * (α : ℂ)) * cexp (-(-12 * I * (α : ℂ)))
      = I * (cexp (-I * (α : ℂ)) * cexp (12 * I * (α : ℂ))) := by ring_nf
    _ = I * cexp (11 * I * (α : ℂ)) := by rw [← Complex.exp_add]; congr 2; ring
    _ = cexp ((10 : ℕ) * (I * (α : ℂ))) * (I * cexp (I * (α : ℂ))) := by
        rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring

private lemma gamma2'_mul_inv_pow_twelve (α : ℝ) :
    gamma2' α * (gamma2 α ^ 12)⁻¹ = gamma1 α ^ 10 * gamma1' α := by
  unfold gamma1 gamma1' gamma2 gamma2'
  have h12 : cexp (I * (α : ℂ)) ^ 12 = cexp (12 * I * (α : ℂ)) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h10 : (-cexp (-I * (α : ℂ))) ^ 10 = cexp (-10 * I * (α : ℂ)) := by
    rw [neg_pow, show (-1 : ℂ) ^ 10 = 1 by norm_num, one_mul, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  rw [h12, h10, ← Complex.exp_neg]
  calc I * cexp (I * (α : ℂ)) * cexp (-(12 * I * (α : ℂ)))
      = I * (cexp (I * (α : ℂ)) * cexp (-(12 * I * (α : ℂ)))) := by ring
    _ = I * cexp (-11 * I * (α : ℂ)) := by rw [← Complex.exp_add]; congr 2; ring
    _ = cexp (-10 * I * (α : ℂ)) * (I * cexp (-I * (α : ℂ))) := by
        rw [mul_left_comm, ← Complex.exp_add]; congr 2; ring

private lemma negConj_gamma1 (α : ℝ) : -(starRingEnd ℂ (gamma1 α)) = gamma2 α := by
  rw [gamma1_eq, gamma2_eq]
  simp only [map_add, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

private lemma conj_gamma1' (α : ℝ) : starRingEnd ℂ (gamma1' α) = -gamma2' α := by
  unfold gamma1' gamma2'
  rw [map_mul, Complex.conj_I, ← Complex.exp_conj]
  simp

private lemma gamma1_im_pos {α : ℝ} (h0 : 0 < α) (hpi : α ≤ π / 2) : 0 < (gamma1 α).im := by
  rw [gamma1_im]
  exact Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])

private lemma gamma2_im_pos {α : ℝ} (h0 : 0 < α) (hpi : α ≤ π / 2) : 0 < (gamma2 α).im := by
  rw [gamma2_im]
  exact Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])

private lemma im_neg_inv_eq (z : ℂ) : (-1 / z).im = z.im / Complex.normSq z := by
  rw [neg_div, one_div, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]

private lemma im_neg_inv_of_abs_le {u ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ π / 2)
    (hu : |u| ≤ 1 - Real.cos ε) :
    1 / 2 ≤ (-1 / ((u : ℂ) + (Real.sin ε : ℂ) * I)).im ∧
      1 / (2 * ε) ≤ (-1 / ((u : ℂ) + (Real.sin ε : ℂ) * I)).im := by
  have hsin_pos : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith [Real.pi_pos])
  have hsin_le1 : Real.sin ε ≤ 1 := Real.sin_le_one ε
  have hsin_le : Real.sin ε ≤ ε := Real.sin_le hε0.le
  have hcos_nn : 0 ≤ Real.cos ε := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hε⟩
  have hcos_le1 : Real.cos ε ≤ 1 := Real.cos_le_one ε
  set z : ℂ := (u : ℂ) + (Real.sin ε : ℂ) * I
  have hzim : z.im = Real.sin ε := by
    simp only [z, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re]
    ring
  have hzre : z.re = u := by
    simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im]
    ring
  have hnsq : Complex.normSq z = u ^ 2 + Real.sin ε ^ 2 := by
    rw [Complex.normSq_apply, hzre, hzim]; ring
  have hu2 : u ^ 2 ≤ (1 - Real.cos ε) ^ 2 := by
    rw [← sq_abs u]
    exact pow_le_pow_left₀ (abs_nonneg u) hu 2
  have hnsq_le : Complex.normSq z ≤ 2 * (1 - Real.cos ε) := by
    rw [hnsq]
    have htrig := Real.sin_sq_add_cos_sq ε
    nlinarith
  have hnsq_pos : 0 < Complex.normSq z := by
    rw [hnsq]; nlinarith [sq_nonneg u, sq_pos_of_pos hsin_pos]
  have h1c_pos : 0 < 1 - Real.cos ε := by linarith
  have hge : (1 + Real.cos ε) / (2 * Real.sin ε) ≤ (-1 / z).im := by
    rw [im_neg_inv_eq, hzim]
    have heq : Real.sin ε / (2 * (1 - Real.cos ε)) = (1 + Real.cos ε) / (2 * Real.sin ε) := by
      have htrig := Real.sin_sq_add_cos_sq ε
      field_simp
      nlinarith
    rw [← heq]
    exact div_le_div_of_nonneg_left hsin_pos.le hnsq_pos hnsq_le
  have hlow : 1 / (2 * Real.sin ε) ≤ (1 + Real.cos ε) / (2 * Real.sin ε) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  constructor
  · have h1 : (1 / 2 : ℝ) ≤ 1 / (2 * Real.sin ε) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    exact h1.trans (hlow.trans hge)
  · have h2 : 1 / (2 * ε) ≤ 1 / (2 * Real.sin ε) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    exact h2.trans (hlow.trans hge)

private lemma im_neg_inv_gamma1_add_one {α : ℝ} (h0 : 0 < α) (hpi : α ≤ π / 2) :
    1 / 2 ≤ (-1 / (gamma1 α + 1)).im ∧ 1 / (2 * α) ≤ (-1 / (gamma1 α + 1)).im := by
  have heq : gamma1 α + 1 = ((1 - Real.cos α : ℝ) : ℂ) + (Real.sin α : ℂ) * I := by
    rw [gamma1_eq]; push_cast; ring
  rw [heq]
  have hcos_le1 : Real.cos α ≤ 1 := Real.cos_le_one α
  exact im_neg_inv_of_abs_le h0 hpi (by rw [abs_of_nonneg (by linarith)])

private lemma im_neg_inv_gamma2_sub_one {α : ℝ} (h0 : 0 < α) (hpi : α ≤ π / 2) :
    1 / 2 ≤ (-1 / (gamma2 α - 1)).im ∧ 1 / (2 * α) ≤ (-1 / (gamma2 α - 1)).im := by
  have heq : gamma2 α - 1 = ((Real.cos α - 1 : ℝ) : ℂ) + (Real.sin α : ℂ) * I := by
    rw [gamma2_eq]; push_cast; ring
  rw [heq]
  have hcos_le1 : Real.cos α ≤ 1 := Real.cos_le_one α
  exact im_neg_inv_of_abs_le h0 hpi (by rw [abs_of_nonpos (by linarith)]; linarith)

private lemma cexp_pi_I_sub_two (r : ℝ) :
    cexp (-π * I * (r ^ 2 : ℂ)) + cexp (π * I * (r ^ 2 : ℂ)) - 2 =
      -4 * ((Real.sin (π * r ^ 2 / 2) : ℝ) : ℂ) ^ 2 := by
  set θ : ℂ := ((π * r ^ 2 / 2 : ℝ) : ℂ)
  have hsin : ((Real.sin (π * r ^ 2 / 2) : ℝ) : ℂ) =
      (cexp (-θ * I) - cexp (θ * I)) * I / 2 := by
    rw [Complex.ofReal_sin, Complex.sin]
  rw [hsin]
  have hsq : -4 * (((cexp (-θ * I) - cexp (θ * I)) * I / 2) ^ 2) =
      (cexp (-θ * I) - cexp (θ * I)) ^ 2 := by
    ring_nf; simp only [Complex.I_sq]; ring
  rw [hsq, sub_sq, pow_two (cexp (-θ * I)), pow_two (cexp (θ * I)),
    ← Complex.exp_add, ← Complex.exp_add, mul_assoc (2 : ℂ), ← Complex.exp_add]
  have h0 : -θ * I + θ * I = 0 := by ring
  have hm : -θ * I + -θ * I = -π * I * (r ^ 2 : ℂ) := by simp only [θ]; push_cast; ring
  have hp : θ * I + θ * I = π * I * (r ^ 2 : ℂ) := by simp only [θ]; push_cast; ring
  rw [h0, Complex.exp_zero, hm, hp]
  ring

private lemma tendsto_intervalIntegral_Ioc_left {b : ℝ} (hb : 0 < b) {F : ℝ → ℂ}
    (hF : IntegrableOn F (Set.Ioc 0 b) volume) :
    Filter.Tendsto (fun ε : ℝ => ∫ t in ε..b, F t) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ t in Set.Ioc 0 b, F t)) := by
  have hEq : (fun ε : ℝ => ∫ t in ε..b, F t) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      (fun ε : ℝ => ∫ t in Set.Ioc 0 b, (Set.Ioc ε b).indicator F t) := by
    filter_upwards [Ioo_mem_nhdsGT hb] with ε hε
    rw [intervalIntegral.integral_of_le hε.2.le,
      MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left hε.1.le)]
  rw [Filter.tendsto_congr' hEq]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun t => ‖F t‖)
    (Filter.Eventually.of_forall fun ε =>
      hF.aestronglyMeasurable.indicator measurableSet_Ioc)
    (Filter.Eventually.of_forall fun ε =>
      Filter.Eventually.of_forall fun t => norm_indicator_le_norm_self F t)
    hF.norm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT ht.1] with ε hε
  exact (Set.indicator_of_mem (show t ∈ Set.Ioc ε b from ⟨hε.2, ht.2⟩) F).symm

private lemma tendsto_intervalIntegral_Ioi_right (a : ℝ) {F : ℝ → ℂ}
    (hF : IntegrableOn F (Set.Ioi a) volume) :
    Filter.Tendsto (fun T : ℝ => ∫ t in a..T, F t) Filter.atTop
      (nhds (∫ t in Set.Ioi a, F t)) := by
  have hEq : (fun T : ℝ => ∫ t in a..T, F t) =ᶠ[Filter.atTop]
      (fun T : ℝ => ∫ t in Set.Ioi a, (Set.Ioc a T).indicator F t) := by
    filter_upwards [Filter.eventually_ge_atTop a] with T hT
    rw [intervalIntegral.integral_of_le hT,
      MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self]
  rw [Filter.tendsto_congr' hEq]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun t => ‖F t‖)
    (Filter.Eventually.of_forall fun T =>
      hF.aestronglyMeasurable.indicator measurableSet_Ioc)
    (Filter.Eventually.of_forall fun T =>
      Filter.Eventually.of_forall fun t => norm_indicator_le_norm_self F t)
    hF.norm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop t] with T hT
  exact (Set.indicator_of_mem (show t ∈ Set.Ioc a T from ⟨ht, hT⟩) F).symm

/-- Master finite-cutoff Cauchy contour deformation identity for any holomorphic quadruple
`(g₁, g₂, g₃, g₄)` on `upperHalfPlaneSet` satisfying `g₁ + g₂ - 2 g₃ = 2 g₄` and
`g₁(z - 1) = g₂(z + 1) = g₃(z)`. -/
private lemma finite_contour_identity
    {g₁ g₂ g₃ g₄ : ℂ → ℂ}
    (hg₃ : DifferentiableOn ℂ g₃ upperHalfPlaneSet)
    (hrel : ∀ z ∈ upperHalfPlaneSet, g₁ z + g₂ z - 2 * g₃ z = 2 * g₄ z)
    (hshift1 : ∀ z ∈ upperHalfPlaneSet, g₁ (z - 1) = g₃ z)
    (hshift2 : ∀ z ∈ upperHalfPlaneSet, g₂ (z + 1) = g₃ z)
    (r : ℝ) {ε T : ℝ} (hε0 : 0 < ε) (hε : ε < π / 2) (hT : 1 < T) :
    (∫ α in ε..(π / 2), g₁ (gamma1 α) * cexp (π * I * (r ^ 2 : ℂ) * gamma1 α) * gamma1' α) +
    (∫ α in ε..(π / 2), g₂ (gamma2 α) * cexp (π * I * (r ^ 2 : ℂ) * gamma2 α) * gamma2' α) -
    2 * (∫ t in Real.sin ε..(1 : ℝ),
      g₃ (I * (t : ℂ)) * cexp (π * I * (r ^ 2 : ℂ) * (I * (t : ℂ))) * I) +
    2 * (∫ t in (1 : ℝ)..T,
      g₄ (I * (t : ℂ)) * cexp (π * I * (r ^ 2 : ℂ) * (I * (t : ℂ))) * I) =
    (-4 * ((Real.sin (π * r ^ 2 / 2) : ℝ) : ℂ) ^ 2 * I) *
      (∫ t in Real.sin ε..T,
        g₃ (I * (t : ℂ)) * cexp (π * I * (r ^ 2 : ℂ) * (I * (t : ℂ)))) +
    (∫ u in (0 : ℝ)..1,
      (g₃ ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (r ^ 2 : ℂ)) -
        g₃ ((u : ℂ) - 1 + (T : ℂ) * I)) *
        cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))) -
    cexp (-π * I * (r ^ 2 : ℂ)) *
      (∫ u in (0 : ℝ)..(1 - Real.cos ε),
        g₃ ((u : ℂ) + (Real.sin ε : ℂ) * I) *
          cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (Real.sin ε : ℂ) * I))) +
    cexp (π * I * (r ^ 2 : ℂ)) *
      (∫ u in (-(1 - Real.cos ε))..(0 : ℝ),
        g₃ ((u : ℂ) + (Real.sin ε : ℂ) * I) *
          cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (Real.sin ε : ℂ) * I))) := by
  let E : ℂ → ℂ := fun z => cexp (π * I * (r ^ 2 : ℂ) * z)
  let f₁ : ℂ → ℂ := fun z => g₁ z * E z
  let f₂ : ℂ → ℂ := fun z => g₂ z * E z
  let f₃ : ℂ → ℂ := fun z => g₃ z * E z
  let f₄ : ℂ → ℂ := fun z => g₄ z * E z
  have hf₃_diff : DifferentiableOn ℂ f₃ upperHalfPlaneSet :=
    hg₃.mul ((differentiable_const _).mul differentiable_id).cexp.differentiableOn
  obtain ⟨H₃, hH₃⟩ := exists_hasDerivAt_on_upperHalfPlaneSet hf₃_diff
  let H₁ : ℂ → ℂ := fun z => E (-1) * H₃ (z + 1)
  let H₂ : ℂ → ℂ := fun z => E 1 * H₃ (z - 1)
  let H₄ : ℂ → ℂ := fun z => (H₁ z + H₂ z - 2 * H₃ z) / 2
  have hg1_eq : ∀ z ∈ upperHalfPlaneSet, g₁ z = g₃ (z + 1) := fun z hz => by
    have hz1 : z + 1 ∈ upperHalfPlaneSet := by simpa [upperHalfPlaneSet] using hz
    have h := hshift1 (z + 1) hz1
    simpa using h
  have hg2_eq : ∀ z ∈ upperHalfPlaneSet, g₂ z = g₃ (z - 1) := fun z hz => by
    have hz1 : z - 1 ∈ upperHalfPlaneSet := by simpa [upperHalfPlaneSet] using hz
    have h := hshift2 (z - 1) hz1
    simpa using h
  have hH₁ : ∀ z ∈ upperHalfPlaneSet, HasDerivAt H₁ (f₁ z) z := by
    intro z hz
    have hz1 : z + 1 ∈ upperHalfPlaneSet := by simpa [upperHalfPlaneSet] using hz
    have hc : HasDerivAt (fun w => H₃ (w + 1)) (f₃ (z + 1)) z := by
      have h := (hH₃ (z + 1) hz1).comp z ((hasDerivAt_id z).add_const (1 : ℂ))
      rw [mul_one] at h
      exact h
    have hm := hc.const_mul (E (-1))
    convert hm using 1
    simp only [f₁, f₃, E, hg1_eq z hz]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2; ring
  have hH₂ : ∀ z ∈ upperHalfPlaneSet, HasDerivAt H₂ (f₂ z) z := by
    intro z hz
    have hz1 : z - 1 ∈ upperHalfPlaneSet := by simpa [upperHalfPlaneSet] using hz
    have hc : HasDerivAt (fun w => H₃ (w - 1)) (f₃ (z - 1)) z := by
      have h := (hH₃ (z - 1) hz1).comp z ((hasDerivAt_id z).sub_const (1 : ℂ))
      rw [mul_one] at h
      exact h
    have hm := hc.const_mul (E 1)
    convert hm using 1
    simp only [f₂, f₃, E, hg2_eq z hz]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2; ring
  have hH₄ : ∀ z ∈ upperHalfPlaneSet, HasDerivAt H₄ (f₄ z) z := by
    intro z hz
    have hd := (((hH₁ z hz).add (hH₂ z hz)).sub ((hH₃ z hz).const_mul 2)).div_const 2
    convert hd using 1
    simp only [f₁, f₂, f₃, f₄]
    have hr := hrel z hz
    have hmul : (g₁ z + g₂ z - 2 * g₃ z) * E z = 2 * g₄ z * E z := by rw [hr]
    linear_combination -hmul / 2
  have hsin_pos : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith [Real.pi_pos])
  have hsin_le1 : Real.sin ε ≤ 1 := Real.sin_le_one ε
  have hJ₁ : ∫ α in ε..(π / 2), f₁ (gamma1 α) * gamma1' α = H₁ I - H₁ (gamma1 ε) := by
    rw [← gamma1_pi_div_two]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := H₁ ∘ gamma1) (fun α hα => ?_) ?_
    · rw [Set.uIcc_of_le hε.le] at hα
      have hmem : gamma1 α ∈ upperHalfPlaneSet :=
        gamma1_im_pos (lt_of_lt_of_le hε0 hα.1) hα.2
      exact ((hH₁ (gamma1 α) hmem).scomp α (hasDerivAt_gamma1 α)).congr_deriv
        (by rw [smul_eq_mul, mul_comm])
    · refine ContinuousOn.intervalIntegrable ?_
      have hg1_cont : ContinuousOn f₁ upperHalfPlaneSet := by
        refine (ContinuousOn.congr (f := fun z => g₃ (z + 1) * E z) ?_ (fun z hz => by
          simp only [f₁, hg1_eq z hz]))
        exact (hg₃.continuousOn.comp (continuous_id.add continuous_const).continuousOn
          (fun z hz => by simpa [upperHalfPlaneSet] using hz)).mul
          ((continuous_const.mul continuous_id).cexp.continuousOn)
      have hsub : Set.MapsTo gamma1 (Set.uIcc ε (π / 2)) upperHalfPlaneSet := fun α hα => by
        rw [Set.uIcc_of_le hε.le] at hα
        exact gamma1_im_pos (lt_of_lt_of_le hε0 hα.1) hα.2
      have hγ1_cont : Continuous gamma1 :=
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).neg
      have hγ1'_cont : Continuous gamma1' :=
        continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))
      exact (hg1_cont.comp hγ1_cont.continuousOn hsub).mul hγ1'_cont.continuousOn
  have hJ₂ : ∫ α in ε..(π / 2), f₂ (gamma2 α) * gamma2' α = H₂ I - H₂ (gamma2 ε) := by
    rw [← gamma2_pi_div_two]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := H₂ ∘ gamma2) (fun α hα => ?_) ?_
    · rw [Set.uIcc_of_le hε.le] at hα
      have hmem : gamma2 α ∈ upperHalfPlaneSet :=
        gamma2_im_pos (lt_of_lt_of_le hε0 hα.1) hα.2
      exact ((hH₂ (gamma2 α) hmem).scomp α (hasDerivAt_gamma2 α)).congr_deriv
        (by rw [smul_eq_mul, mul_comm])
    · refine ContinuousOn.intervalIntegrable ?_
      have hg2_cont : ContinuousOn f₂ upperHalfPlaneSet := by
        refine (ContinuousOn.congr (f := fun z => g₃ (z - 1) * E z) ?_ (fun z hz => by
          simp only [f₂, hg2_eq z hz]))
        exact (hg₃.continuousOn.comp (continuous_id.sub continuous_const).continuousOn
          (fun z hz => by simpa [upperHalfPlaneSet] using hz)).mul
          ((continuous_const.mul continuous_id).cexp.continuousOn)
      have hsub : Set.MapsTo gamma2 (Set.uIcc ε (π / 2)) upperHalfPlaneSet := fun α hα => by
        rw [Set.uIcc_of_le hε.le] at hα
        exact gamma2_im_pos (lt_of_lt_of_le hε0 hα.1) hα.2
      have hγ2_cont : Continuous gamma2 :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      have hγ2'_cont : Continuous gamma2' :=
        continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))
      exact (hg2_cont.comp hγ2_cont.continuousOn hsub).mul hγ2'_cont.continuousOn
  have hvert : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      ∀ {F H : ℂ → ℂ}, (∀ z ∈ upperHalfPlaneSet, HasDerivAt H (F z) z) →
        ContinuousOn F upperHalfPlaneSet →
        ∫ t in a..b, F (I * (t : ℂ)) * I = H (I * (b : ℂ)) - H (I * (a : ℂ)) := by
    intro a b ha hab F H hH hFcont
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => H (I * (t : ℂ)))
      (fun t ht => ?_) ?_
    · rw [Set.uIcc_of_le hab] at ht
      have hmem : I * (t : ℂ) ∈ upperHalfPlaneSet := by
        simpa [upperHalfPlaneSet] using lt_of_lt_of_le ha ht.1
      have hlin : HasDerivAt (fun u : ℝ => I * (u : ℂ)) I t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul I
      exact ((hH (I * (t : ℂ)) hmem).scomp t hlin).congr_deriv (by rw [smul_eq_mul, mul_comm])
    · refine ContinuousOn.intervalIntegrable ?_
      have hsub : Set.MapsTo (fun t : ℝ => I * (t : ℂ)) (Set.uIcc a b) upperHalfPlaneSet := by
        intro t ht
        rw [Set.uIcc_of_le hab] at ht
        simpa [upperHalfPlaneSet] using lt_of_lt_of_le ha ht.1
      exact (hFcont.comp (continuous_const.mul Complex.continuous_ofReal).continuousOn hsub).mul
        continuousOn_const
  have hJ₃ : ∫ t in Real.sin ε..(1 : ℝ), f₃ (I * (t : ℂ)) * I =
      H₃ I - H₃ (I * (Real.sin ε : ℂ)) := by
    simpa using hvert hsin_pos hsin_le1 hH₃ hf₃_diff.continuousOn
  have hJ₃T : ∫ t in Real.sin ε..T, f₃ (I * (t : ℂ)) * I =
      H₃ (I * (T : ℂ)) - H₃ (I * (Real.sin ε : ℂ)) :=
    hvert hsin_pos (hsin_le1.trans hT.le) hH₃ hf₃_diff.continuousOn
  have hf₄_cont : ContinuousOn f₄ upperHalfPlaneSet := by
    have heq : Set.EqOn f₄ (fun z => (g₃ (z + 1) + g₃ (z - 1) - 2 * g₃ z) * E z / 2)
        upperHalfPlaneSet := fun z hz => by
      simp only [f₄]
      have hr := hrel z hz
      rw [hg1_eq z hz, hg2_eq z hz] at hr
      linear_combination -hr * E z / 2
    refine ContinuousOn.congr ?_ heq
    have hc1 : ContinuousOn (fun z => g₃ (z + 1)) upperHalfPlaneSet :=
      hg₃.continuousOn.comp (continuous_id.add continuous_const).continuousOn
        (fun z hz => by simpa [upperHalfPlaneSet] using hz)
    have hc2 : ContinuousOn (fun z => g₃ (z - 1)) upperHalfPlaneSet :=
      hg₃.continuousOn.comp (continuous_id.sub continuous_const).continuousOn
        (fun z hz => by simpa [upperHalfPlaneSet] using hz)
    exact (((hc1.add hc2).sub (continuousOn_const.mul hg₃.continuousOn)).mul
      ((continuous_const.mul continuous_id).cexp.continuousOn)).div_const 2
  have hJ₄ : ∫ t in (1 : ℝ)..T, f₄ (I * (t : ℂ)) * I = H₄ (I * (T : ℂ)) - H₄ I := by
    simpa using hvert zero_lt_one hT.le hH₄ hf₄_cont
  have hhoriz : ∀ (a b y : ℝ), 0 < y →
      ∫ u in a..b, f₃ ((u : ℂ) + (y : ℂ) * I) =
        H₃ ((b : ℂ) + (y : ℂ) * I) - H₃ ((a : ℂ) + (y : ℂ) * I) := by
    intro a b y hy
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ => H₃ ((u : ℂ) + (y : ℂ) * I)) (fun u _ => ?_) ?_
    · have hmem : (u : ℂ) + (y : ℂ) * I ∈ upperHalfPlaneSet := by
        simpa [upperHalfPlaneSet] using hy
      have hlin : HasDerivAt (fun x : ℝ => (x : ℂ) + (y : ℂ) * I) 1 u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).add_const ((y : ℂ) * I)
      have h := (hH₃ ((u : ℂ) + (y : ℂ) * I) hmem).scomp u hlin
      rw [one_smul] at h
      exact h
    · refine ContinuousOn.intervalIntegrable ?_
      exact hf₃_diff.continuousOn.comp
        (Complex.continuous_ofReal.add continuous_const).continuousOn
        (fun u _ => by simpa [upperHalfPlaneSet] using hy)
  have hT_pos : 0 < T := zero_lt_one.trans hT
  have htop1 : ∫ u in (0 : ℝ)..1, f₃ ((u : ℂ) + (T : ℂ) * I) =
      H₃ (I * (T : ℂ) + 1) - H₃ (I * (T : ℂ)) := by
    simpa [add_comm, mul_comm] using hhoriz 0 1 T hT_pos
  have htop2 : ∫ u in (0 : ℝ)..1, f₃ ((u : ℂ) - 1 + (T : ℂ) * I) =
      H₃ (I * (T : ℂ)) - H₃ (I * (T : ℂ) - 1) := by
    have h := hhoriz (-1) 0 T hT_pos
    have hsh := intervalIntegral.integral_comp_sub_right
      (f := fun u : ℝ => f₃ ((u : ℂ) + (T : ℂ) * I)) (a := (0 : ℝ)) (b := 1) (d := 1)
    simp only [sub_self, zero_sub] at hsh
    rw [← hsh] at h
    convert h using 1
    · refine intervalIntegral.integral_congr fun u _ => ?_
      simp [sub_add_eq_add_sub]
    · simp only [Complex.ofReal_zero, zero_add, Complex.ofReal_neg, Complex.ofReal_one]
      congr 1 <;> ring_nf
  have hbot1 : ∫ u in (0 : ℝ)..(1 - Real.cos ε), f₃ ((u : ℂ) + (Real.sin ε : ℂ) * I) =
      H₃ (gamma1 ε + 1) - H₃ (I * (Real.sin ε : ℂ)) := by
    rw [hhoriz 0 (1 - Real.cos ε) (Real.sin ε) hsin_pos]
    congr 1 <;> congr 1
    · rw [gamma1_eq]
      simp only [Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_one]
      ring
    · simp [mul_comm]
  have hbot2 : ∫ u in (-(1 - Real.cos ε))..(0 : ℝ), f₃ ((u : ℂ) + (Real.sin ε : ℂ) * I) =
      H₃ (I * (Real.sin ε : ℂ)) - H₃ (gamma2 ε - 1) := by
    rw [hhoriz (-(1 - Real.cos ε)) 0 (Real.sin ε) hsin_pos]
    congr 1 <;> congr 1
    · simp [mul_comm]
    · rw [gamma2_eq]
      simp only [Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_one]
      ring
  have htop_comb : ∫ u in (0 : ℝ)..1,
      (g₃ ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (r ^ 2 : ℂ)) -
        g₃ ((u : ℂ) - 1 + (T : ℂ) * I)) *
        cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I)) =
      E (-1) * (H₃ (I * (T : ℂ) + 1) - H₃ (I * (T : ℂ))) +
        E 1 * (H₃ (I * (T : ℂ) - 1) - H₃ (I * (T : ℂ))) := by
    have hsplit : ∀ u : ℝ,
        (g₃ ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (r ^ 2 : ℂ)) -
          g₃ ((u : ℂ) - 1 + (T : ℂ) * I)) *
          cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I)) =
        E (-1) * f₃ ((u : ℂ) + (T : ℂ) * I) - E 1 * f₃ ((u : ℂ) - 1 + (T : ℂ) * I) := by
      intro u
      simp only [f₃, E]
      have hE1 : cexp (π * I * (r ^ 2 : ℂ) * 1) *
          cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) - 1 + (T : ℂ) * I)) =
          cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I)) := by
        rw [← Complex.exp_add]; congr 1; ring
      have hEm : cexp (π * I * (r ^ 2 : ℂ) * -1) = cexp (-π * I * (r ^ 2 : ℂ)) := by
        congr 1; ring
      rw [hEm, mul_left_comm (cexp (π * I * (r ^ 2 : ℂ) * 1)), hE1]
      ring
    simp_rw [hsplit]
    have hi1 : IntervalIntegrable (fun u : ℝ => E (-1) * f₃ ((u : ℂ) + (T : ℂ) * I)) volume 0 1 :=
      (ContinuousOn.intervalIntegrable (continuousOn_const.mul (hf₃_diff.continuousOn.comp
        (Complex.continuous_ofReal.add continuous_const).continuousOn
        (fun u _ => by simpa [upperHalfPlaneSet] using hT_pos))))
    have hi2 : IntervalIntegrable
        (fun u : ℝ => E 1 * f₃ ((u : ℂ) - 1 + (T : ℂ) * I)) volume 0 1 :=
      (ContinuousOn.intervalIntegrable (continuousOn_const.mul (hf₃_diff.continuousOn.comp
        ((Complex.continuous_ofReal.sub continuous_const).add continuous_const).continuousOn
        (fun u _ => by simpa [upperHalfPlaneSet] using hT_pos))))
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, htop1, htop2]
    ring
  have hE_sum : E (-1) + E 1 - 2 = -4 * ((Real.sin (π * r ^ 2 / 2) : ℝ) : ℂ) ^ 2 := by
    have h1 : E (-1) = cexp (-π * I * (r ^ 2 : ℂ)) := by simp only [E]; congr 1; ring
    have h2 : E 1 = cexp (π * I * (r ^ 2 : ℂ)) := by simp only [E]; congr 1; ring
    rw [h1, h2, cexp_pi_I_sub_two]
  have hJ₃T' : I * (∫ t in Real.sin ε..T, f₃ (I * (t : ℂ))) =
      H₃ (I * (T : ℂ)) - H₃ (I * (Real.sin ε : ℂ)) := by
    rw [← hJ₃T, ← intervalIntegral.integral_const_mul]
    congr 1; ext t; ring
  change (∫ α in ε..(π / 2), f₁ (gamma1 α) * gamma1' α) +
      (∫ α in ε..(π / 2), f₂ (gamma2 α) * gamma2' α) -
      2 * (∫ t in Real.sin ε..(1 : ℝ), f₃ (I * (t : ℂ)) * I) +
      2 * (∫ t in (1 : ℝ)..T, f₄ (I * (t : ℂ)) * I) =
      (-4 * ((Real.sin (π * r ^ 2 / 2) : ℝ) : ℂ) ^ 2 * I) *
        (∫ t in Real.sin ε..T, f₃ (I * (t : ℂ))) +
      (∫ u in (0 : ℝ)..1,
        (g₃ ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (r ^ 2 : ℂ)) -
          g₃ ((u : ℂ) - 1 + (T : ℂ) * I)) *
          cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))) -
      cexp (-π * I * (r ^ 2 : ℂ)) *
        (∫ u in (0 : ℝ)..(1 - Real.cos ε), f₃ ((u : ℂ) + (Real.sin ε : ℂ) * I)) +
      cexp (π * I * (r ^ 2 : ℂ)) *
        (∫ u in (-(1 - Real.cos ε))..(0 : ℝ), f₃ ((u : ℂ) + (Real.sin ε : ℂ) * I))
  rw [hJ₁, hJ₂, hJ₃, hJ₄, htop_comb, hbot1, hbot2, mul_assoc, hJ₃T', ← hE_sum]
  have hEm : cexp (-π * I * (r ^ 2 : ℂ)) = E (-1) := by simp only [E]; congr 1; ring
  have hEp : cexp (π * I * (r ^ 2 : ℂ)) = E 1 := by simp only [E]; congr 1; ring
  rw [hEm, hEp]
  simp only [H₁, H₂, H₄]
  ring

/-! ### Section 2: Radial Schwartz Fourier `±1` eigenfunctions `a24` and `b24` on `ℝ²⁴` -/

private lemma inv_pow_mul_exp_neg_inv_le (q : ℕ) {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    t⁻¹ ^ q * Real.exp (-c / t) ≤ (q.factorial : ℝ) * c⁻¹ ^ q := by
  have hfac := Real.pow_div_factorial_le_exp (c / t) (by positivity) q
  have hmul : (c / t) ^ q ≤ (q.factorial : ℝ) * Real.exp (c / t) := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < q.factorial)).mp hfac
    linarith
  have he : Real.exp (c / t) * Real.exp (-c / t) = 1 := by
    rw [← Real.exp_add]; simp [neg_div]
  have h1 : c ^ q * (t⁻¹ ^ q * Real.exp (-c / t)) ≤ q.factorial := by
    have hpow : (c / t) ^ q = c ^ q * t⁻¹ ^ q := by rw [div_eq_mul_inv, mul_pow]
    calc c ^ q * (t⁻¹ ^ q * Real.exp (-c / t))
        = (c / t) ^ q * Real.exp (-c / t) := by rw [hpow]; ring
      _ ≤ ((q.factorial : ℝ) * Real.exp (c / t)) * Real.exp (-c / t) := by gcongr
      _ = q.factorial := by rw [mul_assoc, he, mul_one]
  have hcp : 0 < c ^ q := pow_pos hc q
  calc t⁻¹ ^ q * Real.exp (-c / t)
      = (c ^ q)⁻¹ * (c ^ q * (t⁻¹ ^ q * Real.exp (-c / t))) := by field_simp
    _ ≤ (c ^ q)⁻¹ * q.factorial := by gcongr
    _ = (q.factorial : ℝ) * c⁻¹ ^ q := by rw [inv_pow]; ring

private lemma pow_mul_exp_neg_le (p : ℕ) {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    t ^ p * Real.exp (-c * t) ≤ (p.factorial : ℝ) * c⁻¹ ^ p := by
  have hfac := Real.pow_div_factorial_le_exp (c * t) (by positivity) p
  have hmul : (c * t) ^ p ≤ (p.factorial : ℝ) * Real.exp (c * t) := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < p.factorial)).mp hfac
    linarith
  have he : Real.exp (c * t) * Real.exp (-c * t) = 1 := by
    rw [← Real.exp_add]; simp
  have h1 : c ^ p * (t ^ p * Real.exp (-c * t)) ≤ p.factorial := by
    calc c ^ p * (t ^ p * Real.exp (-c * t))
        = (c * t) ^ p * Real.exp (-c * t) := by rw [mul_pow]; ring
      _ ≤ ((p.factorial : ℝ) * Real.exp (c * t)) * Real.exp (-c * t) := by gcongr
      _ = p.factorial := by rw [mul_assoc, he, mul_one]
  have hcp : 0 < c ^ p := pow_pos hc p
  calc t ^ p * Real.exp (-c * t)
      = (c ^ p)⁻¹ * (c ^ p * (t ^ p * Real.exp (-c * t))) := by field_simp
    _ ≤ (c ^ p)⁻¹ * p.factorial := by gcongr
    _ = (p.factorial : ℝ) * c⁻¹ ^ p := by rw [inv_pow]; ring

private lemma am_gm_inv_add_mul_sq {a b lam t r : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hlam : lam ^ 2 ≤ a * b) : 2 * lam * r ≤ a / t + b * t * r ^ 2 := by
  have hprod : 0 ≤ a * (a + b * t ^ 2 * r ^ 2 - 2 * lam * r * t) := by
    have hid : a * (a + b * t ^ 2 * r ^ 2 - 2 * lam * r * t) =
        (a - lam * r * t) ^ 2 + (a * b - lam ^ 2) * (r * t) ^ 2 := by ring
    rw [hid]
    nlinarith [sq_nonneg (a - lam * r * t), sq_nonneg (r * t)]
  have hnum : 2 * lam * r * t ≤ a + b * t ^ 2 * r ^ 2 := by nlinarith
  have hdiv := div_le_div_of_nonneg_right hnum ht.le
  have h1 : 2 * lam * r * t / t = 2 * lam * r := by field_simp
  have h2 : (a + b * t ^ 2 * r ^ 2) / t = a / t + b * t * r ^ 2 := by field_simp
  linarith

private lemma ofComplex_eq_mk_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    UpperHalfPlane.ofComplex z = ⟨z, hz⟩ := by
  simpa using UpperHalfPlane.ofComplex_apply_of_im_pos hz

private lemma differentiableOn_ofComplex_of_mdiff {f : ℍ → ℂ} (hf : MDiff f) :
    DifferentiableOn ℂ (f ∘ UpperHalfPlane.ofComplex) upperHalfPlaneSet :=
  UpperHalfPlane.mdifferentiable_iff.mp hf

private lemma cI_pow_ten : (I : ℂ) ^ 10 = -1 := by
  calc (I : ℂ) ^ 10 = ((I : ℂ) ^ 2) ^ 5 := by ring
    _ = (-1) ^ 5 := by rw [Complex.I_sq]
    _ = -1 := by norm_num

private lemma cI_pow_twelve : (I : ℂ) ^ 12 = 1 := by
  calc (I : ℂ) ^ 12 = ((I : ℂ) ^ 4) ^ 3 := by ring
    _ = 1 ^ 3 := by rw [Complex.I_pow_four]
    _ = 1 := one_pow 3

/-- Universal constructor producing a radial real Schwartz Fourier `σ`-eigenfunction on `ℝ²⁴`
(`σ = ±1`) from a quadruple of upper-half-plane weight-`(-10)` kernels `(g₁, g₂, g₃, g₄)`. -/
private lemma exists_schwartz_contour_eigenfunc_E24
    {g₁ g₂ g₃ g₄ : ℂ → ℂ}
    (hc1 : ContinuousOn g₁ upperHalfPlaneSet)
    (hc2 : ContinuousOn g₂ upperHalfPlaneSet)
    (hc3 : ContinuousOn g₃ upperHalfPlaneSet)
    (hc4 : ContinuousOn g₄ upperHalfPlaneSet)
    {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hb1 : ∀ α ∈ Set.Ioc (0 : ℝ) (π / 2), ‖g₁ (gamma1 α)‖ ≤ C * Real.exp (-c / α))
    (hb2 : ∀ α ∈ Set.Ioc (0 : ℝ) (π / 2), ‖g₂ (gamma2 α)‖ ≤ C * Real.exp (-c / α))
    (hb3 : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖g₃ (I * (t : ℂ))‖ ≤ C * Real.exp (-c / t))
    (hb4 : ∀ t ∈ Set.Ioi (1 : ℝ), ‖g₄ (I * (t : ℂ))‖ ≤ C * Real.exp (-c * t))
    (hconj12 : ∀ α ∈ Set.Ioc (0 : ℝ) (π / 2),
      g₂ (gamma2 α) = starRingEnd ℂ (g₁ (gamma1 α)))
    (him3 : ∀ t ∈ Set.Ioc (0 : ℝ) 1, (g₃ (I * (t : ℂ))).im = 0)
    (him4 : ∀ t ∈ Set.Ioi (1 : ℝ), (g₄ (I * (t : ℂ))).im = 0)
    {σ : ℝ}
    (hS1 : ∀ α ∈ Set.Ioc (0 : ℝ) (π / 2),
      gamma2 α ^ 10 * g₁ (gamma1 α) = (σ : ℂ) * g₂ (gamma2 α))
    (hS2 : ∀ α ∈ Set.Ioc (0 : ℝ) (π / 2),
      gamma1 α ^ 10 * g₂ (gamma2 α) = (σ : ℂ) * g₁ (gamma1 α))
    (hS3 : ∀ s ∈ Set.Ioi (1 : ℝ),
      (s : ℂ) ^ 10 * g₃ (I * (s⁻¹ : ℂ)) = -(σ : ℂ) * g₄ (I * (s : ℂ)))
    (hS4 : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      (t : ℂ) ^ 10 * g₄ (I * (t⁻¹ : ℂ)) = -(σ : ℂ) * g₃ (I * (t : ℂ))) :
    ∃ f : 𝓢(E24, ℝ),
      (∀ x : E24, (f x : ℂ) =
        I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
                g₁ (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (‖x‖ ^ 2 : ℂ))) +
             (∫ α in Set.Ioc (0 : ℝ) (π / 2),
                g₂ (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (‖x‖ ^ 2 : ℂ))) -
             2 * (∫ t in Set.Ioc (0 : ℝ) 1,
                (g₃ (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))) +
             2 * (∫ t in Set.Ioi (1 : ℝ),
                (g₄ (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))))) ∧
      (∀ x y : E24, ‖x‖ = ‖y‖ → f x = f y) ∧
      (∀ ξ : E24, 𝓕 (fun x : E24 => (f x : ℂ)) ξ = (σ : ℂ) * (f ξ : ℂ)) := by
  have hγ1_cont : Continuous gamma1 :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).neg
  have hγ1'_cont : Continuous gamma1' :=
    continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))
  have hγ2_cont : Continuous gamma2 :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hγ2'_cont : Continuous gamma2' :=
    continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))
  have hIt_cont : Continuous (fun t : ℝ => I * (t : ℂ)) :=
    continuous_const.mul Complex.continuous_ofReal
  have hsin_ge : ∀ α ∈ Set.Ioc (0 : ℝ) (π / 2), (2 / π) * α ≤ Real.sin α := fun α hα =>
    Real.mul_le_sin hα.1.le hα.2
  have h_arc_schwartz :
      ∀ (g γ γ' : ℝ → ℂ),
        ContinuousOn g (Set.Ioc (0 : ℝ) (π / 2)) →
        Continuous γ → Continuous γ' →
        (∀ α ∈ Set.Ioc (0 : ℝ) (π / 2), ‖γ α‖ = 1) →
        (∀ α ∈ Set.Ioc (0 : ℝ) (π / 2), ‖γ' α‖ = 1) →
        (∀ α ∈ Set.Ioc (0 : ℝ) (π / 2), (γ α).im = Real.sin α) →
        (∀ α ∈ Set.Ioc (0 : ℝ) (π / 2), ‖g α‖ ≤ C * Real.exp (-c / α)) →
        ∃ f : 𝓢(E24, ℂ), ∀ x : E24,
          f x = ∫ α in Set.Ioc (0 : ℝ) (π / 2),
            g α * γ' α * cexp (π * I * γ α * (‖x‖ ^ 2 : ℂ)) := by
    intro g γ γ' hg_cont hγc hγ'c hγn hγ'n hγim hgb
    refine exists_schwartzMap_gaussianIntegral_E24 measurableSet_Ioc
      ((hg_cont.mul hγ'c.continuousOn).aestronglyMeasurable measurableSet_Ioc)
      hγc.aestronglyMeasurable
      (fun α hα => by
        rw [hγim α hα]
        exact Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos, hα.2]))
      ?_ ?_
    · intro p q
      let M : ℝ := C * (1 + π) ^ p * (1 + (π / 2) ^ q * ((q.factorial : ℝ) * c⁻¹ ^ q))
      have hmeas : AEStronglyMeasurable (fun α : ℝ =>
          ‖g α * γ' α‖ * (1 + π * ‖γ α‖) ^ p * (1 + ((γ α).im)⁻¹ ^ q))
          (volume.restrict (Set.Ioc (0 : ℝ) (π / 2))) := by
        have hm1 : AEStronglyMeasurable (fun α : ℝ => g α * γ' α)
            (volume.restrict (Set.Ioc (0 : ℝ) (π / 2))) :=
          (hg_cont.mul hγ'c.continuousOn).aestronglyMeasurable measurableSet_Ioc
        have hm2 : Continuous (fun α : ℝ => (1 + π * ‖γ α‖) ^ p) := by fun_prop
        have hm3 : ContinuousOn (fun α : ℝ => 1 + ((γ α).im)⁻¹ ^ q) (Set.Ioc 0 (π / 2)) := by
          refine continuousOn_const.add (ContinuousOn.pow ?_ q)
          exact (Complex.continuous_im.comp hγc).continuousOn.inv₀ (fun α hα => by
            change (γ α).im ≠ 0
            rw [hγim α hα]
            exact (Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos, hα.2])).ne')
        exact (hm1.norm.mul hm2.aestronglyMeasurable).mul
          (hm3.aestronglyMeasurable measurableSet_Ioc)
      refine (integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα
      have hα_pos : 0 < α := hα.1
      have hsin_pos : 0 < Real.sin α :=
        Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos, hα.2])
      have hinv_le : (Real.sin α)⁻¹ ≤ (π / 2) * α⁻¹ := by
        have h1 := hsin_ge α hα
        rw [inv_le_comm₀ hsin_pos (by positivity)]
        calc ((π / 2) * α⁻¹)⁻¹ = (2 / π) * α := by field_simp
          _ ≤ Real.sin α := h1
      have hinv_pow : (Real.sin α)⁻¹ ^ q ≤ (π / 2) ^ q * α⁻¹ ^ q := by
        calc (Real.sin α)⁻¹ ^ q ≤ ((π / 2) * α⁻¹) ^ q :=
              pow_le_pow_left₀ (inv_nonneg.mpr hsin_pos.le) hinv_le q
          _ = (π / 2) ^ q * α⁻¹ ^ q := mul_pow _ _ _
      have hexp_le1 : Real.exp (-c / α) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (div_pos hc hα_pos).le)
      have hq_le := inv_pow_mul_exp_neg_inv_le q hc hα_pos
      rw [hγim α hα, Real.norm_of_nonneg (by positivity), norm_mul, hγ'n α hα, mul_one,
        hγn α hα, mul_one]
      have hpi_nn : (0 : ℝ) ≤ (1 + π) ^ p := by positivity
      calc ‖g α‖ * (1 + π) ^ p * (1 + (Real.sin α)⁻¹ ^ q)
          ≤ (C * Real.exp (-c / α)) * (1 + π) ^ p * (1 + (π / 2) ^ q * α⁻¹ ^ q) := by
            have := hgb α hα; gcongr
        _ = C * (1 + π) ^ p *
              (Real.exp (-c / α) + (π / 2) ^ q * (α⁻¹ ^ q * Real.exp (-c / α))) := by
            ring
        _ ≤ C * (1 + π) ^ p * (1 + (π / 2) ^ q * ((q.factorial : ℝ) * c⁻¹ ^ q)) := by gcongr
    · let lam : ℝ := min c 1
      have hlam : 0 < lam := lt_min hc zero_lt_one
      refine ⟨2 * lam, fun _ => C, by positivity, fun p => ?_, fun α hα r hr => ?_⟩
      · have hcon : IntegrableOn (fun _ : ℝ => C * (1 + π) ^ p) (Set.Ioc 0 (π / 2)) volume :=
          integrableOn_const (hs := measure_Ioc_lt_top.ne)
        refine hcon.congr_fun (fun α hα => ?_) measurableSet_Ioc
        rw [hγn α hα, mul_one]
      · rw [norm_mul, hγ'n α hα, mul_one, hγim α hα]
        have h1 := hgb α hα
        have hsin_mul : 2 * α * r ^ 2 ≤ π * Real.sin α * r ^ 2 := by
          have hs := hsin_ge α hα
          have h2 : 2 * α ≤ π * Real.sin α := by
            have := mul_le_mul_of_nonneg_left hs Real.pi_pos.le
            have hpi : π * ((2 / π) * α) = 2 * α := by field_simp
            linarith
          nlinarith [sq_nonneg r]
        have hlam2 : lam ^ 2 ≤ c * 2 := by
          have h1' : lam ≤ c := min_le_left _ _
          have h2' : lam ≤ 1 := min_le_right _ _
          nlinarith
        have ham := am_gm_inv_add_mul_sq (a := c) (b := 2) (lam := lam) (t := α) (r := r)
          hc hα.1 hlam2
        calc ‖g α‖ * Real.exp (-π * Real.sin α * r ^ 2)
            ≤ (C * Real.exp (-c / α)) * Real.exp (-π * Real.sin α * r ^ 2) := by gcongr
          _ = C * Real.exp (-(c / α + π * Real.sin α * r ^ 2)) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ C * Real.exp (-(2 * lam) * r) := by
              gcongr; linarith
  have h1_cont : ContinuousOn (fun α => g₁ (gamma1 α)) (Set.Ioc (0 : ℝ) (π / 2)) :=
    hc1.comp hγ1_cont.continuousOn (fun α hα => gamma1_im_pos hα.1 hα.2)
  have h2_cont : ContinuousOn (fun α => g₂ (gamma2 α)) (Set.Ioc (0 : ℝ) (π / 2)) :=
    hc2.comp hγ2_cont.continuousOn (fun α hα => gamma2_im_pos hα.1 hα.2)
  obtain ⟨f₁, hf₁⟩ := h_arc_schwartz (fun α => g₁ (gamma1 α)) gamma1 gamma1' h1_cont hγ1_cont
    hγ1'_cont (fun α _ => norm_gamma1 α) (fun α _ => norm_gamma1' α) (fun α _ => gamma1_im α) hb1
  obtain ⟨f₂, hf₂⟩ := h_arc_schwartz (fun α => g₂ (gamma2 α)) gamma2 gamma2' h2_cont hγ2_cont
    hγ2'_cont (fun α _ => norm_gamma2 α) (fun α _ => norm_gamma2' α) (fun α _ => gamma2_im α) hb2
  have h3_cont : ContinuousOn (fun t : ℝ => g₃ (I * (t : ℂ)) * I) (Set.Ioc (0 : ℝ) 1) :=
    (hc3.comp hIt_cont.continuousOn (fun t ht => by simpa [upperHalfPlaneSet] using ht.1)).mul
      continuousOn_const
  obtain ⟨f₃, hf₃⟩ : ∃ f : 𝓢(E24, ℂ), ∀ x : E24,
      f x = ∫ t in Set.Ioc (0 : ℝ) 1,
        (g₃ (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)) := by
    refine exists_schwartzMap_gaussianIntegral_E24 measurableSet_Ioc
      (h3_cont.aestronglyMeasurable measurableSet_Ioc)
      hIt_cont.aestronglyMeasurable
      (fun t ht => by simpa using ht.1) ?_ ?_
    · intro p q
      let M : ℝ := C * (1 + π) ^ p * (1 + (q.factorial : ℝ) * c⁻¹ ^ q)
      have hmeas : AEStronglyMeasurable (fun t : ℝ =>
          ‖g₃ (I * (t : ℂ)) * I‖ * (1 + π * ‖I * (t : ℂ)‖) ^ p * (1 + ((I * (t : ℂ)).im)⁻¹ ^ q))
          (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
        have hm1 : AEStronglyMeasurable (fun t : ℝ => g₃ (I * (t : ℂ)) * I)
            (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
          h3_cont.aestronglyMeasurable measurableSet_Ioc
        have hm2 : Continuous (fun t : ℝ => (1 + π * ‖I * (t : ℂ)‖) ^ p) := by fun_prop
        have hm3 : ContinuousOn (fun t : ℝ => 1 + ((I * (t : ℂ)).im)⁻¹ ^ q) (Set.Ioc 0 1) := by
          refine continuousOn_const.add (ContinuousOn.pow ?_ q)
          exact ((Complex.continuous_im.comp hIt_cont).continuousOn.inv₀
            (fun t ht => by simpa using ht.1.ne'))
        exact (hm1.norm.mul hm2.aestronglyMeasurable).mul
          (hm3.aestronglyMeasurable measurableSet_Ioc)
      refine (integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht_pos : 0 < t := ht.1
      have hnt : ‖I * (t : ℂ)‖ = t := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      have himt : (I * (t : ℂ)).im = t := by simp
      have hexp_le1 : Real.exp (-c / t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (div_pos hc ht_pos).le)
      have hq_le := inv_pow_mul_exp_neg_inv_le q hc ht_pos
      rw [hnt, himt, Real.norm_of_nonneg (by positivity), norm_mul, Complex.norm_I, mul_one]
      have h1 : 1 + π * t ≤ 1 + π := by nlinarith [Real.pi_pos, ht.2]
      have h1nn : 0 ≤ 1 + π * t := by positivity
      calc ‖g₃ (I * (t : ℂ))‖ * (1 + π * t) ^ p * (1 + t⁻¹ ^ q)
          ≤ (C * Real.exp (-c / t)) * (1 + π) ^ p * (1 + t⁻¹ ^ q) := by
            have := hb3 t ht; gcongr
        _ = C * (1 + π) ^ p * (Real.exp (-c / t) + t⁻¹ ^ q * Real.exp (-c / t)) := by ring
        _ ≤ C * (1 + π) ^ p * (1 + (q.factorial : ℝ) * c⁻¹ ^ q) := by gcongr
    · let lam : ℝ := min c 1
      have hlam : 0 < lam := lt_min hc zero_lt_one
      refine ⟨2 * lam, fun _ => C, by positivity, fun p => ?_, fun t ht r hr => ?_⟩
      · have hcon : IntegrableOn (fun _ : ℝ => C * (1 + π) ^ p) (Set.Ioc 0 1) volume :=
          integrableOn_const (hs := measure_Ioc_lt_top.ne)
        have hmeas : AEStronglyMeasurable (fun t : ℝ => C * (1 + π * ‖I * (t : ℂ)‖) ^ p)
            (volume.restrict (Set.Ioc 0 1)) := by
          have : Continuous (fun t : ℝ => C * (1 + π * ‖I * (t : ℂ)‖) ^ p) := by fun_prop
          exact this.aestronglyMeasurable
        refine hcon.mono' hmeas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have ht_pos : 0 < t := ht.1
        have hnt : ‖I * (t : ℂ)‖ = t := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
        rw [hnt, Real.norm_of_nonneg (by positivity)]
        have h1 : 1 + π * t ≤ 1 + π := by nlinarith [Real.pi_pos, ht.2]
        have h1nn : 0 ≤ 1 + π * t := by positivity
        gcongr
      · rw [norm_mul, Complex.norm_I, mul_one, show (I * (t : ℂ)).im = t by simp]
        have hlam2 : lam ^ 2 ≤ c * π := by
          have h1' : lam ≤ c := min_le_left _ _
          have h2' : lam ≤ 1 := min_le_right _ _
          have hpi : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
          nlinarith
        have ham := am_gm_inv_add_mul_sq (a := c) (b := π) (lam := lam) (t := t) (r := r)
          hc ht.1 hlam2
        calc ‖g₃ (I * (t : ℂ))‖ * Real.exp (-π * t * r ^ 2)
            ≤ (C * Real.exp (-c / t)) * Real.exp (-π * t * r ^ 2) := by
              have := hb3 t ht; gcongr
          _ = C * Real.exp (-(c / t + π * t * r ^ 2)) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ C * Real.exp (-(2 * lam) * r) := by gcongr; linarith
  have h4_cont : ContinuousOn (fun t : ℝ => g₄ (I * (t : ℂ)) * I) (Set.Ioi (1 : ℝ)) :=
    (hc4.comp hIt_cont.continuousOn
      (fun t ht => by simpa [upperHalfPlaneSet] using zero_lt_one.trans ht)).mul continuousOn_const
  obtain ⟨f₄, hf₄⟩ : ∃ f : 𝓢(E24, ℂ), ∀ x : E24,
      f x = ∫ t in Set.Ioi (1 : ℝ),
        (g₄ (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)) := by
    have hpow_exp_int : ∀ (K : ℝ) (p : ℕ), 0 < K →
        IntegrableOn (fun t : ℝ => K * Real.exp (-c * t) * (1 + π * t) ^ p)
          (Set.Ioi (1 : ℝ)) volume := by
      intro K p hK
      let M : ℝ := K * (1 + π) ^ p * ((p.factorial : ℝ) * (c / 2)⁻¹ ^ p)
      have hdom : IntegrableOn (fun t : ℝ => M * Real.exp (-(c / 2) * t)) (Set.Ioi 1) volume :=
        (integrableOn_exp_mul_Ioi (a := -(c / 2)) (by linarith) 1).const_mul M
      have hmeas : AEStronglyMeasurable (fun t : ℝ => K * Real.exp (-c * t) * (1 + π * t) ^ p)
          (volume.restrict (Set.Ioi 1)) := by
        have : Continuous (fun t : ℝ => K * Real.exp (-c * t) * (1 + π * t) ^ p) := by fun_prop
        exact this.aestronglyMeasurable
      refine hdom.mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : (1 : ℝ) < t := ht
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 : 1 + π * t ≤ (1 + π) * t := by nlinarith [Real.pi_pos]
      have hp : (1 + π * t) ^ p ≤ (1 + π) ^ p * t ^ p := by
        calc (1 + π * t) ^ p ≤ ((1 + π) * t) ^ p :=
              pow_le_pow_left₀ (by positivity) h1 p
          _ = (1 + π) ^ p * t ^ p := mul_pow _ _ _
      have hsplit : Real.exp (-c * t) = Real.exp (-(c / 2) * t) * Real.exp (-(c / 2) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      have hpe := pow_mul_exp_neg_le p (half_pos hc) (by linarith : 0 ≤ t)
      calc K * Real.exp (-c * t) * (1 + π * t) ^ p
          ≤ K * (Real.exp (-(c / 2) * t) * Real.exp (-(c / 2) * t)) * ((1 + π) ^ p * t ^ p) := by
            rw [hsplit]; gcongr
        _ = K * (1 + π) ^ p * (t ^ p * Real.exp (-(c / 2) * t)) * Real.exp (-(c / 2) * t) := by
            ring
        _ ≤ K * (1 + π) ^ p * ((p.factorial : ℝ) * (c / 2)⁻¹ ^ p) * Real.exp (-(c / 2) * t) := by
            gcongr
        _ = M * Real.exp (-(c / 2) * t) := rfl
    refine exists_schwartzMap_gaussianIntegral_E24 measurableSet_Ioi
      (h4_cont.aestronglyMeasurable measurableSet_Ioi)
      hIt_cont.aestronglyMeasurable
      (fun t ht => by simpa using zero_lt_one.trans ht) ?_ ?_
    · intro p q
      have hmeas : AEStronglyMeasurable (fun t : ℝ =>
          ‖g₄ (I * (t : ℂ)) * I‖ * (1 + π * ‖I * (t : ℂ)‖) ^ p * (1 + ((I * (t : ℂ)).im)⁻¹ ^ q))
          (volume.restrict (Set.Ioi 1)) := by
        have hm1 : AEStronglyMeasurable (fun t : ℝ => g₄ (I * (t : ℂ)) * I)
            (volume.restrict (Set.Ioi 1)) :=
          h4_cont.aestronglyMeasurable measurableSet_Ioi
        have hm2 : Continuous (fun t : ℝ => (1 + π * ‖I * (t : ℂ)‖) ^ p) := by fun_prop
        have hm3 : ContinuousOn (fun t : ℝ => 1 + ((I * (t : ℂ)).im)⁻¹ ^ q) (Set.Ioi 1) := by
          refine continuousOn_const.add (ContinuousOn.pow ?_ q)
          exact ((Complex.continuous_im.comp hIt_cont).continuousOn.inv₀
            (fun t ht => by simpa using (zero_lt_one.trans ht).ne'))
        exact (hm1.norm.mul hm2.aestronglyMeasurable).mul
          (hm3.aestronglyMeasurable measurableSet_Ioi)
      refine (hpow_exp_int (2 * C) p (by positivity)).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : (1 : ℝ) < t := ht
      have ht_pos : 0 < t := zero_lt_one.trans ht1
      have hnt : ‖I * (t : ℂ)‖ = t := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      have himt : (I * (t : ℂ)).im = t := by simp
      have hinv1 : t⁻¹ ^ q ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht1.le)
      rw [hnt, himt, Real.norm_of_nonneg (by positivity), norm_mul, Complex.norm_I, mul_one]
      have hgb := hb4 t ht
      have hfac : 0 ≤ (1 + π * t) ^ p := by positivity
      calc ‖g₄ (I * (t : ℂ))‖ * (1 + π * t) ^ p * (1 + t⁻¹ ^ q)
          ≤ (C * Real.exp (-c * t)) * (1 + π * t) ^ p * 2 := by
            have : 1 + t⁻¹ ^ q ≤ 2 := by linarith
            gcongr
        _ = 2 * C * Real.exp (-c * t) * (1 + π * t) ^ p := by ring
    · refine ⟨2, fun t => C * Real.exp 1 * Real.exp (-c * t), by positivity, fun p => ?_,
        fun t ht r hr => ?_⟩
      · have hdom := hpow_exp_int (C * Real.exp 1) p (by positivity)
        refine hdom.congr_fun (fun t ht => ?_) measurableSet_Ioi
        have hnt : ‖I * (t : ℂ)‖ = t := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (zero_lt_one.trans ht).le]
        rw [hnt]
      · have ht1 : (1 : ℝ) < t := ht
        rw [norm_mul, Complex.norm_I, mul_one, show (I * (t : ℂ)).im = t by simp]
        have hpi : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
        have hpit : (1 : ℝ) ≤ π * t := by nlinarith
        have hquad : 2 * r - 1 ≤ π * t * r ^ 2 := by
          nlinarith [sq_nonneg (r - 1), sq_nonneg r]
        calc ‖g₄ (I * (t : ℂ))‖ * Real.exp (-π * t * r ^ 2)
            ≤ (C * Real.exp (-c * t)) * Real.exp (1 - 2 * r) := by
              have := hb4 t ht; gcongr; linarith
          _ = C * Real.exp 1 * Real.exp (-c * t) * Real.exp (-2 * r) := by
              rw [show (1 : ℝ) - 2 * r = 1 + (-2 * r) by ring, Real.exp_add]; ring
  let F_ℂ : 𝓢(E24, ℂ) := I • (f₁ + f₂ - (2 : ℂ) • f₃ + (2 : ℂ) • f₄)
  have hF_apply : ∀ x : E24, F_ℂ x =
      I * (f₁ x + f₂ x - 2 * f₃ x + 2 * f₄ x) := fun x => by
    simp only [F_ℂ, smul_apply, add_apply, sub_apply, smul_eq_mul]
  have hF_im : ∀ x : E24, (F_ℂ x).im = 0 := by
    intro x
    rw [hF_apply, Complex.I_mul_im]
    have hre_add : (f₁ x + f₂ x).re = 0 := by
      have hi1 : IntegrableOn (fun α : ℝ =>
          g₁ (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (‖x‖ ^ 2 : ℂ)))
          (Set.Ioc 0 (π / 2)) volume := by
        refine (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)).mono'
          (((h1_cont.mul hγ1'_cont.continuousOn).mul
            (Complex.continuous_exp.comp
              ((continuous_const.mul hγ1_cont).mul
                continuous_const)).continuousOn).aestronglyMeasurable
            measurableSet_Ioc) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα
        rw [norm_mul, norm_mul, norm_gamma1', mul_one, Complex.norm_exp]
        have hre_e : (π * I * gamma1 α * (‖x‖ ^ 2 : ℂ)).re = -π * Real.sin α * ‖x‖ ^ 2 := by
          have : π * I * gamma1 α * (‖x‖ ^ 2 : ℂ) =
              ((π * ‖x‖ ^ 2 : ℝ) : ℂ) * (I * gamma1 α) := by push_cast; ring
          rw [this, Complex.re_ofReal_mul, Complex.I_mul_re, gamma1_im]; ring
        rw [hre_e]
        have h1 : Real.exp (-c / α) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (div_pos hc hα.1).le)
        have h2 : Real.exp (-π * Real.sin α * ‖x‖ ^ 2) ≤ 1 := by
          refine Real.exp_le_one_iff.mpr ?_
          have hs := Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos, hα.2])
          have hnn : 0 ≤ π * Real.sin α * ‖x‖ ^ 2 := by positivity
          linarith
        calc ‖g₁ (gamma1 α)‖ * Real.exp (-π * Real.sin α * ‖x‖ ^ 2)
            ≤ (C * Real.exp (-c / α)) * 1 :=
              mul_le_mul (hb1 α hα) h2 (Real.exp_pos _).le (by positivity)
          _ ≤ C * 1 := by nlinarith
          _ = C := mul_one C
      have hi2 : IntegrableOn (fun α : ℝ =>
          g₂ (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (‖x‖ ^ 2 : ℂ)))
          (Set.Ioc 0 (π / 2)) volume := by
        refine (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)).mono'
          (((h2_cont.mul hγ2'_cont.continuousOn).mul
            (Complex.continuous_exp.comp
              ((continuous_const.mul hγ2_cont).mul
                continuous_const)).continuousOn).aestronglyMeasurable
            measurableSet_Ioc) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα
        rw [norm_mul, norm_mul, norm_gamma2', mul_one, Complex.norm_exp]
        have hre_e : (π * I * gamma2 α * (‖x‖ ^ 2 : ℂ)).re = -π * Real.sin α * ‖x‖ ^ 2 := by
          have : π * I * gamma2 α * (‖x‖ ^ 2 : ℂ) =
              ((π * ‖x‖ ^ 2 : ℝ) : ℂ) * (I * gamma2 α) := by push_cast; ring
          rw [this, Complex.re_ofReal_mul, Complex.I_mul_re, gamma2_im]; ring
        rw [hre_e]
        have h1 : Real.exp (-c / α) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (div_pos hc hα.1).le)
        have h2 : Real.exp (-π * Real.sin α * ‖x‖ ^ 2) ≤ 1 := by
          refine Real.exp_le_one_iff.mpr ?_
          have hs := Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos, hα.2])
          have hnn : 0 ≤ π * Real.sin α * ‖x‖ ^ 2 := by positivity
          linarith
        calc ‖g₂ (gamma2 α)‖ * Real.exp (-π * Real.sin α * ‖x‖ ^ 2)
            ≤ (C * Real.exp (-c / α)) * 1 :=
              mul_le_mul (hb2 α hα) h2 (Real.exp_pos _).le (by positivity)
          _ ≤ C * 1 := by nlinarith
          _ = C := mul_one C
      rw [Complex.add_re, hf₁, hf₂]
      have hr1 := Complex.reCLM.integral_comp_comm hi1
      have hr2 := Complex.reCLM.integral_comp_comm hi2
      change Complex.reCLM _ + Complex.reCLM _ = 0
      rw [← hr1, ← hr2, ← integral_add (Complex.reCLM.integrable_comp hi1)
        (Complex.reCLM.integrable_comp hi2)]
      refine setIntegral_eq_zero_of_forall_eq_zero fun α hα => ?_
      change (g₁ (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (‖x‖ ^ 2 : ℂ))).re +
        (g₂ (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (‖x‖ ^ 2 : ℂ))).re = 0
      have hstar : starRingEnd ℂ
          (g₁ (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (‖x‖ ^ 2 : ℂ))) =
          -(g₂ (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (‖x‖ ^ 2 : ℂ))) := by
        rw [map_mul, map_mul, ← hconj12 α hα, conj_gamma1', ← Complex.exp_conj]
        have hexp : starRingEnd ℂ (π * I * gamma1 α * (‖x‖ ^ 2 : ℂ)) =
            π * I * gamma2 α * (‖x‖ ^ 2 : ℂ) := by
          rw [map_mul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I, map_pow,
            Complex.conj_ofReal]
          have hg := negConj_gamma1 α
          linear_combination (π * I * (‖x‖ : ℂ) ^ 2) * hg
        rw [hexp]
        ring
      have hre_eq := congrArg Complex.re hstar
      simp only [Complex.conj_re, Complex.neg_re] at hre_eq
      linarith
    have hre3 : (f₃ x).re = 0 := by
      have hi3 : IntegrableOn (fun t : ℝ =>
          (g₃ (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)))
          (Set.Ioc 0 1) volume := by
        refine (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)).mono'
          ((h3_cont.mul (Complex.continuous_exp.comp
            ((continuous_const.mul hIt_cont).mul
              continuous_const)).continuousOn).aestronglyMeasurable
            measurableSet_Ioc) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_exp]
        have hre_e : (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)).re = -π * t * ‖x‖ ^ 2 := by
          have : π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ) =
              ((-π * t * ‖x‖ ^ 2 : ℝ) : ℂ) := by
            push_cast; ring_nf; simp only [Complex.I_sq]; ring
          rw [this, Complex.ofReal_re]
        rw [hre_e]
        have h1 : Real.exp (-c / t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (div_pos hc ht.1).le)
        have h2 : Real.exp (-π * t * ‖x‖ ^ 2) ≤ 1 := by
          refine Real.exp_le_one_iff.mpr ?_
          have ht_pos : 0 < t := ht.1
          have hnn : 0 ≤ π * t * ‖x‖ ^ 2 := by positivity
          linarith
        calc ‖g₃ (I * (t : ℂ))‖ * Real.exp (-π * t * ‖x‖ ^ 2)
            ≤ (C * Real.exp (-c / t)) * 1 :=
              mul_le_mul (hb3 t ht) h2 (Real.exp_pos _).le (by positivity)
          _ ≤ C * 1 := by nlinarith
          _ = C := mul_one C
      rw [hf₃]
      change Complex.reCLM _ = 0
      rw [← Complex.reCLM.integral_comp_comm hi3]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      change ((g₃ (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))).re = 0
      have hexp : cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)) =
          ((Real.exp (-π * t * ‖x‖ ^ 2) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]
        congr 1; push_cast; ring_nf; simp only [Complex.I_sq]; ring
      rw [hexp, mul_comm _ (((Real.exp (-π * t * ‖x‖ ^ 2) : ℝ) : ℂ)), Complex.re_ofReal_mul,
        Complex.mul_I_re, him3 t ht, neg_zero, mul_zero]
    have hre4 : (f₄ x).re = 0 := by
      have hi4 : IntegrableOn (fun t : ℝ =>
          (g₄ (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)))
          (Set.Ioi 1) volume := by
        refine ((integrableOn_exp_mul_Ioi (a := -c) (by linarith) 1).const_mul C).mono'
          ((h4_cont.mul (Complex.continuous_exp.comp
            ((continuous_const.mul hIt_cont).mul
              continuous_const)).continuousOn).aestronglyMeasurable
            measurableSet_Ioi) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_exp]
        have hre_e : (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)).re = -π * t * ‖x‖ ^ 2 := by
          have : π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ) =
              ((-π * t * ‖x‖ ^ 2 : ℝ) : ℂ) := by
            push_cast; ring_nf; simp only [Complex.I_sq]; ring
          rw [this, Complex.ofReal_re]
        rw [hre_e]
        have h2 : Real.exp (-π * t * ‖x‖ ^ 2) ≤ 1 := by
          refine Real.exp_le_one_iff.mpr ?_
          have ht_pos : 0 < t := zero_lt_one.trans ht
          have hnn : 0 ≤ π * t * ‖x‖ ^ 2 := by positivity
          linarith
        calc ‖g₄ (I * (t : ℂ))‖ * Real.exp (-π * t * ‖x‖ ^ 2)
            ≤ (C * Real.exp (-c * t)) * 1 := by have := hb4 t ht; gcongr
          _ = C * Real.exp (-c * t) := mul_one _
      rw [hf₄]
      change Complex.reCLM _ = 0
      rw [← Complex.reCLM.integral_comp_comm hi4]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      change ((g₄ (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))).re = 0
      have hexp : cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)) =
          ((Real.exp (-π * t * ‖x‖ ^ 2) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]
        congr 1; push_cast; ring_nf; simp only [Complex.I_sq]; ring
      rw [hexp, mul_comm _ (((Real.exp (-π * t * ‖x‖ ^ 2) : ℝ) : ℂ)), Complex.re_ofReal_mul,
        Complex.mul_I_re, him4 t ht, neg_zero, mul_zero]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat]
    rw [show (f₁ x).re + (f₂ x).re = (f₁ x + f₂ x).re from (Complex.add_re _ _).symm, hre_add,
      hre3, hre4]
    ring
  let f : 𝓢(E24, ℝ) := SchwartzMap.postcompCLM Complex.reCLM F_ℂ
  have hf_coe : ∀ x : E24, (f x : ℂ) = F_ℂ x := fun x => by
    apply Complex.ext
    · simp [f, SchwartzMap.postcompCLM_apply]
    · simp [hF_im x]
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x
    rw [hf_coe, hF_apply, hf₁, hf₂, hf₃, hf₄]
  · intro x y hxy
    have h1 : (f x : ℂ) = (f y : ℂ) := by
      rw [hf_coe, hf_coe, hF_apply, hF_apply, hf₁, hf₁, hf₂, hf₂, hf₃, hf₃, hf₄, hf₄, hxy]
    exact Complex.ofReal_injective h1
  · intro ξ
    have hfun : (fun x : E24 => (f x : ℂ)) = (F_ℂ : E24 → ℂ) := funext hf_coe
    rw [hfun, ← SchwartzMap.fourier_coe]
    have hlin : (𝓕 F_ℂ) ξ =
        I * ((𝓕 (f₁ : E24 → ℂ)) ξ + (𝓕 (f₂ : E24 → ℂ)) ξ -
          2 * (𝓕 (f₃ : E24 → ℂ)) ξ + 2 * (𝓕 (f₄ : E24 → ℂ)) ξ) := by
      change (SchwartzMap.fourierTransformCLM ℂ
        (I • (f₁ + f₂ - (2 : ℂ) • f₃ + (2 : ℂ) • f₄))) ξ = _
      simp only [map_smul, map_add, map_sub, SchwartzMap.fourierTransformCLM_apply,
        SchwartzMap.fourier_coe, smul_apply, add_apply, sub_apply, smul_eq_mul]
    rw [hlin, hf_coe, hF_apply]
    have hF1 : (𝓕 (f₁ : E24 → ℂ)) ξ = (σ : ℂ) * f₂ ξ := by
      have hfun1 : (f₁ : E24 → ℂ) = fun x =>
          ∫ α in Set.Ioc (0 : ℝ) (π / 2),
            (g₁ (gamma1 α) * gamma1' α) * cexp (π * I * gamma1 α * (‖x‖ ^ 2 : ℂ)) := funext hf₁
      have hm1 : AEStronglyMeasurable (fun α => g₁ (gamma1 α) * gamma1' α)
          (volume.restrict (Set.Ioc 0 (π / 2))) :=
        (h1_cont.mul hγ1'_cont.continuousOn).aestronglyMeasurable measurableSet_Ioc
      rw [hfun1, fourier_gaussianIntegral_E24 measurableSet_Ioc hm1 hγ1_cont.aestronglyMeasurable
        (fun α hα => gamma1_im_pos hα.1 hα.2) ?_ ξ, hf₂, ← integral_const_mul]
      · refine setIntegral_congr_fun measurableSet_Ioc fun α hα => ?_
        rw [neg_one_div_gamma1, mul_assoc (g₁ (gamma1 α)), gamma1'_mul_inv_pow_twelve]
        have hs := hS1 α hα
        linear_combination (gamma2' α * cexp (π * I * gamma2 α * (‖ξ‖ ^ 2 : ℂ))) * hs
      · let M : ℝ := C * (π / 2) ^ 12 * (((12 : ℕ).factorial : ℝ) * c⁻¹ ^ 12)
        have hmeas : AEStronglyMeasurable
            (fun α : ℝ => ‖g₁ (gamma1 α) * gamma1' α‖ * ((gamma1 α).im ^ 12)⁻¹)
            (volume.restrict (Set.Ioc 0 (π / 2))) := by
          have hm2 : ContinuousOn (fun α : ℝ => ((gamma1 α).im ^ 12)⁻¹) (Set.Ioc 0 (π / 2)) :=
            ((Complex.continuous_im.comp hγ1_cont).continuousOn.pow 12).inv₀
              (fun α hα => pow_ne_zero 12 (gamma1_im_pos hα.1 hα.2).ne')
          exact hm1.norm.mul (hm2.aestronglyMeasurable measurableSet_Ioc)
        refine (integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα
        have hα_pos : 0 < α := hα.1
        have hsin_pos : 0 < Real.sin α :=
          Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos, hα.2])
        have hinv_le : (Real.sin α)⁻¹ ≤ (π / 2) * α⁻¹ := by
          have h1 := hsin_ge α hα
          rw [inv_le_comm₀ hsin_pos (by positivity)]
          calc ((π / 2) * α⁻¹)⁻¹ = (2 / π) * α := by field_simp
            _ ≤ Real.sin α := h1
        rw [gamma1_im, Real.norm_of_nonneg (by positivity), norm_mul, norm_gamma1', mul_one,
          ← inv_pow]
        have hp12 : (Real.sin α)⁻¹ ^ 12 ≤ (π / 2) ^ 12 * α⁻¹ ^ 12 := by
          calc (Real.sin α)⁻¹ ^ 12 ≤ ((π / 2) * α⁻¹) ^ 12 :=
                pow_le_pow_left₀ (inv_nonneg.mpr hsin_pos.le) hinv_le 12
            _ = (π / 2) ^ 12 * α⁻¹ ^ 12 := mul_pow _ _ _
        have hq12 := inv_pow_mul_exp_neg_inv_le 12 hc hα_pos
        calc ‖g₁ (gamma1 α)‖ * (Real.sin α)⁻¹ ^ 12
            ≤ (C * Real.exp (-c / α)) * ((π / 2) ^ 12 * α⁻¹ ^ 12) := by
              have := hb1 α hα; gcongr
          _ = C * (π / 2) ^ 12 * (α⁻¹ ^ 12 * Real.exp (-c / α)) := by ring
          _ ≤ M := by simp only [M]; gcongr
    have hF2 : (𝓕 (f₂ : E24 → ℂ)) ξ = (σ : ℂ) * f₁ ξ := by
      have hfun2 : (f₂ : E24 → ℂ) = fun x =>
          ∫ α in Set.Ioc (0 : ℝ) (π / 2),
            (g₂ (gamma2 α) * gamma2' α) * cexp (π * I * gamma2 α * (‖x‖ ^ 2 : ℂ)) := funext hf₂
      have hm2' : AEStronglyMeasurable (fun α => g₂ (gamma2 α) * gamma2' α)
          (volume.restrict (Set.Ioc 0 (π / 2))) :=
        (h2_cont.mul hγ2'_cont.continuousOn).aestronglyMeasurable measurableSet_Ioc
      rw [hfun2, fourier_gaussianIntegral_E24 measurableSet_Ioc hm2' hγ2_cont.aestronglyMeasurable
        (fun α hα => gamma2_im_pos hα.1 hα.2) ?_ ξ, hf₁, ← integral_const_mul]
      · refine setIntegral_congr_fun measurableSet_Ioc fun α hα => ?_
        rw [neg_one_div_gamma2, mul_assoc (g₂ (gamma2 α)), gamma2'_mul_inv_pow_twelve]
        have hs := hS2 α hα
        linear_combination (gamma1' α * cexp (π * I * gamma1 α * (‖ξ‖ ^ 2 : ℂ))) * hs
      · let M : ℝ := C * (π / 2) ^ 12 * (((12 : ℕ).factorial : ℝ) * c⁻¹ ^ 12)
        have hmeas : AEStronglyMeasurable
            (fun α : ℝ => ‖g₂ (gamma2 α) * gamma2' α‖ * ((gamma2 α).im ^ 12)⁻¹)
            (volume.restrict (Set.Ioc 0 (π / 2))) := by
          have hm2 : ContinuousOn (fun α : ℝ => ((gamma2 α).im ^ 12)⁻¹) (Set.Ioc 0 (π / 2)) :=
            ((Complex.continuous_im.comp hγ2_cont).continuousOn.pow 12).inv₀
              (fun α hα => pow_ne_zero 12 (gamma2_im_pos hα.1 hα.2).ne')
          exact hm2'.norm.mul (hm2.aestronglyMeasurable measurableSet_Ioc)
        refine (integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα
        have hα_pos : 0 < α := hα.1
        have hsin_pos : 0 < Real.sin α :=
          Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos, hα.2])
        have hinv_le : (Real.sin α)⁻¹ ≤ (π / 2) * α⁻¹ := by
          have h1 := hsin_ge α hα
          rw [inv_le_comm₀ hsin_pos (by positivity)]
          calc ((π / 2) * α⁻¹)⁻¹ = (2 / π) * α := by field_simp
            _ ≤ Real.sin α := h1
        rw [gamma2_im, Real.norm_of_nonneg (by positivity), norm_mul, norm_gamma2', mul_one,
          ← inv_pow]
        have hp12 : (Real.sin α)⁻¹ ^ 12 ≤ (π / 2) ^ 12 * α⁻¹ ^ 12 := by
          calc (Real.sin α)⁻¹ ^ 12 ≤ ((π / 2) * α⁻¹) ^ 12 :=
                pow_le_pow_left₀ (inv_nonneg.mpr hsin_pos.le) hinv_le 12
            _ = (π / 2) ^ 12 * α⁻¹ ^ 12 := mul_pow _ _ _
        have hq12 := inv_pow_mul_exp_neg_inv_le 12 hc hα_pos
        calc ‖g₂ (gamma2 α)‖ * (Real.sin α)⁻¹ ^ 12
            ≤ (C * Real.exp (-c / α)) * ((π / 2) ^ 12 * α⁻¹ ^ 12) := by
              have := hb2 α hα; gcongr
          _ = C * (π / 2) ^ 12 * (α⁻¹ ^ 12 * Real.exp (-c / α)) := by ring
          _ ≤ M := by simp only [M]; gcongr
    have hF3 : (𝓕 (f₃ : E24 → ℂ)) ξ = -(σ : ℂ) * f₄ ξ := by
      have hfun3 : (f₃ : E24 → ℂ) = fun x =>
          ∫ t in Set.Ioc (0 : ℝ) 1,
            (g₃ (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)) := funext hf₃
      rw [hfun3, fourier_gaussianIntegral_E24 measurableSet_Ioc
        (h3_cont.aestronglyMeasurable measurableSet_Ioc)
        hIt_cont.aestronglyMeasurable
        (fun t ht => by simpa using ht.1) ?_ ξ,
        integral_Ioc_zero_one_eq_Ioi_one_inv, hf₄, ← integral_const_mul]
      · refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
        have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hs).ne'
        have hinv1 : -1 / (I * ((s⁻¹ : ℝ) : ℂ)) = I * (s : ℂ) := by
          push_cast; field_simp; simp [Complex.I_sq]
        have hpow12 : ((I * ((s⁻¹ : ℝ) : ℂ)) ^ 12)⁻¹ = (s : ℂ) ^ 12 := by
          push_cast; rw [mul_pow, cI_pow_twelve, one_mul, inv_pow, inv_inv]
        rw [hinv1, hpow12]
        have hcoeff : (((s ^ 2)⁻¹ : ℝ) : ℂ) * (g₃ (I * ((s⁻¹ : ℝ) : ℂ)) * I * (s : ℂ) ^ 12) =
            ((s : ℂ) ^ 10 * g₃ (I * (s⁻¹ : ℂ))) * I := by
          push_cast; field_simp
        rw [← mul_assoc, hcoeff, hS3 s hs]
        ring
      · let M : ℝ := C * (((12 : ℕ).factorial : ℝ) * c⁻¹ ^ 12)
        have hmeas : AEStronglyMeasurable
            (fun t : ℝ => ‖g₃ (I * (t : ℂ)) * I‖ * ((I * (t : ℂ)).im ^ 12)⁻¹)
            (volume.restrict (Set.Ioc 0 1)) := by
          have hm1 : AEStronglyMeasurable (fun t : ℝ => g₃ (I * (t : ℂ)) * I)
              (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
            h3_cont.aestronglyMeasurable measurableSet_Ioc
          have hm2 : ContinuousOn (fun t : ℝ => ((I * (t : ℂ)).im ^ 12)⁻¹) (Set.Ioc 0 1) :=
            ((Complex.continuous_im.comp hIt_cont).continuousOn.pow 12).inv₀
              (fun t ht => pow_ne_zero 12 (by simpa using ht.1.ne'))
          exact hm1.norm.mul (hm2.aestronglyMeasurable measurableSet_Ioc)
        refine (integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have ht_pos : 0 < t := ht.1
        rw [show (I * (t : ℂ)).im = t by simp, Real.norm_of_nonneg (by positivity),
          norm_mul, Complex.norm_I, mul_one, ← inv_pow]
        have hq12 := inv_pow_mul_exp_neg_inv_le 12 hc ht_pos
        calc ‖g₃ (I * (t : ℂ))‖ * t⁻¹ ^ 12
            ≤ (C * Real.exp (-c / t)) * t⁻¹ ^ 12 := by have := hb3 t ht; gcongr
          _ = C * (t⁻¹ ^ 12 * Real.exp (-c / t)) := by ring
          _ ≤ M := by simp only [M]; gcongr
    have hF4 : (𝓕 (f₄ : E24 → ℂ)) ξ = -(σ : ℂ) * f₃ ξ := by
      have hfun4 : (f₄ : E24 → ℂ) = fun x =>
          ∫ t in Set.Ioi (1 : ℝ),
            (g₄ (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)) := funext hf₄
      rw [hfun4, fourier_gaussianIntegral_E24 measurableSet_Ioi
        (h4_cont.aestronglyMeasurable measurableSet_Ioi)
        hIt_cont.aestronglyMeasurable
        (fun t ht => by simpa using zero_lt_one.trans ht) ?_ ξ,
        integral_Ioi_one_eq_Ioc_zero_one_inv, hf₃, ← integral_const_mul]
      · refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
        have hinv1 : -1 / (I * ((t⁻¹ : ℝ) : ℂ)) = I * (t : ℂ) := by
          push_cast; field_simp; simp [Complex.I_sq]
        have hpow12 : ((I * ((t⁻¹ : ℝ) : ℂ)) ^ 12)⁻¹ = (t : ℂ) ^ 12 := by
          push_cast; rw [mul_pow, cI_pow_twelve, one_mul, inv_pow, inv_inv]
        rw [hinv1, hpow12]
        have hcoeff : (((t ^ 2)⁻¹ : ℝ) : ℂ) * (g₄ (I * ((t⁻¹ : ℝ) : ℂ)) * I * (t : ℂ) ^ 12) =
            ((t : ℂ) ^ 10 * g₄ (I * (t⁻¹ : ℂ))) * I := by
          push_cast; field_simp
        rw [← mul_assoc, hcoeff, hS4 t ht]
        ring
      · have hmeas : AEStronglyMeasurable
            (fun t : ℝ => ‖g₄ (I * (t : ℂ)) * I‖ * ((I * (t : ℂ)).im ^ 12)⁻¹)
            (volume.restrict (Set.Ioi 1)) := by
          have hm1 : AEStronglyMeasurable (fun t : ℝ => g₄ (I * (t : ℂ)) * I)
              (volume.restrict (Set.Ioi 1)) :=
            h4_cont.aestronglyMeasurable measurableSet_Ioi
          have hm2 : ContinuousOn (fun t : ℝ => ((I * (t : ℂ)).im ^ 12)⁻¹) (Set.Ioi 1) :=
            ((Complex.continuous_im.comp hIt_cont).continuousOn.pow 12).inv₀
              (fun t ht => pow_ne_zero 12 (by simpa using (zero_lt_one.trans ht).ne'))
          exact hm1.norm.mul (hm2.aestronglyMeasurable measurableSet_Ioi)
        refine ((integrableOn_exp_mul_Ioi (a := -c) (by linarith) 1).const_mul C).mono' hmeas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht1 : (1 : ℝ) < t := ht
        have ht_pos : 0 < t := zero_lt_one.trans ht1
        rw [show (I * (t : ℂ)).im = t by simp, Real.norm_of_nonneg (by positivity),
          norm_mul, Complex.norm_I, mul_one]
        have hinv1 : (t ^ 12)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ ht1.le)
        calc ‖g₄ (I * (t : ℂ))‖ * (t ^ 12)⁻¹
            ≤ (C * Real.exp (-c * t)) * 1 := by have := hb4 t ht; gcongr
          _ = C * Real.exp (-c * t) := mul_one _
    rw [hF1, hF2, hF3, hF4]
    ring

/-! #### Instantiation of `a24` (`+1`-eigenfunction) and `b24` (`-1`-eigenfunction) on `ℝ²⁴` -/

private def phi24C (z : ℂ) : ℂ := phi24 (UpperHalfPlane.ofComplex z)
private def aKernel1_24 (z : ℂ) : ℂ := (z + 1) ^ 10 * phi24C (-1 / (z + 1))
private def aKernel2_24 (z : ℂ) : ℂ := (z - 1) ^ 10 * phi24C (-1 / (z - 1))
private def aKernel3_24 (z : ℂ) : ℂ := z ^ 10 * phi24C (-1 / z)
private def aKernel4_24 (z : ℂ) : ℂ := phi24C z

private def psiIC24 (z : ℂ) : ℂ := psiI24 (UpperHalfPlane.ofComplex z)
private def psiSC24 (z : ℂ) : ℂ := psiS24 (UpperHalfPlane.ofComplex z)
private def psiTC24 (z : ℂ) : ℂ := psiT24 (UpperHalfPlane.ofComplex z)

private lemma phi24C_diff : DifferentiableOn ℂ phi24C upperHalfPlaneSet :=
  differentiableOn_ofComplex_of_mdiff phi24_mdifferentiable

private lemma psiIC24_diff : DifferentiableOn ℂ psiIC24 upperHalfPlaneSet :=
  differentiableOn_ofComplex_of_mdiff psiI24_mdifferentiable

private lemma psiSC24_diff : DifferentiableOn ℂ psiSC24 upperHalfPlaneSet :=
  differentiableOn_ofComplex_of_mdiff psiS24_mdifferentiable

private lemma psiTC24_diff : DifferentiableOn ℂ psiTC24 upperHalfPlaneSet :=
  differentiableOn_ofComplex_of_mdiff psiT24_mdifferentiable

private lemma aKernel3_24_diff : DifferentiableOn ℂ aKernel3_24 upperHalfPlaneSet := by
  have hinv : DifferentiableOn ℂ (fun z : ℂ => -1 / z) upperHalfPlaneSet :=
    differentiableOn_const (-1 : ℂ) |>.div differentiableOn_id
      (fun z hz h0 => by simp [upperHalfPlaneSet, h0] at hz)
  have hmaps : Set.MapsTo (fun z : ℂ => -1 / z) upperHalfPlaneSet upperHalfPlaneSet := by
    intro z hz
    change 0 < (-1 / z).im
    rw [im_neg_inv_eq]
    have hnsq : 0 < Complex.normSq z := Complex.normSq_pos.mpr
      (fun h0 => by simp [upperHalfPlaneSet, h0] at hz)
    exact div_pos hz hnsq
  exact (differentiableOn_id.pow 10).mul (phi24C_diff.comp hinv hmaps)

private lemma aKernel1_24_diff : DifferentiableOn ℂ aKernel1_24 upperHalfPlaneSet := by
  have heq : aKernel1_24 = fun z => aKernel3_24 (z + 1) := rfl
  rw [heq]
  exact aKernel3_24_diff.comp (differentiableOn_id.add (differentiableOn_const 1))
    (fun z hz => by simpa [upperHalfPlaneSet] using hz)

private lemma aKernel2_24_diff : DifferentiableOn ℂ aKernel2_24 upperHalfPlaneSet := by
  have heq : aKernel2_24 = fun z => aKernel3_24 (z - 1) := rfl
  rw [heq]
  exact aKernel3_24_diff.comp (differentiableOn_id.sub (differentiableOn_const 1))
    (fun z hz => by simpa [upperHalfPlaneSet] using hz)

private lemma exists_a24_spec :
    ∃ f : 𝓢(E24, ℝ),
      (∀ x : E24, (f x : ℂ) =
        I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
                aKernel1_24 (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (‖x‖ ^ 2 : ℂ))) +
             (∫ α in Set.Ioc (0 : ℝ) (π / 2),
                aKernel2_24 (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (‖x‖ ^ 2 : ℂ))) -
             2 * (∫ t in Set.Ioc (0 : ℝ) 1,
                (aKernel3_24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))) +
             2 * (∫ t in Set.Ioi (1 : ℝ),
                (aKernel4_24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))))) ∧
      (∀ x y : E24, ‖x‖ = ‖y‖ → f x = f y) ∧
      (∀ ξ : E24, 𝓕 (fun x : E24 => (f x : ℂ)) ξ = (1 : ℝ) * (f ξ : ℂ)) := by
  obtain ⟨C, hC, hphi24⟩ := exists_bound_phi24_of_half_le
  refine exists_schwartz_contour_eigenfunc_E24
    aKernel1_24_diff.continuousOn aKernel2_24_diff.continuousOn aKernel3_24_diff.continuousOn
    (show ContinuousOn aKernel4_24 upperHalfPlaneSet from phi24C_diff.continuousOn)
    (C := 1024 * C) (c := π) (by positivity) Real.pi_pos
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (σ := 1) ?_ ?_ ?_ ?_
  · intro α hα
    have him := im_neg_inv_gamma1_add_one hα.1 hα.2
    have hpos : 0 < (-1 / (gamma1 α + 1)).im := by linarith
    set w : ℍ := ⟨-1 / (gamma1 α + 1), hpos⟩
    have hphi : ‖phi24C (-1 / (gamma1 α + 1))‖ ≤ C * Real.exp (-π / α) := by
      rw [phi24C, ofComplex_eq_mk_of_im_pos hpos]
      refine (hphi24 w him.1).trans ?_
      gcongr
      rw [neg_div]
      have hpi := Real.pi_pos
      have hm : 2 * π * (1 / (2 * α)) ≤ 2 * π * w.im := by gcongr; exact him.2
      have heq : 2 * π * (1 / (2 * α)) = π / α := by field_simp
      linarith
    have hn : ‖gamma1 α + 1‖ ≤ 2 := by
      have := norm_add_le (gamma1 α) 1
      rw [norm_gamma1, norm_one] at this; linarith
    unfold aKernel1_24
    rw [norm_mul, norm_pow]
    calc ‖gamma1 α + 1‖ ^ 10 * ‖phi24C (-1 / (gamma1 α + 1))‖
        ≤ 2 ^ 10 * (C * Real.exp (-π / α)) := by gcongr
      _ = 1024 * C * Real.exp (-π / α) := by ring
  · intro α hα
    have him := im_neg_inv_gamma2_sub_one hα.1 hα.2
    have hpos : 0 < (-1 / (gamma2 α - 1)).im := by linarith
    set w : ℍ := ⟨-1 / (gamma2 α - 1), hpos⟩
    have hphi : ‖phi24C (-1 / (gamma2 α - 1))‖ ≤ C * Real.exp (-π / α) := by
      rw [phi24C, ofComplex_eq_mk_of_im_pos hpos]
      refine (hphi24 w him.1).trans ?_
      gcongr
      rw [neg_div]
      have hm : 2 * π * (1 / (2 * α)) ≤ 2 * π * w.im := by
        have := Real.pi_pos; gcongr; exact him.2
      have heq : 2 * π * (1 / (2 * α)) = π / α := by field_simp
      linarith
    have hn : ‖gamma2 α - 1‖ ≤ 2 := by
      have := norm_sub_le (gamma2 α) 1
      rw [norm_gamma2, norm_one] at this; linarith
    unfold aKernel2_24
    rw [norm_mul, norm_pow]
    calc ‖gamma2 α - 1‖ ^ 10 * ‖phi24C (-1 / (gamma2 α - 1))‖
        ≤ 2 ^ 10 * (C * Real.exp (-π / α)) := by gcongr
      _ = 1024 * C * Real.exp (-π / α) := by ring
  · intro t ht
    have hinv : -1 / (I * (t : ℂ)) = I * ((t⁻¹ : ℝ) : ℂ) := by
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
      push_cast; field_simp; simp [Complex.I_sq]
    have hpos : 0 < (I * ((t⁻¹ : ℝ) : ℂ)).im := by simpa using inv_pos.mpr ht.1
    set w : ℍ := ⟨I * ((t⁻¹ : ℝ) : ℂ), hpos⟩
    have hw_im : w.im = t⁻¹ := by simp [w]
    have hw_half : 1 / 2 ≤ w.im := by
      rw [hw_im]; have : 1 ≤ t⁻¹ := (one_le_inv₀ ht.1).mpr ht.2; linarith
    have hphi : ‖phi24C (-1 / (I * (t : ℂ)))‖ ≤ C * Real.exp (-π / t) := by
      rw [hinv, phi24C, ofComplex_eq_mk_of_im_pos hpos]
      refine (hphi24 w hw_half).trans ?_
      gcongr
      rw [hw_im, div_eq_mul_inv]
      have := mul_pos Real.pi_pos (inv_pos.mpr ht.1)
      linarith
    have hnt : ‖I * (t : ℂ)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg ht.1.le]; exact ht.2
    unfold aKernel3_24
    rw [norm_mul, norm_pow]
    calc ‖I * (t : ℂ)‖ ^ 10 * ‖phi24C (-1 / (I * (t : ℂ)))‖
        ≤ 1 ^ 10 * (C * Real.exp (-π / t)) := by gcongr
      _ ≤ 1024 * C * Real.exp (-π / t) := by nlinarith [Real.exp_pos (-π / t)]
  · intro t ht
    have hpos : 0 < (I * (t : ℂ)).im := by simpa using zero_lt_one.trans ht
    set w : ℍ := ⟨I * (t : ℂ), hpos⟩
    have hw_im : w.im = t := by simp [w]
    unfold aKernel4_24 phi24C
    rw [ofComplex_eq_mk_of_im_pos hpos]
    refine (hphi24 w (by rw [hw_im]; linarith [ht.out])).trans ?_
    rw [hw_im]
    have hexp : Real.exp (-2 * π * t) ≤ Real.exp (-π * t) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, zero_lt_one.trans ht])
    nlinarith [Real.exp_pos (-π * t)]
  · intro α hα
    have him1 : 0 < (-1 / (gamma1 α + 1)).im := by
      linarith [(im_neg_inv_gamma1_add_one hα.1 hα.2).1]
    have him2 : 0 < (-1 / (gamma2 α - 1)).im := by
      linarith [(im_neg_inv_gamma2_sub_one hα.1 hα.2).1]
    have hw_eq : (⟨-1 / (gamma2 α - 1), him2⟩ : ℍ) = negConj ⟨-1 / (gamma1 α + 1), him1⟩ := by
      apply UpperHalfPlane.ext
      simp only [coe_negConj, map_div₀, map_neg, map_one, map_add]
      have hnc := negConj_gamma1 α
      have hne1 : gamma1 α + 1 ≠ 0 := fun h0 => by
        have := congrArg Complex.im h0
        simp only [Complex.add_im, gamma1_im, Complex.one_im, add_zero, Complex.zero_im] at this
        exact (Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos, hα.2])).ne' this
      have hne2 : gamma2 α - 1 ≠ 0 := fun h0 => by
        have := congrArg Complex.im h0
        simp only [Complex.sub_im, gamma2_im, Complex.one_im, sub_zero, Complex.zero_im] at this
        exact (Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos, hα.2])).ne' this
      have hsub : gamma2 α - 1 = -(starRingEnd ℂ (gamma1 α) + 1) := by
        linear_combination hnc.symm
      rw [hsub]; field_simp
    unfold aKernel1_24 aKernel2_24 phi24C
    rw [ofComplex_eq_mk_of_im_pos him1, ofComplex_eq_mk_of_im_pos him2, hw_eq, phi24_negConj,
      map_mul, map_pow, map_add, map_one]
    have hsub : gamma2 α - 1 = -(starRingEnd ℂ (gamma1 α) + 1) := by
      linear_combination (negConj_gamma1 α).symm
    rw [hsub]; ring
  · intro t ht
    have hinv : -1 / (I * (t : ℂ)) = I * ((t⁻¹ : ℝ) : ℂ) := by
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
      push_cast; field_simp; simp [Complex.I_sq]
    have hpos : 0 < t⁻¹ := inv_pos.mpr ht.1
    unfold aKernel3_24 phi24C
    rw [hinv, ofComplex_eq_mk_of_im_pos (by simpa using hpos)]
    have hpow10 : (I * (t : ℂ)) ^ 10 = ((-(t ^ 10) : ℝ) : ℂ) := by
      push_cast; rw [mul_pow, cI_pow_ten]; ring
    rw [hpow10, Complex.im_ofReal_mul,
      show (⟨I * ((t⁻¹ : ℝ) : ℂ), _⟩ : ℍ) = imPt t⁻¹ hpos from rfl,
      im_eq_zero_of_negConj_eq phi24_negConj t⁻¹ hpos, mul_zero]
  · intro t ht
    have hpos : 0 < t := zero_lt_one.trans ht
    unfold aKernel4_24 phi24C
    rw [ofComplex_eq_mk_of_im_pos (by simpa using hpos)]
    exact im_eq_zero_of_negConj_eq phi24_negConj t hpos
  · intro α hα
    have him1 : 0 < (-1 / (gamma1 α + 1)).im := by
      linarith [(im_neg_inv_gamma1_add_one hα.1 hα.2).1]
    have him2 : 0 < (-1 / (gamma2 α - 1)).im := by
      linarith [(im_neg_inv_gamma2_sub_one hα.1 hα.2).1]
    have hu : gamma2 α ≠ 0 := fun h0 => by
      have := norm_gamma2 α; simp [h0] at this
    have hu1 : gamma2 α - 1 ≠ 0 := fun h0 => by
      have := congrArg Complex.im h0
      simp only [Complex.sub_im, gamma2_im, Complex.one_im, sub_zero, Complex.zero_im] at this
      exact (Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos, hα.2])).ne' this
    have hw_eq : (⟨-1 / (gamma1 α + 1), him1⟩ : ℍ) =
        (-1 : ℝ) +ᵥ (⟨-1 / (gamma2 α - 1), him2⟩ : ℍ) := by
      apply UpperHalfPlane.ext
      simp only [UpperHalfPlane.coe_vadd, Complex.ofReal_neg, Complex.ofReal_one]
      rw [← neg_one_div_gamma2 α]
      have hsub : -1 / gamma2 α + 1 = (gamma2 α - 1) / gamma2 α := by field_simp; ring
      rw [hsub]
      field_simp
      ring
    unfold aKernel1_24 aKernel2_24 phi24C
    rw [ofComplex_eq_mk_of_im_pos him1, ofComplex_eq_mk_of_im_pos him2, hw_eq, phi24_vadd_neg_one,
      ← neg_one_div_gamma2 α]
    simp only [Complex.ofReal_one, one_mul]
    have hpow : gamma2 α ^ 10 * (-1 / gamma2 α + 1) ^ 10 = (gamma2 α - 1) ^ 10 := by
      rw [← mul_pow]; congr 1; field_simp; ring
    rw [← mul_assoc, hpow]
  · intro α hα
    have him1 : 0 < (-1 / (gamma1 α + 1)).im := by
      linarith [(im_neg_inv_gamma1_add_one hα.1 hα.2).1]
    have him2 : 0 < (-1 / (gamma2 α - 1)).im := by
      linarith [(im_neg_inv_gamma2_sub_one hα.1 hα.2).1]
    have hv : gamma1 α ≠ 0 := fun h0 => by
      have := norm_gamma1 α; simp [h0] at this
    have hv1 : gamma1 α + 1 ≠ 0 := fun h0 => by
      have := congrArg Complex.im h0
      simp only [Complex.add_im, gamma1_im, Complex.one_im, add_zero, Complex.zero_im] at this
      exact (Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos, hα.2])).ne' this
    have hw_eq : (⟨-1 / (gamma2 α - 1), him2⟩ : ℍ) =
        (1 : ℝ) +ᵥ (⟨-1 / (gamma1 α + 1), him1⟩ : ℍ) := by
      apply UpperHalfPlane.ext
      simp only [UpperHalfPlane.coe_vadd, Complex.ofReal_one]
      rw [← neg_one_div_gamma1 α]
      have hsub : -1 / gamma1 α - 1 = -(gamma1 α + 1) / gamma1 α := by field_simp; ring
      rw [hsub]
      field_simp
      ring
    unfold aKernel1_24 aKernel2_24 phi24C
    rw [ofComplex_eq_mk_of_im_pos him1, ofComplex_eq_mk_of_im_pos him2, hw_eq, phi24_vadd_one,
      ← neg_one_div_gamma1 α]
    simp only [Complex.ofReal_one, one_mul]
    have hpow : gamma1 α ^ 10 * (-1 / gamma1 α - 1) ^ 10 = (gamma1 α + 1) ^ 10 := by
      rw [← mul_pow]
      have hinner : gamma1 α * (-1 / gamma1 α - 1) = -(gamma1 α + 1) := by field_simp; ring
      rw [hinner, neg_pow, show (-1 : ℂ) ^ 10 = 1 by norm_num, one_mul]
    rw [← mul_assoc, hpow]
  · intro s hs
    have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hs).ne'
    have hinv : -1 / (I * (s⁻¹ : ℂ)) = I * (s : ℂ) := by field_simp; simp [Complex.I_sq]
    unfold aKernel3_24 aKernel4_24
    rw [hinv, mul_pow, cI_pow_ten]
    simp only [Complex.ofReal_one]
    field_simp
  · intro t ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
    have hinv : -1 / (I * (t : ℂ)) = I * (t⁻¹ : ℂ) := by field_simp; simp [Complex.I_sq]
    unfold aKernel3_24 aKernel4_24
    rw [hinv, mul_pow, cI_pow_ten]
    simp only [Complex.ofReal_one]
    ring

/-- Radial real Schwartz Fourier `+1`-eigenfunction `a24` on `ℝ²⁴`. -/
def a24 : 𝓢(E24, ℝ) := Classical.choose exists_a24_spec

private theorem a24_apply (x : E24) :
    (a24 x : ℂ) =
      I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
              aKernel1_24 (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (‖x‖ ^ 2 : ℂ))) +
           (∫ α in Set.Ioc (0 : ℝ) (π / 2),
              aKernel2_24 (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (‖x‖ ^ 2 : ℂ))) -
           2 * (∫ t in Set.Ioc (0 : ℝ) 1,
              (aKernel3_24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))) +
           2 * (∫ t in Set.Ioi (1 : ℝ),
              (aKernel4_24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)))) :=
  (Classical.choose_spec exists_a24_spec).1 x

/-- Radial symmetry of `a24` on `ℝ²⁴`. -/
theorem a24_radial (x y : E24) (hxy : ‖x‖ = ‖y‖) : a24 x = a24 y :=
  (Classical.choose_spec exists_a24_spec).2.1 x y hxy

/-- Exact Fourier `+1`-eigenfunction identity `𝓕 a24 = +a24` on `ℝ²⁴`. -/
theorem fourier_a24 (ξ : E24) : 𝓕 (fun x : E24 => (a24 x : ℂ)) ξ = (a24 ξ : ℂ) := by
  have h := (Classical.choose_spec exists_a24_spec).2.2 ξ
  change 𝓕 (fun x : E24 => (a24 x : ℂ)) ξ = (1 : ℝ) * (a24 ξ : ℂ) at h
  simpa using h

private lemma psiT24_eq_neg_pow_ten_mul_psiI24_add_one (z : ℍ) :
    psiT24 z = -((z : ℂ) + 1) ^ 10 * psiI24 (ModularGroup.S • ((1 : ℝ) +ᵥ z)) := by
  rw [← psiS24_vadd_one z]
  have h := z_pow_ten_mul_psiI24_S_smul ((1 : ℝ) +ᵥ z)
  have hv : (((1 : ℝ) +ᵥ z : ℍ) : ℂ) = (z : ℂ) + 1 := by
    simp [UpperHalfPlane.coe_vadd, add_comm]
  rw [hv] at h
  linear_combination h

private lemma psiT24_eq_neg_pow_ten_mul_psiI24_sub_one (z : ℍ) :
    psiT24 z = -((z : ℂ) - 1) ^ 10 * psiI24 (ModularGroup.S • ((-1 : ℝ) +ᵥ z)) := by
  have hS : psiS24 ((-1 : ℝ) +ᵥ z) = psiT24 z := by
    have h := psiT24_vadd_one ((-1 : ℝ) +ᵥ z)
    rw [vadd_vadd, add_neg_cancel, zero_vadd] at h
    exact h.symm
  rw [← hS]
  have h := z_pow_ten_mul_psiI24_S_smul ((-1 : ℝ) +ᵥ z)
  have hv : (((-1 : ℝ) +ᵥ z : ℍ) : ℂ) = (z : ℂ) - 1 := by
    simp [UpperHalfPlane.coe_vadd, sub_eq_add_neg, add_comm]
  rw [hv] at h
  linear_combination h

private lemma exists_b24_spec :
    ∃ f : 𝓢(E24, ℝ),
      (∀ x : E24, (f x : ℂ) =
        I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
                psiTC24 (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (‖x‖ ^ 2 : ℂ))) +
             (∫ α in Set.Ioc (0 : ℝ) (π / 2),
                psiTC24 (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (‖x‖ ^ 2 : ℂ))) -
             2 * (∫ t in Set.Ioc (0 : ℝ) 1,
                (psiSC24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))) +
             2 * (∫ t in Set.Ioi (1 : ℝ),
                (psiIC24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))))) ∧
      (∀ x y : E24, ‖x‖ = ‖y‖ → f x = f y) ∧
      (∀ ξ : E24, 𝓕 (fun x : E24 => (f x : ℂ)) ξ = (-1 : ℝ) * (f ξ : ℂ)) := by
  obtain ⟨C, hC, hpsiI⟩ := exists_bound_psiI24_of_half_le
  refine exists_schwartz_contour_eigenfunc_E24
    psiTC24_diff.continuousOn psiTC24_diff.continuousOn psiSC24_diff.continuousOn
    psiIC24_diff.continuousOn (C := 1024 * C) (c := π / 2) (by positivity) (by positivity)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (σ := -1) ?_ ?_ ?_ ?_
  · intro α hα
    have hg1_pos := gamma1_im_pos hα.1 hα.2
    set z : ℍ := ⟨gamma1 α, hg1_pos⟩
    have him := im_neg_inv_gamma1_add_one hα.1 hα.2
    set w : ℍ := ModularGroup.S • ((1 : ℝ) +ᵥ z)
    have hw_coe : (w : ℂ) = -1 / (gamma1 α + 1) := by
      simp only [w, z, UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_vadd,
        Complex.ofReal_one, neg_div, one_div]
      rw [← inv_neg]; congr 1; ring
    have hw_im : w.im = (-1 / (gamma1 α + 1)).im := congrArg Complex.im hw_coe
    have hpsi : ‖psiI24 w‖ ≤ C * Real.exp (-(π / 2) / α) := by
      refine (hpsiI w (by rw [hw_im]; exact him.1)).trans ?_
      gcongr
      rw [hw_im, show -(π / 2) / α = -(π * (1 / (2 * α))) by ring]
      have hm : π * (1 / (2 * α)) ≤ π * (-1 / (gamma1 α + 1)).im := by
        have := Real.pi_pos; gcongr; exact him.2
      linarith
    have hn : ‖gamma1 α + 1‖ ≤ 2 := by
      have := norm_add_le (gamma1 α) 1
      rw [norm_gamma1, norm_one] at this; linarith
    unfold psiTC24
    rw [ofComplex_eq_mk_of_im_pos hg1_pos, psiT24_eq_neg_pow_ten_mul_psiI24_add_one z]
    change ‖-((gamma1 α + 1) ^ 10) * psiI24 w‖ ≤ _
    rw [norm_mul, norm_neg, norm_pow]
    calc ‖gamma1 α + 1‖ ^ 10 * ‖psiI24 w‖
        ≤ 2 ^ 10 * (C * Real.exp (-(π / 2) / α)) := by gcongr
      _ = 1024 * C * Real.exp (-(π / 2) / α) := by ring
  · intro α hα
    have hg2_pos := gamma2_im_pos hα.1 hα.2
    set z : ℍ := ⟨gamma2 α, hg2_pos⟩
    have him := im_neg_inv_gamma2_sub_one hα.1 hα.2
    set w : ℍ := ModularGroup.S • ((-1 : ℝ) +ᵥ z)
    have hw_coe : (w : ℂ) = -1 / (gamma2 α - 1) := by
      simp only [w, z, UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_vadd,
        Complex.ofReal_neg, Complex.ofReal_one, neg_div, one_div]
      rw [← inv_neg]; congr 1; ring
    have hw_im : w.im = (-1 / (gamma2 α - 1)).im := congrArg Complex.im hw_coe
    have hpsi : ‖psiI24 w‖ ≤ C * Real.exp (-(π / 2) / α) := by
      refine (hpsiI w (by rw [hw_im]; exact him.1)).trans ?_
      gcongr
      rw [hw_im, show -(π / 2) / α = -(π * (1 / (2 * α))) by ring]
      have hm : π * (1 / (2 * α)) ≤ π * (-1 / (gamma2 α - 1)).im := by
        have := Real.pi_pos; gcongr; exact him.2
      linarith
    have hn : ‖gamma2 α - 1‖ ≤ 2 := by
      have := norm_sub_le (gamma2 α) 1
      rw [norm_gamma2, norm_one] at this; linarith
    unfold psiTC24
    rw [ofComplex_eq_mk_of_im_pos hg2_pos, psiT24_eq_neg_pow_ten_mul_psiI24_sub_one z]
    change ‖-((gamma2 α - 1) ^ 10) * psiI24 w‖ ≤ _
    rw [norm_mul, norm_neg, norm_pow]
    calc ‖gamma2 α - 1‖ ^ 10 * ‖psiI24 w‖
        ≤ 2 ^ 10 * (C * Real.exp (-(π / 2) / α)) := by gcongr
      _ = 1024 * C * Real.exp (-(π / 2) / α) := by ring
  · intro t ht
    have hpos : 0 < t := ht.1
    set z : ℍ := imPt t hpos
    have hEq := psiS24_imPt_eq_pow_ten_mul_psiI24 t hpos
    have hw_half : 1 / 2 ≤ (imPt t⁻¹ (inv_pos.mpr hpos)).im := by
      have : 1 ≤ t⁻¹ := (one_le_inv₀ hpos).mpr ht.2
      simp [imPt]; linarith
    unfold psiSC24
    rw [ofComplex_eq_mk_of_im_pos (by simpa using hpos)]
    change ‖psiS24 z‖ ≤ _
    rw [hEq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hpos.le 10)]
    have hpsi := hpsiI (imPt t⁻¹ (inv_pos.mpr hpos)) hw_half
    have him : (imPt t⁻¹ (inv_pos.mpr hpos)).im = t⁻¹ := by simp [imPt]
    rw [him] at hpsi
    have hexp : Real.exp (-π * t⁻¹) ≤ Real.exp (-(π / 2) / t) := by
      apply Real.exp_le_exp.mpr
      rw [div_eq_mul_inv]
      have := mul_pos Real.pi_pos (inv_pos.mpr hpos)
      linarith
    have ht10 : t ^ 10 ≤ 1 := pow_le_one₀ hpos.le ht.2
    calc t ^ 10 * ‖psiI24 (imPt t⁻¹ (inv_pos.mpr hpos))‖
        ≤ 1 * (C * Real.exp (-π * t⁻¹)) := by gcongr
      _ ≤ 1024 * C * Real.exp (-(π / 2) / t) := by
          have := Real.exp_pos (-(π / 2) / t); nlinarith
  · intro t ht
    have hpos : 0 < t := zero_lt_one.trans ht
    unfold psiIC24
    rw [ofComplex_eq_mk_of_im_pos (by simpa using hpos)]
    have hpsi := hpsiI (imPt t hpos) (by simp [imPt]; linarith [ht.out])
    have him : (imPt t hpos).im = t := by simp [imPt]
    rw [him] at hpsi
    have hexp : Real.exp (-π * t) ≤ Real.exp (-(π / 2) * t) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, hpos])
    change ‖psiI24 (imPt t hpos)‖ ≤ _
    nlinarith [Real.exp_pos (-(π / 2) * t)]
  · intro α hα
    have hg1 := gamma1_im_pos hα.1 hα.2
    have hg2 := gamma2_im_pos hα.1 hα.2
    have hnc : (⟨gamma2 α, hg2⟩ : ℍ) = negConj ⟨gamma1 α, hg1⟩ :=
      UpperHalfPlane.ext (negConj_gamma1 α).symm
    unfold psiTC24
    rw [ofComplex_eq_mk_of_im_pos hg1, ofComplex_eq_mk_of_im_pos hg2, hnc, psiT24_negConj]
  · intro t ht
    unfold psiSC24
    rw [ofComplex_eq_mk_of_im_pos (by simpa using ht.1)]
    exact im_eq_zero_of_negConj_eq psiS24_negConj t ht.1
  · intro t ht
    have hpos : 0 < t := zero_lt_one.trans ht
    unfold psiIC24
    rw [ofComplex_eq_mk_of_im_pos (by simpa using hpos)]
    exact im_eq_zero_of_negConj_eq psiI24_negConj t hpos
  · intro α hα
    have hg1 := gamma1_im_pos hα.1 hα.2
    have hg2 := gamma2_im_pos hα.1 hα.2
    set z1 : ℍ := ⟨gamma1 α, hg1⟩
    set z2 : ℍ := ⟨gamma2 α, hg2⟩
    have hS : ModularGroup.S • z2 = z1 := by
      apply UpperHalfPlane.ext
      simp only [z1, z2, UpperHalfPlane.modular_S_smul]
      rw [inv_neg, ← one_div, ← neg_div]
      exact neg_one_div_gamma2 α
    unfold psiTC24
    rw [ofComplex_eq_mk_of_im_pos hg1, ofComplex_eq_mk_of_im_pos hg2]
    change (z2 : ℂ) ^ 10 * psiT24 z1 = ((-1 : ℝ) : ℂ) * psiT24 z2
    rw [← hS, z_pow_ten_mul_psiT24_S_smul]
    simp
  · intro α hα
    have hg1 := gamma1_im_pos hα.1 hα.2
    have hg2 := gamma2_im_pos hα.1 hα.2
    set z1 : ℍ := ⟨gamma1 α, hg1⟩
    set z2 : ℍ := ⟨gamma2 α, hg2⟩
    have hS : ModularGroup.S • z1 = z2 := by
      apply UpperHalfPlane.ext
      simp only [z1, z2, UpperHalfPlane.modular_S_smul]
      rw [inv_neg, ← one_div, ← neg_div]
      exact neg_one_div_gamma1 α
    unfold psiTC24
    rw [ofComplex_eq_mk_of_im_pos hg1, ofComplex_eq_mk_of_im_pos hg2]
    change (z1 : ℂ) ^ 10 * psiT24 z2 = ((-1 : ℝ) : ℂ) * psiT24 z1
    rw [← hS, z_pow_ten_mul_psiT24_S_smul]
    simp
  · intro s hs
    have hpos : 0 < s := zero_lt_one.trans hs
    have hinv_pos : 0 < s⁻¹ := inv_pos.mpr hpos
    set z : ℍ := imPt s hpos
    have hS : ModularGroup.S • z = imPt s⁻¹ hinv_pos := by
      apply UpperHalfPlane.ext
      simp only [z, UpperHalfPlane.modular_S_smul, coe_imPt]
      have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      push_cast; field_simp; simp [Complex.I_sq]
    have h := z_pow_ten_mul_psiS24_S_smul z
    rw [hS] at h
    have hz10 : (z : ℂ) ^ 10 = -((s : ℂ) ^ 10) := by
      simp only [z, coe_imPt]; rw [mul_pow, cI_pow_ten]; ring
    rw [hz10] at h
    unfold psiSC24 psiIC24
    rw [← Complex.ofReal_inv, ofComplex_eq_mk_of_im_pos (by simpa using hpos),
      ofComplex_eq_mk_of_im_pos (by simpa using hinv_pos)]
    change (s : ℂ) ^ 10 * psiS24 (imPt s⁻¹ hinv_pos) = -((-1 : ℝ) : ℂ) * psiI24 z
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_neg, one_mul]
    linear_combination -h
  · intro t ht
    have hpos : 0 < t := ht.1
    have hinv_pos : 0 < t⁻¹ := inv_pos.mpr hpos
    set z : ℍ := imPt t hpos
    have hS : ModularGroup.S • z = imPt t⁻¹ hinv_pos := by
      apply UpperHalfPlane.ext
      simp only [z, UpperHalfPlane.modular_S_smul, coe_imPt]
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      push_cast; field_simp; simp [Complex.I_sq]
    have h := z_pow_ten_mul_psiI24_S_smul z
    rw [hS] at h
    have hz10 : (z : ℂ) ^ 10 = -((t : ℂ) ^ 10) := by
      simp only [z, coe_imPt]; rw [mul_pow, cI_pow_ten]; ring
    rw [hz10] at h
    unfold psiSC24 psiIC24
    rw [← Complex.ofReal_inv, ofComplex_eq_mk_of_im_pos (by simpa using hpos),
      ofComplex_eq_mk_of_im_pos (by simpa using hinv_pos)]
    change (t : ℂ) ^ 10 * psiI24 (imPt t⁻¹ hinv_pos) = -((-1 : ℝ) : ℂ) * psiS24 z
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_neg, one_mul]
    linear_combination -h

/-- Radial real Schwartz Fourier `-1`-eigenfunction `b24` on `ℝ²⁴`. -/
def b24 : 𝓢(E24, ℝ) := Classical.choose exists_b24_spec

private theorem b24_apply (x : E24) :
    (b24 x : ℂ) =
      I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
              psiTC24 (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (‖x‖ ^ 2 : ℂ))) +
           (∫ α in Set.Ioc (0 : ℝ) (π / 2),
              psiTC24 (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (‖x‖ ^ 2 : ℂ))) -
           2 * (∫ t in Set.Ioc (0 : ℝ) 1,
              (psiSC24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))) +
           2 * (∫ t in Set.Ioi (1 : ℝ),
              (psiIC24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)))) :=
  (Classical.choose_spec exists_b24_spec).1 x

/-- Radial symmetry of `b24` on `ℝ²⁴`. -/
theorem b24_radial (x y : E24) (hxy : ‖x‖ = ‖y‖) : b24 x = b24 y :=
  (Classical.choose_spec exists_b24_spec).2.1 x y hxy

/-- Exact Fourier `-1`-eigenfunction identity `𝓕 b24 = -b24` on `ℝ²⁴`. -/
theorem fourier_b24 (ξ : E24) : 𝓕 (fun x : E24 => (b24 x : ℂ)) ξ = -(b24 ξ : ℂ) := by
  have h := (Classical.choose_spec exists_b24_spec).2.2 ξ
  change 𝓕 (fun x : E24 => (b24 x : ℂ)) ξ = (-1 : ℝ) * (b24 ξ : ℂ) at h
  simpa using h

/-! ### Section 3: Contour deformation, values at `0`, and `g₂₄(x) ≤ 0` for `‖x‖ ≥ 2` -/

/-! #### Passing `ε → 0⁺` in the master contour identity -/

private lemma tendsto_sin_nhdsGT :
    Filter.Tendsto Real.sin (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · simpa [Real.sin_zero] using (Real.continuous_sin.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
    exact Real.sin_pos_of_pos_of_lt_pi hε.1 hε.2

private lemma tendsto_mul_exp_neg_div_nhdsGT {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    Filter.Tendsto (fun ε : ℝ => C * Real.exp (-c / ε)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  refine squeeze_zero' ?_ ?_
    (show Filter.Tendsto (fun ε : ℝ => (C * c⁻¹) * ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) by
      have hc' : Continuous (fun ε : ℝ => (C * c⁻¹) * ε) := continuous_const.mul continuous_id
      simpa using (hc'.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin] with ε _
    positivity
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have h1 := inv_pow_mul_exp_neg_inv_le 1 hc hε
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul] at h1
    have h2 : Real.exp (-c / ε) ≤ c⁻¹ * ε := by
      have hm := mul_le_mul_of_nonneg_left h1 hε.le
      rw [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul] at hm
      linarith
    calc C * Real.exp (-c / ε) ≤ C * (c⁻¹ * ε) := by gcongr
      _ = (C * c⁻¹) * ε := by ring

private lemma contour_sum_at_T
    {g₁ g₂ g₃ g₄ : ℂ → ℂ}
    (hg₃ : DifferentiableOn ℂ g₃ upperHalfPlaneSet)
    (hc1 : ContinuousOn g₁ upperHalfPlaneSet)
    (hc2 : ContinuousOn g₂ upperHalfPlaneSet)
    (hrel : ∀ z ∈ upperHalfPlaneSet, g₁ z + g₂ z - 2 * g₃ z = 2 * g₄ z)
    (hshift1 : ∀ z ∈ upperHalfPlaneSet, g₁ (z - 1) = g₃ z)
    (hshift2 : ∀ z ∈ upperHalfPlaneSet, g₂ (z + 1) = g₃ z)
    {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hb1 : ∀ α ∈ Set.Ioc (0 : ℝ) (π / 2), ‖g₁ (gamma1 α)‖ ≤ C * Real.exp (-c / α))
    (hb2 : ∀ α ∈ Set.Ioc (0 : ℝ) (π / 2), ‖g₂ (gamma2 α)‖ ≤ C * Real.exp (-c / α))
    (hb3 : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖g₃ (I * (t : ℂ))‖ ≤ C * Real.exp (-c / t))
    (hbot : ∀ (u ε : ℝ), 0 < ε → ε ≤ π / 2 → |u| ≤ 1 - Real.cos ε →
      ‖g₃ ((u : ℂ) + (Real.sin ε : ℂ) * I)‖ ≤ C * Real.exp (-c / ε))
    (r : ℝ) {T : ℝ} (hT : 1 < T) :
    I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
            g₁ (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (r ^ 2 : ℂ))) +
         (∫ α in Set.Ioc (0 : ℝ) (π / 2),
            g₂ (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (r ^ 2 : ℂ))) -
         2 * (∫ t in Set.Ioc (0 : ℝ) 1,
            (g₃ (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))) +
         2 * (∫ t in (1 : ℝ)..T,
            (g₄ (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ)))) =
    4 * ((Real.sin (π * r ^ 2 / 2) : ℝ) : ℂ) ^ 2 *
      (∫ t in Set.Ioc (0 : ℝ) T,
        g₃ (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))) +
    I * (∫ u in (0 : ℝ)..1,
      (g₃ ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (r ^ 2 : ℂ)) -
        g₃ ((u : ℂ) - 1 + (T : ℂ) * I)) *
        cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))) := by
  have hγ1_cont : Continuous gamma1 :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).neg
  have hγ1'_cont : Continuous gamma1' :=
    continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))
  have hγ2_cont : Continuous gamma2 :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hγ2'_cont : Continuous gamma2' :=
    continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))
  have hIt_cont : Continuous (fun t : ℝ => I * (t : ℂ)) :=
    continuous_const.mul Complex.continuous_ofReal
  have hi1 : IntegrableOn (fun α : ℝ =>
      g₁ (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (r ^ 2 : ℂ)))
      (Set.Ioc 0 (π / 2)) volume := by
    have hcont : ContinuousOn (fun α : ℝ =>
        g₁ (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (r ^ 2 : ℂ)))
        (Set.Ioc 0 (π / 2)) :=
      ((hc1.comp hγ1_cont.continuousOn
        (fun α (hα : α ∈ Set.Ioc 0 (π / 2)) => gamma1_im_pos hα.1 hα.2)).mul
        hγ1'_cont.continuousOn).mul (Complex.continuous_exp.comp
          ((continuous_const.mul hγ1_cont).mul continuous_const)).continuousOn
    refine (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα
    rw [norm_mul, norm_mul, norm_gamma1', mul_one, Complex.norm_exp]
    have hre : (π * I * gamma1 α * (r ^ 2 : ℂ)).re = -π * Real.sin α * r ^ 2 := by
      have : π * I * gamma1 α * (r ^ 2 : ℂ) = ((π * r ^ 2 : ℝ) : ℂ) * (I * gamma1 α) := by
        push_cast; ring
      rw [this, Complex.re_ofReal_mul, Complex.I_mul_re, gamma1_im]; ring
    rw [hre]
    have h1 : Real.exp (-c / α) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (div_pos hc hα.1).le)
    have h2 : Real.exp (-π * Real.sin α * r ^ 2) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have hs := Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos, hα.2])
      have hnn : 0 ≤ π * Real.sin α * r ^ 2 := by positivity
      linarith
    calc ‖g₁ (gamma1 α)‖ * Real.exp (-π * Real.sin α * r ^ 2)
        ≤ (C * Real.exp (-c / α)) * 1 :=
          mul_le_mul (hb1 α hα) h2 (Real.exp_pos _).le (by positivity)
      _ ≤ C * 1 := by nlinarith
      _ = C := mul_one C
  have hi2 : IntegrableOn (fun α : ℝ =>
      g₂ (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (r ^ 2 : ℂ)))
      (Set.Ioc 0 (π / 2)) volume := by
    have hcont : ContinuousOn (fun α : ℝ =>
        g₂ (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (r ^ 2 : ℂ)))
        (Set.Ioc 0 (π / 2)) :=
      ((hc2.comp hγ2_cont.continuousOn
        (fun α (hα : α ∈ Set.Ioc 0 (π / 2)) => gamma2_im_pos hα.1 hα.2)).mul
        hγ2'_cont.continuousOn).mul (Complex.continuous_exp.comp
          ((continuous_const.mul hγ2_cont).mul continuous_const)).continuousOn
    refine (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα
    rw [norm_mul, norm_mul, norm_gamma2', mul_one, Complex.norm_exp]
    have hre : (π * I * gamma2 α * (r ^ 2 : ℂ)).re = -π * Real.sin α * r ^ 2 := by
      have : π * I * gamma2 α * (r ^ 2 : ℂ) = ((π * r ^ 2 : ℝ) : ℂ) * (I * gamma2 α) := by
        push_cast; ring
      rw [this, Complex.re_ofReal_mul, Complex.I_mul_re, gamma2_im]; ring
    rw [hre]
    have h1 : Real.exp (-c / α) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (div_pos hc hα.1).le)
    have h2 : Real.exp (-π * Real.sin α * r ^ 2) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have hs := Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos, hα.2])
      have hnn : 0 ≤ π * Real.sin α * r ^ 2 := by positivity
      linarith
    calc ‖g₂ (gamma2 α)‖ * Real.exp (-π * Real.sin α * r ^ 2)
        ≤ (C * Real.exp (-c / α)) * 1 :=
          mul_le_mul (hb2 α hα) h2 (Real.exp_pos _).le (by positivity)
      _ ≤ C * 1 := by nlinarith
      _ = C := mul_one C
  have hi3_base : IntegrableOn (fun t : ℝ =>
      g₃ (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ)))
      (Set.Ioc 0 1) volume := by
    have hcont : ContinuousOn (fun t : ℝ =>
        g₃ (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))) (Set.Ioc 0 1) :=
      (hg₃.continuousOn.comp hIt_cont.continuousOn
        (fun t ht => by simpa [upperHalfPlaneSet] using ht.1)).mul
        (Complex.continuous_exp.comp
          ((continuous_const.mul hIt_cont).mul continuous_const)).continuousOn
    refine (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul, Complex.norm_exp]
    have hre : (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ)).re = -π * t * r ^ 2 := by
      have : π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ) = ((-π * t * r ^ 2 : ℝ) : ℂ) := by
        push_cast; ring_nf; simp only [Complex.I_sq]; ring
      rw [this, Complex.ofReal_re]
    rw [hre]
    have h1 : Real.exp (-c / t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (div_pos hc ht.1).le)
    have h2 : Real.exp (-π * t * r ^ 2) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have ht0 : 0 < t := ht.1
      have hnn : 0 ≤ π * t * r ^ 2 := by positivity
      linarith
    calc ‖g₃ (I * (t : ℂ))‖ * Real.exp (-π * t * r ^ 2)
        ≤ (C * Real.exp (-c / t)) * 1 :=
          mul_le_mul (hb3 t ht) h2 (Real.exp_pos _).le (by positivity)
      _ ≤ C * 1 := by nlinarith
      _ = C := mul_one C
  have hi3 : IntegrableOn (fun t : ℝ =>
      (g₃ (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ)))
      (Set.Ioc 0 1) volume := by
    have hmul : IntegrableOn (fun t : ℝ =>
        I * (g₃ (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))))
        (Set.Ioc 0 1) volume := hi3_base.const_mul I
    exact IntegrableOn.congr_fun hmul (fun t _ => by ring) measurableSet_Ioc
  have hi3T : IntegrableOn (fun t : ℝ =>
      g₃ (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ)))
      (Set.Ioc 0 T) volume := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc zero_le_one hT.le]
    refine hi3_base.union ?_
    have hcont : ContinuousOn (fun t : ℝ =>
        g₃ (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))) (Set.Icc 1 T) :=
      (hg₃.continuousOn.comp hIt_cont.continuousOn
        (fun t ht => by simpa [upperHalfPlaneSet] using lt_of_lt_of_le zero_lt_one ht.1)).mul
        (Complex.continuous_exp.comp
          ((continuous_const.mul hIt_cont).mul continuous_const)).continuousOn
    exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hT1 := tendsto_intervalIntegral_Ioc_left (by positivity : (0 : ℝ) < π / 2) hi1
  have hT2 := tendsto_intervalIntegral_Ioc_left (by positivity : (0 : ℝ) < π / 2) hi2
  have hT3 := (tendsto_intervalIntegral_Ioc_left zero_lt_one hi3).comp tendsto_sin_nhdsGT
  have hT3T := (tendsto_intervalIntegral_Ioc_left (zero_lt_one.trans hT) hi3T).comp
    tendsto_sin_nhdsGT
  have hbot1_lim : Filter.Tendsto (fun ε : ℝ =>
      cexp (-π * I * (r ^ 2 : ℂ)) *
        (∫ u in (0 : ℝ)..(1 - Real.cos ε),
          g₃ ((u : ℂ) + (Real.sin ε : ℂ) * I) *
            cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (Real.sin ε : ℂ) * I))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_mul_exp_neg_div_nhdsGT hC hc)
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < π / 2)] with ε hε
    have hcos_le1 : Real.cos ε ≤ 1 := Real.cos_le_one ε
    have hcos_nn : 0 ≤ Real.cos ε :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hε.1, Real.pi_pos], hε.2.le⟩
    have hsin_pos : 0 < Real.sin ε :=
      Real.sin_pos_of_pos_of_lt_pi hε.1 (by linarith [Real.pi_pos, hε.2])
    have hnormE : ‖cexp (-π * I * (r ^ 2 : ℂ))‖ = 1 := by
      rw [show -π * I * (r ^ 2 : ℂ) = ((-(π * r ^ 2) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hnormE, one_mul]
    have hbound : ‖∫ u in (0 : ℝ)..(1 - Real.cos ε),
        g₃ ((u : ℂ) + (Real.sin ε : ℂ) * I) *
          cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (Real.sin ε : ℂ) * I))‖ ≤
        (C * Real.exp (-c / ε)) * |(1 - Real.cos ε) - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
      rw [Set.uIoc_of_le (by linarith)] at hu
      have habs : |u| ≤ 1 - Real.cos ε := by
        rw [abs_of_pos hu.1]; exact hu.2
      rw [norm_mul, Complex.norm_exp]
      have hre : (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (Real.sin ε : ℂ) * I)).re =
          -π * r ^ 2 * Real.sin ε := by
        have : π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (Real.sin ε : ℂ) * I) =
            ((π * r ^ 2 : ℝ) : ℂ) * (-(Real.sin ε : ℂ) + (u : ℂ) * I) := by
          push_cast; ring_nf; simp only [Complex.I_sq]; ring
        rw [this, Complex.re_ofReal_mul, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
          Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im]
        ring
      rw [hre]
      have he1 : Real.exp (-π * r ^ 2 * Real.sin ε) ≤ 1 := by
        refine Real.exp_le_one_iff.mpr ?_
        have hnn : 0 ≤ π * r ^ 2 * Real.sin ε := by positivity
        linarith
      calc ‖g₃ ((u : ℂ) + (Real.sin ε : ℂ) * I)‖ * Real.exp (-π * r ^ 2 * Real.sin ε)
          ≤ (C * Real.exp (-c / ε)) * 1 :=
            mul_le_mul (hbot u ε hε.1 hε.2.le habs) he1 (Real.exp_pos _).le (by positivity)
        _ = C * Real.exp (-c / ε) := mul_one _
    have hlen : |(1 - Real.cos ε) - 0| ≤ 1 := by
      rw [sub_zero, abs_of_nonneg (by linarith)]; linarith
    calc _ ≤ (C * Real.exp (-c / ε)) * |(1 - Real.cos ε) - 0| := hbound
      _ ≤ (C * Real.exp (-c / ε)) * 1 := by gcongr
      _ = C * Real.exp (-c / ε) := mul_one _
  have hbot2_lim : Filter.Tendsto (fun ε : ℝ =>
      cexp (π * I * (r ^ 2 : ℂ)) *
        (∫ u in (-(1 - Real.cos ε))..(0 : ℝ),
          g₃ ((u : ℂ) + (Real.sin ε : ℂ) * I) *
            cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (Real.sin ε : ℂ) * I))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_mul_exp_neg_div_nhdsGT hC hc)
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < π / 2)] with ε hε
    have hcos_le1 : Real.cos ε ≤ 1 := Real.cos_le_one ε
    have hcos_nn : 0 ≤ Real.cos ε :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hε.1, Real.pi_pos], hε.2.le⟩
    have hsin_pos : 0 < Real.sin ε :=
      Real.sin_pos_of_pos_of_lt_pi hε.1 (by linarith [Real.pi_pos, hε.2])
    have hnormE : ‖cexp (π * I * (r ^ 2 : ℂ))‖ = 1 := by
      rw [show π * I * (r ^ 2 : ℂ) = ((π * r ^ 2 : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hnormE, one_mul]
    have hbound : ‖∫ u in (-(1 - Real.cos ε))..(0 : ℝ),
        g₃ ((u : ℂ) + (Real.sin ε : ℂ) * I) *
          cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (Real.sin ε : ℂ) * I))‖ ≤
        (C * Real.exp (-c / ε)) * |0 - (-(1 - Real.cos ε))| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
      rw [Set.uIoc_of_le (by linarith)] at hu
      have habs : |u| ≤ 1 - Real.cos ε := by
        rw [abs_of_nonpos hu.2]; linarith [hu.1]
      rw [norm_mul, Complex.norm_exp]
      have hre : (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (Real.sin ε : ℂ) * I)).re =
          -π * r ^ 2 * Real.sin ε := by
        have : π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (Real.sin ε : ℂ) * I) =
            ((π * r ^ 2 : ℝ) : ℂ) * (-(Real.sin ε : ℂ) + (u : ℂ) * I) := by
          push_cast; ring_nf; simp only [Complex.I_sq]; ring
        rw [this, Complex.re_ofReal_mul, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
          Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im]
        ring
      rw [hre]
      have he1 : Real.exp (-π * r ^ 2 * Real.sin ε) ≤ 1 := by
        refine Real.exp_le_one_iff.mpr ?_
        have hnn : 0 ≤ π * r ^ 2 * Real.sin ε := by positivity
        linarith
      calc ‖g₃ ((u : ℂ) + (Real.sin ε : ℂ) * I)‖ * Real.exp (-π * r ^ 2 * Real.sin ε)
          ≤ (C * Real.exp (-c / ε)) * 1 :=
            mul_le_mul (hbot u ε hε.1 hε.2.le habs) he1 (Real.exp_pos _).le (by positivity)
        _ = C * Real.exp (-c / ε) := mul_one _
    have hlen : |0 - (-(1 - Real.cos ε))| ≤ 1 := by
      rw [zero_sub, neg_neg, abs_of_nonneg (by linarith)]; linarith
    calc _ ≤ (C * Real.exp (-c / ε)) * |0 - (-(1 - Real.cos ε))| := hbound
      _ ≤ (C * Real.exp (-c / ε)) * 1 := by gcongr
      _ = C * Real.exp (-c / ε) := mul_one _
  have hLHS_lim := (((hT1.add hT2).sub (hT3.const_mul 2)).add
    (tendsto_const_nhds (x := 2 * ∫ t in (1 : ℝ)..T,
      (g₄ (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ)))))
  have hRHS_lim : Filter.Tendsto (fun ε : ℝ =>
      (-4 * ((Real.sin (π * r ^ 2 / 2) : ℝ) : ℂ) ^ 2 * I) *
        (∫ t in Real.sin ε..T,
          g₃ (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))) +
      (∫ u in (0 : ℝ)..1,
        (g₃ ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (r ^ 2 : ℂ)) -
          g₃ ((u : ℂ) - 1 + (T : ℂ) * I)) *
          cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))) -
      cexp (-π * I * (r ^ 2 : ℂ)) *
        (∫ u in (0 : ℝ)..(1 - Real.cos ε),
          g₃ ((u : ℂ) + (Real.sin ε : ℂ) * I) *
            cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (Real.sin ε : ℂ) * I))) +
      cexp (π * I * (r ^ 2 : ℂ)) *
        (∫ u in (-(1 - Real.cos ε))..(0 : ℝ),
          g₃ ((u : ℂ) + (Real.sin ε : ℂ) * I) *
            cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (Real.sin ε : ℂ) * I))))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((-4 * ((Real.sin (π * r ^ 2 / 2) : ℝ) : ℂ) ^ 2 * I) *
        (∫ t in Set.Ioc (0 : ℝ) T,
          g₃ (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))) +
      (∫ u in (0 : ℝ)..1,
        (g₃ ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (r ^ 2 : ℂ)) -
          g₃ ((u : ℂ) - 1 + (T : ℂ) * I)) *
          cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))) - 0 + 0)) :=
    (((hT3T.const_mul _).add tendsto_const_nhds).sub hbot1_lim).add hbot2_lim
  have hEv : (fun ε : ℝ =>
      (∫ α in ε..(π / 2),
        g₁ (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (r ^ 2 : ℂ))) +
      (∫ α in ε..(π / 2),
        g₂ (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (r ^ 2 : ℂ))) -
      2 * (∫ t in Real.sin ε..(1 : ℝ),
        (g₃ (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))) +
      2 * (∫ t in (1 : ℝ)..T,
        (g₄ (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ)))) =ᶠ[
      nhdsWithin 0 (Set.Ioi 0)]
      (fun ε : ℝ =>
        (-4 * ((Real.sin (π * r ^ 2 / 2) : ℝ) : ℂ) ^ 2 * I) *
          (∫ t in Real.sin ε..T,
            g₃ (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))) +
        (∫ u in (0 : ℝ)..1,
          (g₃ ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (r ^ 2 : ℂ)) -
            g₃ ((u : ℂ) - 1 + (T : ℂ) * I)) *
            cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))) -
        cexp (-π * I * (r ^ 2 : ℂ)) *
          (∫ u in (0 : ℝ)..(1 - Real.cos ε),
            g₃ ((u : ℂ) + (Real.sin ε : ℂ) * I) *
              cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (Real.sin ε : ℂ) * I))) +
        cexp (π * I * (r ^ 2 : ℂ)) *
          (∫ u in (-(1 - Real.cos ε))..(0 : ℝ),
            g₃ ((u : ℂ) + (Real.sin ε : ℂ) * I) *
              cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (Real.sin ε : ℂ) * I)))) := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < π / 2)] with ε hε
    have hf := finite_contour_identity hg₃ hrel hshift1 hshift2 r hε.1 hε.2 hT
    have hE : ∀ z : ℂ, π * I * z * (r ^ 2 : ℂ) = π * I * (r ^ 2 : ℂ) * z := fun z => by ring
    have he1 : (∫ α in ε..(π / 2),
        g₁ (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (r ^ 2 : ℂ))) =
        ∫ α in ε..(π / 2),
          g₁ (gamma1 α) * cexp (π * I * (r ^ 2 : ℂ) * gamma1 α) * gamma1' α :=
      intervalIntegral.integral_congr fun α _ => by rw [hE]; ring
    have he2 : (∫ α in ε..(π / 2),
        g₂ (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (r ^ 2 : ℂ))) =
        ∫ α in ε..(π / 2),
          g₂ (gamma2 α) * cexp (π * I * (r ^ 2 : ℂ) * gamma2 α) * gamma2' α :=
      intervalIntegral.integral_congr fun α _ => by rw [hE]; ring
    have he3 : (∫ t in Real.sin ε..(1 : ℝ),
        (g₃ (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))) =
        ∫ t in Real.sin ε..(1 : ℝ),
          g₃ (I * (t : ℂ)) * cexp (π * I * (r ^ 2 : ℂ) * (I * (t : ℂ))) * I :=
      intervalIntegral.integral_congr fun t _ => by rw [hE]; ring
    have he4 : (∫ t in (1 : ℝ)..T,
        (g₄ (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))) =
        ∫ t in (1 : ℝ)..T,
          g₄ (I * (t : ℂ)) * cexp (π * I * (r ^ 2 : ℂ) * (I * (t : ℂ))) * I :=
      intervalIntegral.integral_congr fun t _ => by rw [hE]; ring
    have he5 : (∫ t in Real.sin ε..T,
        g₃ (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))) =
        ∫ t in Real.sin ε..T,
          g₃ (I * (t : ℂ)) * cexp (π * I * (r ^ 2 : ℂ) * (I * (t : ℂ))) :=
      intervalIntegral.integral_congr fun t _ => by rw [hE]
    rw [he1, he2, he3, he4, he5]
    exact hf
  have huniq := tendsto_nhds_unique hLHS_lim (hRHS_lim.congr' hEv.symm)
  simp only [sub_zero, add_zero] at huniq
  have hmul := congrArg (fun w : ℂ => I * w) huniq
  rw [hmul, mul_add]
  congr 1
  calc I * (-4 * ((Real.sin (π * r ^ 2 / 2) : ℝ) : ℂ) ^ 2 * I *
          ∫ t in Set.Ioc (0 : ℝ) T,
            g₃ (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ)))
      = (-4 * ((Real.sin (π * r ^ 2 / 2) : ℝ) : ℂ) ^ 2 * (I * I)) *
          ∫ t in Set.Ioc (0 : ℝ) T,
            g₃ (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ)) := by ring
    _ = 4 * ((Real.sin (π * r ^ 2 / 2) : ℝ) : ℂ) ^ 2 *
          ∫ t in Set.Ioc (0 : ℝ) T,
            g₃ (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ)) := by
          rw [Complex.I_mul_I]; ring

/-! #### Algebraic relations and bottom-bridge bounds for `a24` and `b24` kernels -/

private lemma aKernel_24_rel (z : ℂ) (hz : z ∈ upperHalfPlaneSet) :
    aKernel1_24 z + aKernel2_24 z - 2 * aKernel3_24 z = 2 * aKernel4_24 z := by
  have hz' : 0 < z.im := hz
  set w : ℍ := ⟨z, hz'⟩
  have h1 : 0 < (-1 / (z + 1)).im := by
    rw [im_neg_inv_eq]
    have him : (z + 1).im = z.im := by simp
    have hnsq : 0 < Complex.normSq (z + 1) := Complex.normSq_pos.mpr fun h0 => by
      have := congrArg Complex.im h0; simp [him] at this; linarith
    rw [him]; exact div_pos hz' hnsq
  have h2 : 0 < (-1 / (z - 1)).im := by
    rw [im_neg_inv_eq]
    have him : (z - 1).im = z.im := by simp
    have hnsq : 0 < Complex.normSq (z - 1) := Complex.normSq_pos.mpr fun h0 => by
      have := congrArg Complex.im h0; simp [him] at this; linarith
    rw [him]; exact div_pos hz' hnsq
  have h3 : 0 < (-1 / z).im := by
    rw [im_neg_inv_eq]
    have hnsq : 0 < Complex.normSq z := Complex.normSq_pos.mpr fun h0 => by
      simp [h0] at hz'
    exact div_pos hz' hnsq
  have hw1 : (⟨-1 / (z + 1), h1⟩ : ℍ) = ModularGroup.S • ((1 : ℝ) +ᵥ w) := by
    apply UpperHalfPlane.ext
    simp only [w, UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_vadd, Complex.ofReal_one]
    rw [neg_div, one_div, ← inv_neg]; congr 1; ring
  have hw2 : (⟨-1 / (z - 1), h2⟩ : ℍ) = ModularGroup.S • ((-1 : ℝ) +ᵥ w) := by
    apply UpperHalfPlane.ext
    simp only [w, UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_vadd, Complex.ofReal_neg,
      Complex.ofReal_one]
    rw [neg_div, one_div, ← inv_neg]; congr 1; ring
  have hw3 : (⟨-1 / z, h3⟩ : ℍ) = ModularGroup.S • w := by
    apply UpperHalfPlane.ext
    simp only [w, UpperHalfPlane.modular_S_smul]
    rw [neg_div, one_div, inv_neg]
  unfold aKernel1_24 aKernel2_24 aKernel3_24 aKernel4_24 phi24C
  rw [ofComplex_eq_mk_of_im_pos h1, ofComplex_eq_mk_of_im_pos h2, ofComplex_eq_mk_of_im_pos h3,
    ofComplex_eq_mk_of_im_pos hz', hw1, hw2, hw3]
  have hsd := phi24_S_second_diff w
  change ((w : ℂ) + 1) ^ 10 * phi24 (ModularGroup.S • ((1 : ℝ) +ᵥ w)) +
      ((w : ℂ) - 1) ^ 10 * phi24 (ModularGroup.S • ((-1 : ℝ) +ᵥ w)) -
      2 * ((w : ℂ) ^ 10 * phi24 (ModularGroup.S • w)) = 2 * phi24 w
  linear_combination hsd

private lemma aKernel_24_shift1 (z : ℂ) (_ : z ∈ upperHalfPlaneSet) :
    aKernel1_24 (z - 1) = aKernel3_24 z := by
  simp [aKernel1_24, aKernel3_24]

private lemma aKernel_24_shift2 (z : ℂ) (_ : z ∈ upperHalfPlaneSet) :
    aKernel2_24 (z + 1) = aKernel3_24 z := by
  simp [aKernel2_24, aKernel3_24]

private lemma psiKernel_24_rel (z : ℂ) (hz : z ∈ upperHalfPlaneSet) :
    psiTC24 z + psiTC24 z - 2 * psiSC24 z = 2 * psiIC24 z := by
  unfold psiTC24 psiSC24 psiIC24
  rw [ofComplex_eq_mk_of_im_pos hz]
  linear_combination 2 * psiT24_sub_psiS24 ⟨z, hz⟩

private lemma psiKernel_24_shift1 (z : ℂ) (hz : z ∈ upperHalfPlaneSet) :
    psiTC24 (z - 1) = psiSC24 z := by
  have hz' : 0 < (z - 1).im := by simpa [upperHalfPlaneSet] using hz
  have heq : (⟨z - 1, hz'⟩ : ℍ) = (-1 : ℝ) +ᵥ (⟨z, hz⟩ : ℍ) := by
    apply UpperHalfPlane.ext
    simp [UpperHalfPlane.coe_vadd]; ring
  unfold psiTC24 psiSC24
  rw [ofComplex_eq_mk_of_im_pos hz', ofComplex_eq_mk_of_im_pos hz, heq, psiT24_vadd_neg_one]

private lemma psiKernel_24_shift2 (z : ℂ) (hz : z ∈ upperHalfPlaneSet) :
    psiTC24 (z + 1) = psiSC24 z := by
  have hz' : 0 < (z + 1).im := by simpa [upperHalfPlaneSet] using hz
  have heq : (⟨z + 1, hz'⟩ : ℍ) = (1 : ℝ) +ᵥ (⟨z, hz⟩ : ℍ) := by
    apply UpperHalfPlane.ext
    simp [UpperHalfPlane.coe_vadd, add_comm]
  unfold psiTC24 psiSC24
  rw [ofComplex_eq_mk_of_im_pos hz', ofComplex_eq_mk_of_im_pos hz, heq, psiT24_vadd_one]

private lemma norm_aKernel3_24_bot_le {C : ℝ}
    (hphi24 : ∀ z : ℍ, 1 / 2 ≤ z.im → ‖phi24 z‖ ≤ C * Real.exp (-2 * π * z.im))
    {u ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ π / 2) (hu : |u| ≤ 1 - Real.cos ε) :
    ‖aKernel3_24 ((u : ℂ) + (Real.sin ε : ℂ) * I)‖ ≤ 1024 * C * Real.exp (-π / ε) := by
  set z : ℂ := (u : ℂ) + (Real.sin ε : ℂ) * I
  have him := im_neg_inv_of_abs_le hε0 hε hu
  have hpos : 0 < (-1 / z).im := by linarith
  set w : ℍ := ⟨-1 / z, hpos⟩
  have hcos_nn : 0 ≤ Real.cos ε := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hε⟩
  have hcos_le1 : Real.cos ε ≤ 1 := Real.cos_le_one ε
  have hsin_le1 : Real.sin ε ≤ 1 := Real.sin_le_one ε
  have hsin_nn : 0 ≤ Real.sin ε :=
    (Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith [Real.pi_pos])).le
  have hz_le : ‖z‖ ≤ 2 := by
    have htri := norm_add_le (u : ℂ) ((Real.sin ε : ℂ) * I)
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hsin_nn, Complex.norm_I, mul_one] at htri
    linarith
  have hphi : ‖phi24C (-1 / z)‖ ≤ C * Real.exp (-π / ε) := by
    rw [phi24C, ofComplex_eq_mk_of_im_pos hpos]
    refine (hphi24 w him.1).trans ?_
    have hC0 : 0 ≤ C := by
      have h0 := hphi24 (imPt 1 zero_lt_one) (by simp [imPt]; norm_num)
      have hp := Real.exp_pos (-2 * π * (imPt 1 zero_lt_one).im)
      nlinarith [norm_nonneg (phi24 (imPt 1 zero_lt_one))]
    gcongr
    rw [neg_div]
    have hpi := Real.pi_pos
    have hm : 2 * π * (1 / (2 * ε)) ≤ 2 * π * w.im := by gcongr; exact him.2
    have heq : 2 * π * (1 / (2 * ε)) = π / ε := by field_simp
    linarith
  unfold aKernel3_24
  rw [norm_mul, norm_pow]
  calc ‖z‖ ^ 10 * ‖phi24C (-1 / z)‖ ≤ 2 ^ 10 * (C * Real.exp (-π / ε)) := by gcongr
    _ = 1024 * C * Real.exp (-π / ε) := by ring

private lemma norm_psiSC24_bot_le {C : ℝ}
    (hpsiI : ∀ z : ℍ, 1 / 2 ≤ z.im → ‖psiI24 z‖ ≤ C * Real.exp (-π * z.im))
    {u ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ π / 2) (hu : |u| ≤ 1 - Real.cos ε) :
    ‖psiSC24 ((u : ℂ) + (Real.sin ε : ℂ) * I)‖ ≤ 1024 * C * Real.exp (-(π / 2) / ε) := by
  set z : ℂ := (u : ℂ) + (Real.sin ε : ℂ) * I
  have hsin_pos : 0 < Real.sin ε :=
    Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith [Real.pi_pos])
  have hzim : z.im = Real.sin ε := by
    simp only [z, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re]
    ring
  have hz_pos : 0 < z.im := by rw [hzim]; exact hsin_pos
  set zh : ℍ := ⟨z, hz_pos⟩
  have him := im_neg_inv_of_abs_le hε0 hε hu
  have hSw_coe : ((ModularGroup.S • zh : ℍ) : ℂ) = -1 / z := by
    simp only [zh, UpperHalfPlane.modular_S_smul]; rw [inv_neg, ← one_div, ← neg_div]
  have hSw_im : (ModularGroup.S • zh).im = (-1 / z).im := congrArg Complex.im hSw_coe
  have hcos_nn : 0 ≤ Real.cos ε := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hε⟩
  have hcos_le1 : Real.cos ε ≤ 1 := Real.cos_le_one ε
  have hsin_le1 : Real.sin ε ≤ 1 := Real.sin_le_one ε
  have hz_le : ‖z‖ ≤ 2 := by
    have htri := norm_add_le (u : ℂ) ((Real.sin ε : ℂ) * I)
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hsin_pos.le, Complex.norm_I, mul_one] at htri
    linarith
  have hpsi : ‖psiI24 (ModularGroup.S • zh)‖ ≤ C * Real.exp (-(π / 2) / ε) := by
    refine (hpsiI (ModularGroup.S • zh) (by rw [hSw_im]; exact him.1)).trans ?_
    have hC0 : 0 ≤ C := by
      have h0 := hpsiI (imPt 1 zero_lt_one) (by simp [imPt]; norm_num)
      have hp := Real.exp_pos (-π * (imPt 1 zero_lt_one).im)
      nlinarith [norm_nonneg (psiI24 (imPt 1 zero_lt_one))]
    gcongr
    rw [hSw_im, show -(π / 2) / ε = -(π * (1 / (2 * ε))) by ring]
    have hm : π * (1 / (2 * ε)) ≤ π * (-1 / z).im := by
      have := Real.pi_pos; gcongr; exact him.2
    linarith
  have heq : psiS24 zh = -(z ^ 10 * psiI24 (ModularGroup.S • zh)) := by
    have h := z_pow_ten_mul_psiI24_S_smul zh
    change z ^ 10 * psiI24 (ModularGroup.S • zh) = -psiS24 zh at h
    linear_combination h
  unfold psiSC24
  rw [ofComplex_eq_mk_of_im_pos hz_pos]
  change ‖psiS24 zh‖ ≤ _
  rw [heq, norm_neg, norm_mul, norm_pow]
  calc ‖z‖ ^ 10 * ‖psiI24 (ModularGroup.S • zh)‖
      ≤ 2 ^ 10 * (C * Real.exp (-(π / 2) / ε)) := by gcongr
    _ = 1024 * C * Real.exp (-(π / 2) / ε) := by ring

private lemma a24_contour_at_T (r : ℝ) {T : ℝ} (hT : 1 < T) :
    I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
            aKernel1_24 (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (r ^ 2 : ℂ))) +
         (∫ α in Set.Ioc (0 : ℝ) (π / 2),
            aKernel2_24 (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (r ^ 2 : ℂ))) -
         2 * (∫ t in Set.Ioc (0 : ℝ) 1,
            (aKernel3_24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))) +
         2 * (∫ t in (1 : ℝ)..T,
            (aKernel4_24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ)))) =
    4 * ((Real.sin (π * r ^ 2 / 2) : ℝ) : ℂ) ^ 2 *
      (∫ t in Set.Ioc (0 : ℝ) T,
        aKernel3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))) +
    I * (∫ u in (0 : ℝ)..1,
      (aKernel3_24 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (r ^ 2 : ℂ)) -
        aKernel3_24 ((u : ℂ) - 1 + (T : ℂ) * I)) *
        cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))) := by
  obtain ⟨C, hC, hphi24⟩ := exists_bound_phi24_of_half_le
  refine contour_sum_at_T aKernel3_24_diff aKernel1_24_diff.continuousOn
    aKernel2_24_diff.continuousOn aKernel_24_rel aKernel_24_shift1 aKernel_24_shift2
    (C := 1024 * C) (c := π) (by positivity) Real.pi_pos
    ?_ ?_ ?_ (fun u ε hε0 hε hu => norm_aKernel3_24_bot_le hphi24 hε0 hε hu) r hT
  · intro α hα
    have him := im_neg_inv_gamma1_add_one hα.1 hα.2
    have hpos : 0 < (-1 / (gamma1 α + 1)).im := by linarith
    set w : ℍ := ⟨-1 / (gamma1 α + 1), hpos⟩
    have hphi : ‖phi24C (-1 / (gamma1 α + 1))‖ ≤ C * Real.exp (-π / α) := by
      rw [phi24C, ofComplex_eq_mk_of_im_pos hpos]
      refine (hphi24 w him.1).trans ?_
      gcongr; rw [neg_div]
      have hm : 2 * π * (1 / (2 * α)) ≤ 2 * π * w.im := by
        have := Real.pi_pos; gcongr; exact him.2
      have heq : 2 * π * (1 / (2 * α)) = π / α := by field_simp
      linarith
    have hn : ‖gamma1 α + 1‖ ≤ 2 := by
      have := norm_add_le (gamma1 α) 1; rw [norm_gamma1, norm_one] at this; linarith
    unfold aKernel1_24; rw [norm_mul, norm_pow]
    calc ‖gamma1 α + 1‖ ^ 10 * ‖phi24C (-1 / (gamma1 α + 1))‖
        ≤ 2 ^ 10 * (C * Real.exp (-π / α)) := by gcongr
      _ = 1024 * C * Real.exp (-π / α) := by ring
  · intro α hα
    have him := im_neg_inv_gamma2_sub_one hα.1 hα.2
    have hpos : 0 < (-1 / (gamma2 α - 1)).im := by linarith
    set w : ℍ := ⟨-1 / (gamma2 α - 1), hpos⟩
    have hphi : ‖phi24C (-1 / (gamma2 α - 1))‖ ≤ C * Real.exp (-π / α) := by
      rw [phi24C, ofComplex_eq_mk_of_im_pos hpos]
      refine (hphi24 w him.1).trans ?_
      gcongr; rw [neg_div]
      have hm : 2 * π * (1 / (2 * α)) ≤ 2 * π * w.im := by
        have := Real.pi_pos; gcongr; exact him.2
      have heq : 2 * π * (1 / (2 * α)) = π / α := by field_simp
      linarith
    have hn : ‖gamma2 α - 1‖ ≤ 2 := by
      have := norm_sub_le (gamma2 α) 1; rw [norm_gamma2, norm_one] at this; linarith
    unfold aKernel2_24; rw [norm_mul, norm_pow]
    calc ‖gamma2 α - 1‖ ^ 10 * ‖phi24C (-1 / (gamma2 α - 1))‖
        ≤ 2 ^ 10 * (C * Real.exp (-π / α)) := by gcongr
      _ = 1024 * C * Real.exp (-π / α) := by ring
  · intro t ht
    have hinv : -1 / (I * (t : ℂ)) = I * ((t⁻¹ : ℝ) : ℂ) := by
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
      push_cast; field_simp; simp [Complex.I_sq]
    have hpos : 0 < (I * ((t⁻¹ : ℝ) : ℂ)).im := by simpa using inv_pos.mpr ht.1
    set w : ℍ := ⟨I * ((t⁻¹ : ℝ) : ℂ), hpos⟩
    have hw_im : w.im = t⁻¹ := by simp [w]
    have hw_half : 1 / 2 ≤ w.im := by
      rw [hw_im]; have : 1 ≤ t⁻¹ := (one_le_inv₀ ht.1).mpr ht.2; linarith
    have hphi : ‖phi24C (-1 / (I * (t : ℂ)))‖ ≤ C * Real.exp (-π / t) := by
      rw [hinv, phi24C, ofComplex_eq_mk_of_im_pos hpos]
      refine (hphi24 w hw_half).trans ?_
      gcongr; rw [hw_im, div_eq_mul_inv]
      have := mul_pos Real.pi_pos (inv_pos.mpr ht.1); linarith
    have hnt : ‖I * (t : ℂ)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg ht.1.le]; exact ht.2
    unfold aKernel3_24; rw [norm_mul, norm_pow]
    calc ‖I * (t : ℂ)‖ ^ 10 * ‖phi24C (-1 / (I * (t : ℂ)))‖
        ≤ 1 ^ 10 * (C * Real.exp (-π / t)) := by gcongr
      _ ≤ 1024 * C * Real.exp (-π / t) := by nlinarith [Real.exp_pos (-π / t)]

private lemma b24_contour_at_T (r : ℝ) {T : ℝ} (hT : 1 < T) :
    I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
            psiTC24 (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (r ^ 2 : ℂ))) +
         (∫ α in Set.Ioc (0 : ℝ) (π / 2),
            psiTC24 (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (r ^ 2 : ℂ))) -
         2 * (∫ t in Set.Ioc (0 : ℝ) 1,
            (psiSC24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))) +
         2 * (∫ t in (1 : ℝ)..T,
            (psiIC24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ)))) =
    4 * ((Real.sin (π * r ^ 2 / 2) : ℝ) : ℂ) ^ 2 *
      (∫ t in Set.Ioc (0 : ℝ) T,
        psiSC24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))) +
    I * (∫ u in (0 : ℝ)..1,
      (psiSC24 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (r ^ 2 : ℂ)) -
        psiSC24 ((u : ℂ) - 1 + (T : ℂ) * I)) *
        cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))) := by
  obtain ⟨C, hC, hpsiI⟩ := exists_bound_psiI24_of_half_le
  refine contour_sum_at_T psiSC24_diff psiTC24_diff.continuousOn psiTC24_diff.continuousOn
    psiKernel_24_rel psiKernel_24_shift1 psiKernel_24_shift2 (C := 1024 * C) (c := π / 2)
    (by positivity) (by positivity)
    ?_ ?_ ?_ (fun u ε hε0 hε hu => norm_psiSC24_bot_le hpsiI hε0 hε hu) r hT
  · intro α hα
    have hg1_pos := gamma1_im_pos hα.1 hα.2
    set z : ℍ := ⟨gamma1 α, hg1_pos⟩
    have him := im_neg_inv_gamma1_add_one hα.1 hα.2
    set w : ℍ := ModularGroup.S • ((1 : ℝ) +ᵥ z)
    have hw_coe : (w : ℂ) = -1 / (gamma1 α + 1) := by
      simp only [w, z, UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_vadd,
        Complex.ofReal_one, neg_div, one_div]
      rw [← inv_neg]; congr 1; ring
    have hw_im : w.im = (-1 / (gamma1 α + 1)).im := congrArg Complex.im hw_coe
    have hpsi : ‖psiI24 w‖ ≤ C * Real.exp (-(π / 2) / α) := by
      refine (hpsiI w (by rw [hw_im]; exact him.1)).trans ?_
      gcongr; rw [hw_im, show -(π / 2) / α = -(π * (1 / (2 * α))) by ring]
      have hm : π * (1 / (2 * α)) ≤ π * (-1 / (gamma1 α + 1)).im := by
        have := Real.pi_pos; gcongr; exact him.2
      linarith
    have hn : ‖gamma1 α + 1‖ ≤ 2 := by
      have := norm_add_le (gamma1 α) 1; rw [norm_gamma1, norm_one] at this; linarith
    unfold psiTC24
    rw [ofComplex_eq_mk_of_im_pos hg1_pos, psiT24_eq_neg_pow_ten_mul_psiI24_add_one z]
    change ‖-((gamma1 α + 1) ^ 10) * psiI24 w‖ ≤ _
    rw [norm_mul, norm_neg, norm_pow]
    calc ‖gamma1 α + 1‖ ^ 10 * ‖psiI24 w‖ ≤ 2 ^ 10 * (C * Real.exp (-(π / 2) / α)) := by gcongr
      _ = 1024 * C * Real.exp (-(π / 2) / α) := by ring
  · intro α hα
    have hg2_pos := gamma2_im_pos hα.1 hα.2
    set z : ℍ := ⟨gamma2 α, hg2_pos⟩
    have him := im_neg_inv_gamma2_sub_one hα.1 hα.2
    set w : ℍ := ModularGroup.S • ((-1 : ℝ) +ᵥ z)
    have hw_coe : (w : ℂ) = -1 / (gamma2 α - 1) := by
      simp only [w, z, UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_vadd,
        Complex.ofReal_neg, Complex.ofReal_one, neg_div, one_div]
      rw [← inv_neg]; congr 1; ring
    have hw_im : w.im = (-1 / (gamma2 α - 1)).im := congrArg Complex.im hw_coe
    have hpsi : ‖psiI24 w‖ ≤ C * Real.exp (-(π / 2) / α) := by
      refine (hpsiI w (by rw [hw_im]; exact him.1)).trans ?_
      gcongr; rw [hw_im, show -(π / 2) / α = -(π * (1 / (2 * α))) by ring]
      have hm : π * (1 / (2 * α)) ≤ π * (-1 / (gamma2 α - 1)).im := by
        have := Real.pi_pos; gcongr; exact him.2
      linarith
    have hn : ‖gamma2 α - 1‖ ≤ 2 := by
      have := norm_sub_le (gamma2 α) 1; rw [norm_gamma2, norm_one] at this; linarith
    unfold psiTC24
    rw [ofComplex_eq_mk_of_im_pos hg2_pos, psiT24_eq_neg_pow_ten_mul_psiI24_sub_one z]
    change ‖-((gamma2 α - 1) ^ 10) * psiI24 w‖ ≤ _
    rw [norm_mul, norm_neg, norm_pow]
    calc ‖gamma2 α - 1‖ ^ 10 * ‖psiI24 w‖ ≤ 2 ^ 10 * (C * Real.exp (-(π / 2) / α)) := by gcongr
      _ = 1024 * C * Real.exp (-(π / 2) / α) := by ring
  · intro t ht
    have hpos : 0 < t := ht.1
    set z : ℍ := imPt t hpos
    have hEq := psiS24_imPt_eq_pow_ten_mul_psiI24 t hpos
    have hw_half : 1 / 2 ≤ (imPt t⁻¹ (inv_pos.mpr hpos)).im := by
      have : 1 ≤ t⁻¹ := (one_le_inv₀ hpos).mpr ht.2
      simp [imPt]; linarith
    unfold psiSC24
    rw [ofComplex_eq_mk_of_im_pos (by simpa using hpos)]
    change ‖psiS24 z‖ ≤ _
    rw [hEq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hpos.le 10)]
    have hpsi := hpsiI (imPt t⁻¹ (inv_pos.mpr hpos)) hw_half
    have him : (imPt t⁻¹ (inv_pos.mpr hpos)).im = t⁻¹ := by simp [imPt]
    rw [him] at hpsi
    have hexp : Real.exp (-π * t⁻¹) ≤ Real.exp (-(π / 2) / t) := by
      apply Real.exp_le_exp.mpr; rw [div_eq_mul_inv]
      have := mul_pos Real.pi_pos (inv_pos.mpr hpos); linarith
    have ht10 : t ^ 10 ≤ 1 := pow_le_one₀ hpos.le ht.2
    calc t ^ 10 * ‖psiI24 (imPt t⁻¹ (inv_pos.mpr hpos))‖
        ≤ 1 * (C * Real.exp (-π * t⁻¹)) := by gcongr
      _ ≤ 1024 * C * Real.exp (-(π / 2) / t) := by
          have := Real.exp_pos (-(π / 2) / t); nlinarith

private lemma aKernel3_24_eq_expand {z : ℂ} (hz : 0 < z.im) :
    aKernel3_24 z =
      z ^ 2 * phi24 ⟨z, hz⟩ - (12 * I / π) * z * phiM10 ⟨z, hz⟩ -
        (36 / (π : ℂ) ^ 2) * phiM12 ⟨z, hz⟩ := by
  have hinv : 0 < (-1 / z).im := by
    rw [im_neg_inv_eq]
    exact div_pos hz (Complex.normSq_pos.mpr fun h0 => by simp [h0] at hz)
  have hS : (⟨-1 / z, hinv⟩ : ℍ) = ModularGroup.S • (⟨z, hz⟩ : ℍ) := by
    apply UpperHalfPlane.ext
    simp only [UpperHalfPlane.modular_S_smul]; rw [inv_neg, ← one_div, ← neg_div]
  unfold aKernel3_24 phi24C
  rw [ofComplex_eq_mk_of_im_pos hinv, hS]
  exact z_pow_ten_mul_phi24_S_smul ⟨z, hz⟩

private lemma integrableOn_aKernel4_24_Ioi (r : ℝ) :
    IntegrableOn (fun t : ℝ =>
      (aKernel4_24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ)))
      (Set.Ioi 1) volume := by
  obtain ⟨C, hC, hphi24⟩ := exists_bound_phi24_of_half_le
  have hIt : Continuous (fun t : ℝ => I * (t : ℂ)) := continuous_const.mul Complex.continuous_ofReal
  have hcont : ContinuousOn (fun t : ℝ =>
      (aKernel4_24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))) (Set.Ioi 1) :=
    ((phi24C_diff.continuousOn.comp hIt.continuousOn
      (fun t ht => by simpa [upperHalfPlaneSet] using zero_lt_one.trans ht)).mul
      continuousOn_const).mul (Complex.continuous_exp.comp
        ((continuous_const.mul hIt).mul continuous_const)).continuousOn
  refine ((integrableOn_exp_mul_Ioi (a := -(2 * π))
      (by linarith [Real.pi_pos]) 1).const_mul C).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hpos : 0 < t := zero_lt_one.trans ht
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_exp]
  have hre : (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ)).re = -π * t * r ^ 2 := by
    have : π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ) = ((-π * t * r ^ 2 : ℝ) : ℂ) := by
      push_cast; ring_nf; simp only [Complex.I_sq]; ring
    rw [this, Complex.ofReal_re]
  rw [hre]
  have he1 : Real.exp (-π * t * r ^ 2) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    have hnn : 0 ≤ π * t * r ^ 2 := by positivity
    linarith
  unfold aKernel4_24 phi24C
  rw [ofComplex_eq_mk_of_im_pos (by simpa using hpos)]
  have hb := hphi24 (imPt t hpos) (by simp [imPt]; linarith [ht.out])
  simp only [imPt] at hb
  calc ‖phi24 ⟨I * (t : ℂ), _⟩‖ * Real.exp (-π * t * r ^ 2)
      ≤ (C * Real.exp (-2 * π * t)) * 1 :=
        mul_le_mul (by simpa using hb) he1 (Real.exp_pos _).le (by positivity)
    _ = C * Real.exp (-(2 * π) * t) := by rw [mul_one]; congr 2; ring

private lemma integrableOn_psiIC24_Ioi (r : ℝ) :
    IntegrableOn (fun t : ℝ =>
      (psiIC24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ)))
      (Set.Ioi 1) volume := by
  obtain ⟨C, hC, hpsiI⟩ := exists_bound_psiI24_of_half_le
  have hIt : Continuous (fun t : ℝ => I * (t : ℂ)) := continuous_const.mul Complex.continuous_ofReal
  have hcont : ContinuousOn (fun t : ℝ =>
      (psiIC24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))) (Set.Ioi 1) :=
    ((psiIC24_diff.continuousOn.comp hIt.continuousOn
      (fun t ht => by simpa [upperHalfPlaneSet] using zero_lt_one.trans ht)).mul
      continuousOn_const).mul (Complex.continuous_exp.comp
        ((continuous_const.mul hIt).mul continuous_const)).continuousOn
  refine ((integrableOn_exp_mul_Ioi (a := -π) (by linarith [Real.pi_pos]) 1).const_mul C).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hpos : 0 < t := zero_lt_one.trans ht
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_exp]
  have hre : (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ)).re = -π * t * r ^ 2 := by
    have : π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ) = ((-π * t * r ^ 2 : ℝ) : ℂ) := by
      push_cast; ring_nf; simp only [Complex.I_sq]; ring
    rw [this, Complex.ofReal_re]
  rw [hre]
  have he1 : Real.exp (-π * t * r ^ 2) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    have hnn : 0 ≤ π * t * r ^ 2 := by positivity
    linarith
  unfold psiIC24
  rw [ofComplex_eq_mk_of_im_pos (by simpa using hpos)]
  have hb := hpsiI (imPt t hpos) (by simp [imPt]; linarith [ht.out])
  simp only [imPt] at hb
  calc ‖psiI24 ⟨I * (t : ℂ), _⟩‖ * Real.exp (-π * t * r ^ 2)
      ≤ (C * Real.exp (-π * t)) * 1 :=
        mul_le_mul (by simpa using hb) he1 (Real.exp_pos _).le (by positivity)
    _ = C * Real.exp (-π * t) := mul_one _

private lemma tendsto_const_mul_exp_neg_atTop {C c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun T : ℝ => C * Real.exp (-c * T)) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun T : ℝ => -c * T) Filter.atTop Filter.atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id
  simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C

/-! #### Exact values at the origin: `a24(0) = 113218560 / π` and `b24(0) = 0` -/

private lemma integral_cexp_neg_two_pi_I_zero_one (T : ℝ) :
    ∫ u in (0 : ℝ)..1, cexp (-2 * π * I * ((u : ℂ) + (T : ℂ) * I)) = 0 := by
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let F : ℝ → ℂ := fun u =>
    (-(2 * (π : ℂ) * I))⁻¹ * cexp (-2 * π * I * ((u : ℂ) + (T : ℂ) * I))
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (cexp (-2 * π * I * ((u : ℂ) + (T : ℂ) * I))) u := by
    intro u _
    have hlin : HasDerivAt (fun x : ℝ => -2 * (π : ℂ) * I * ((x : ℂ) + (T : ℂ) * I))
        (-2 * (π : ℂ) * I) u := by
      have h1 := ((Complex.ofRealCLM.hasDerivAt (x := u)).add_const ((T : ℂ) * I)).const_mul
        (-2 * (π : ℂ) * I)
      simpa using h1
    have hmul := hlin.cexp.const_mul (-(2 * (π : ℂ) * I))⁻¹
    convert hmul using 1
    have hne : -(2 * (π : ℂ) * I) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero)
    field_simp
  have hcont : Continuous (fun u : ℝ => cexp (-2 * π * I * ((u : ℂ) + (T : ℂ) * I))) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  simp only [F, Complex.ofReal_one, Complex.ofReal_zero, zero_add]
  have hexp : cexp (-2 * π * I * (1 + (T : ℂ) * I)) = cexp (-2 * π * I * ((T : ℂ) * I)) := by
    have hsplit : -2 * (π : ℂ) * I * (1 + (T : ℂ) * I) =
        -(2 * (π : ℂ) * I) + (-2 * (π : ℂ) * I * ((T : ℂ) * I)) := by ring
    rw [hsplit, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, one_mul]
  rw [hexp, sub_self]

/-- Exact value at the origin: `a24(0) = 113218560 / π`. -/
theorem a24_zero : a24 0 = 113218560 / π := by
  apply Complex.ofReal_injective
  have hLHS : Filter.Tendsto (fun T : ℝ =>
      I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
              aKernel1_24 (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (0 ^ 2 : ℂ))) +
           (∫ α in Set.Ioc (0 : ℝ) (π / 2),
              aKernel2_24 (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (0 ^ 2 : ℂ))) -
           2 * (∫ t in Set.Ioc (0 : ℝ) 1,
              (aKernel3_24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (0 ^ 2 : ℂ))) +
           2 * (∫ t in (1 : ℝ)..T,
              (aKernel4_24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (0 ^ 2 : ℂ)))))
      Filter.atTop (nhds (a24 0 : ℂ)) := by
    have h4 := tendsto_intervalIntegral_Ioi_right (1 : ℝ) (integrableOn_aKernel4_24_Ioi 0)
    have hc0 : Filter.Tendsto (fun _ : ℝ =>
        (∫ α in Set.Ioc (0 : ℝ) (π / 2),
          aKernel1_24 (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (0 ^ 2 : ℂ))) +
        (∫ α in Set.Ioc (0 : ℝ) (π / 2),
          aKernel2_24 (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (0 ^ 2 : ℂ))) -
        2 * (∫ t in Set.Ioc (0 : ℝ) 1,
          (aKernel3_24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (0 ^ 2 : ℂ))))
        Filter.atTop (nhds _) := tendsto_const_nhds
    have hlim := (hc0.add (h4.const_mul 2)).const_mul I
    convert hlim using 1
    rw [a24_apply 0]; simp
  obtain ⟨C0, hC0, hphi24⟩ := exists_bound_phi24_of_half_le
  obtain ⟨C10, hC10, hphiM10⟩ := exists_bound_phiM10_sub_of_half_le
  have hRHS : Filter.Tendsto (fun T : ℝ =>
      I * (∫ u in (0 : ℝ)..1,
        (aKernel3_24 ((u : ℂ) + (T : ℂ) * I) - aKernel3_24 ((u : ℂ) - 1 + (T : ℂ) * I))))
      Filter.atTop (nhds ((113218560 / π : ℝ) : ℂ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let M : ℝ := 5 * C0 * π⁻¹ + (12 / π) * C10
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_const_mul_exp_neg_atTop (C := M) Real.pi_pos)
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with T hT
    have hT0 : 0 < T := zero_lt_one.trans hT
    have hconst : ((113218560 / π : ℝ) : ℂ) =
        I * (∫ u in (0 : ℝ)..1, (-(12 * I / (π : ℂ)) *
          (60480 * cexp (-2 * π * I * ((u : ℂ) + (T : ℂ) * I)) + 9434880))) := by
      have hi_exp : IntervalIntegrable
          (fun u : ℝ => (60480 : ℂ) * cexp (-2 * π * I * ((u : ℂ) + (T : ℂ) * I)))
          volume 0 1 := by
        exact (Continuous.intervalIntegrable (by fun_prop) 0 1)
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add hi_exp intervalIntegrable_const,
        intervalIntegral.integral_const_mul, integral_cexp_neg_two_pi_I_zero_one T,
        mul_zero, zero_add, intervalIntegral.integral_const, sub_zero, Complex.real_smul,
        Complex.ofReal_one, one_mul]
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp; ring_nf; simp only [Complex.I_sq]; ring
    rw [hconst, ← mul_sub, norm_mul, Complex.norm_I, one_mul]
    have hint_diff : IntervalIntegrable (fun u : ℝ =>
        aKernel3_24 ((u : ℂ) + (T : ℂ) * I) - aKernel3_24 ((u : ℂ) - 1 + (T : ℂ) * I))
        volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      exact (aKernel3_24_diff.continuousOn.comp
        (Complex.continuous_ofReal.add continuous_const).continuousOn
        (fun u _ => by simpa [upperHalfPlaneSet] using hT0)).sub
        (aKernel3_24_diff.continuousOn.comp
          ((Complex.continuous_ofReal.sub continuous_const).add continuous_const).continuousOn
          (fun u _ => by simpa [upperHalfPlaneSet] using hT0))
    have hint_sub : IntervalIntegrable (fun u : ℝ => -(12 * I / (π : ℂ)) *
        (60480 * cexp (-2 * π * I * ((u : ℂ) + (T : ℂ) * I)) + 9434880)) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    rw [← intervalIntegral.integral_sub hint_diff hint_sub]
    have hbound : ‖∫ u in (0 : ℝ)..1,
        ((aKernel3_24 ((u : ℂ) + (T : ℂ) * I) - aKernel3_24 ((u : ℂ) - 1 + (T : ℂ) * I)) -
          (-(12 * I / (π : ℂ)) *
            (60480 * cexp (-2 * π * I * ((u : ℂ) + (T : ℂ) * I)) + 9434880)))‖ ≤
        (M * Real.exp (-π * T)) * |(1 : ℝ) - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hz1 : 0 < ((u : ℂ) + (T : ℂ) * I).im := by simpa using hT0
      have hz2 : 0 < ((u : ℂ) - 1 + (T : ℂ) * I).im := by simpa using hT0
      set w1 : ℍ := ⟨(u : ℂ) + (T : ℂ) * I, hz1⟩
      set w2 : ℍ := ⟨(u : ℂ) - 1 + (T : ℂ) * I, hz2⟩
      have hw_eq : w2 = (-1 : ℝ) +ᵥ w1 := by
        apply UpperHalfPlane.ext
        simp [w1, w2, UpperHalfPlane.coe_vadd]; ring
      rw [aKernel3_24_eq_expand hz1, aKernel3_24_eq_expand hz2]
      change ‖(((w1 : ℂ) ^ 2 * phi24 w1 - (12 * I / π) * (w1 : ℂ) * phiM10 w1 -
            (36 / (π : ℂ) ^ 2) * phiM12 w1) -
          ((w2 : ℂ) ^ 2 * phi24 w2 - (12 * I / π) * (w2 : ℂ) * phiM10 w2 -
            (36 / (π : ℂ) ^ 2) * phiM12 w2)) -
          (-(12 * I / π) * (60480 * cexp (-2 * π * I * (w1 : ℂ)) + 9434880))‖ ≤ _
      rw [hw_eq, phi24_vadd_neg_one, phiM10_vadd_neg_one, phiM12_vadd_neg_one]
      have hw2_coe : (((-1 : ℝ) +ᵥ w1 : ℍ) : ℂ) = (w1 : ℂ) - 1 := by
        simp [UpperHalfPlane.coe_vadd]; ring
      rw [hw2_coe]
      have halg : (((w1 : ℂ) ^ 2 * phi24 w1 - (12 * I / π) * (w1 : ℂ) * phiM10 w1 -
            (36 / (π : ℂ) ^ 2) * phiM12 w1) -
          (((w1 : ℂ) - 1) ^ 2 * phi24 w1 - (12 * I / π) * ((w1 : ℂ) - 1) * phiM10 w1 -
            (36 / (π : ℂ) ^ 2) * phiM12 w1)) -
          (-(12 * I / π) * (60480 * cexp (-2 * π * I * (w1 : ℂ)) + 9434880)) =
          (2 * (w1 : ℂ) - 1) * phi24 w1 -
            (12 * I / π) * (phiM10 w1 - 60480 * cexp (-2 * π * I * (w1 : ℂ)) - 9434880) := by
        ring
      rw [halg]
      have hw1_im : w1.im = T := by simp [w1]
      have hw1_half : 1 / 2 ≤ w1.im := by rw [hw1_im]; linarith
      have hb0 := hphi24 w1 hw1_half
      have hb10 := hphiM10 w1 hw1_half
      rw [hw1_im] at hb0 hb10
      have hlin : ‖2 * (w1 : ℂ) - 1‖ ≤ 5 * T := by
        have heq : 2 * (w1 : ℂ) - 1 = (((2 * u - 1 : ℝ) : ℂ)) + ((2 * T : ℝ) : ℂ) * I := by
          simp only [w1]; push_cast; ring
        rw [heq]
        have htri := norm_add_le (((2 * u - 1 : ℝ) : ℂ)) (((2 * T : ℝ) : ℂ) * I)
        rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by linarith), Complex.norm_I, mul_one] at htri
        have habs : |2 * u - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
        linarith
      have hTexp : T * Real.exp (-2 * π * T) ≤ π⁻¹ * Real.exp (-π * T) := by
        have hpe := pow_mul_exp_neg_le 1 Real.pi_pos hT0.le
        simp only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul] at hpe
        have hsplit : Real.exp (-2 * π * T) = Real.exp (-π * T) * Real.exp (-π * T) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hsplit]
        calc T * (Real.exp (-π * T) * Real.exp (-π * T))
            = (T * Real.exp (-π * T)) * Real.exp (-π * T) := by ring
          _ ≤ π⁻¹ * Real.exp (-π * T) := by gcongr
      have hexp2 : Real.exp (-2 * π * T) ≤ Real.exp (-π * T) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, hT0])
      have htri := norm_sub_le ((2 * (w1 : ℂ) - 1) * phi24 w1)
        ((12 * I / π) * (phiM10 w1 - 60480 * cexp (-2 * π * I * (w1 : ℂ)) - 9434880))
      rw [norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le] at htri
      have hm1 : ‖2 * (w1 : ℂ) - 1‖ * ‖phi24 w1‖ ≤ 5 * C0 * π⁻¹ * Real.exp (-π * T) := by
        calc ‖2 * (w1 : ℂ) - 1‖ * ‖phi24 w1‖ ≤ (5 * T) * (C0 * Real.exp (-2 * π * T)) := by gcongr
          _ = 5 * C0 * (T * Real.exp (-2 * π * T)) := by ring
          _ ≤ 5 * C0 * (π⁻¹ * Real.exp (-π * T)) := by gcongr
          _ = 5 * C0 * π⁻¹ * Real.exp (-π * T) := by ring
      have hm2 : 12 / π * ‖phiM10 w1 - 60480 * cexp (-2 * π * I * (w1 : ℂ)) - 9434880‖ ≤
          (12 / π) * C10 * Real.exp (-π * T) := by
        have hpos : 0 ≤ 12 / π := by positivity
        calc 12 / π * ‖phiM10 w1 - 60480 * cexp (-2 * π * I * (w1 : ℂ)) - 9434880‖
            ≤ 12 / π * (C10 * Real.exp (-2 * π * T)) := by gcongr
          _ ≤ 12 / π * (C10 * Real.exp (-π * T)) := by gcongr
          _ = (12 / π) * C10 * Real.exp (-π * T) := by ring
      simp only [M]; linarith
    simpa using hbound
  have hEv : (fun T : ℝ =>
      I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
              aKernel1_24 (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (0 ^ 2 : ℂ))) +
           (∫ α in Set.Ioc (0 : ℝ) (π / 2),
              aKernel2_24 (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (0 ^ 2 : ℂ))) -
           2 * (∫ t in Set.Ioc (0 : ℝ) 1,
              (aKernel3_24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (0 ^ 2 : ℂ))) +
           2 * (∫ t in (1 : ℝ)..T,
              (aKernel4_24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (0 ^ 2 : ℂ))))) =ᶠ[
      Filter.atTop]
      (fun T : ℝ =>
        I * (∫ u in (0 : ℝ)..1,
          (aKernel3_24 ((u : ℂ) + (T : ℂ) * I) - aKernel3_24 ((u : ℂ) - 1 + (T : ℂ) * I)))) := by
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with T hT
    simpa using a24_contour_at_T 0 hT
  exact tendsto_nhds_unique hLHS (hRHS.congr' hEv.symm)

/-- Exact value at the origin: `b24(0) = 0`. -/
theorem b24_zero : b24 0 = 0 := by
  apply Complex.ofReal_injective
  have hLHS : Filter.Tendsto (fun T : ℝ =>
      I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
              psiTC24 (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (0 ^ 2 : ℂ))) +
           (∫ α in Set.Ioc (0 : ℝ) (π / 2),
              psiTC24 (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (0 ^ 2 : ℂ))) -
           2 * (∫ t in Set.Ioc (0 : ℝ) 1,
              (psiSC24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (0 ^ 2 : ℂ))) +
           2 * (∫ t in (1 : ℝ)..T,
              (psiIC24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (0 ^ 2 : ℂ)))))
      Filter.atTop (nhds (b24 0 : ℂ)) := by
    have h4 := tendsto_intervalIntegral_Ioi_right (1 : ℝ) (integrableOn_psiIC24_Ioi 0)
    have hc0 : Filter.Tendsto (fun _ : ℝ =>
        (∫ α in Set.Ioc (0 : ℝ) (π / 2),
          psiTC24 (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (0 ^ 2 : ℂ))) +
        (∫ α in Set.Ioc (0 : ℝ) (π / 2),
          psiTC24 (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (0 ^ 2 : ℂ))) -
        2 * (∫ t in Set.Ioc (0 : ℝ) 1,
          (psiSC24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (0 ^ 2 : ℂ))))
        Filter.atTop (nhds _) := tendsto_const_nhds
    have hlim := (hc0.add (h4.const_mul 2)).const_mul I
    convert hlim using 1
    rw [b24_apply 0]; simp
  obtain ⟨C, hC, hpsiI⟩ := exists_bound_psiI24_of_half_le
  have hRHS : Filter.Tendsto (fun T : ℝ =>
      I * (∫ u in (0 : ℝ)..1,
        (psiSC24 ((u : ℂ) + (T : ℂ) * I) - psiSC24 ((u : ℂ) - 1 + (T : ℂ) * I))))
      Filter.atTop (nhds ((0 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_zero, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_const_mul_exp_neg_atTop (C := C) Real.pi_pos)
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with T hT
    have hT0 : 0 < T := zero_lt_one.trans hT
    rw [norm_mul, Complex.norm_I, one_mul]
    have hbound : ‖∫ u in (0 : ℝ)..1,
        (psiSC24 ((u : ℂ) + (T : ℂ) * I) - psiSC24 ((u : ℂ) - 1 + (T : ℂ) * I))‖ ≤
        (C * Real.exp (-π * T)) * |(1 : ℝ) - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => ?_
      have hz1 : 0 < ((u : ℂ) + (T : ℂ) * I).im := by simpa using hT0
      have hz2 : 0 < ((u : ℂ) - 1 + (T : ℂ) * I).im := by simpa using hT0
      set w1 : ℍ := ⟨(u : ℂ) + (T : ℂ) * I, hz1⟩
      set w2 : ℍ := ⟨(u : ℂ) - 1 + (T : ℂ) * I, hz2⟩
      have hw_eq : w1 = (1 : ℝ) +ᵥ w2 := by
        apply UpperHalfPlane.ext
        simp [w1, w2, UpperHalfPlane.coe_vadd]; ring
      have hS2 : psiS24 w2 = psiT24 w1 := by
        have h := psiT24_vadd_one w2
        rw [← hw_eq] at h
        exact h.symm
      unfold psiSC24
      rw [ofComplex_eq_mk_of_im_pos hz1, ofComplex_eq_mk_of_im_pos hz2]
      change ‖psiS24 w1 - psiS24 w2‖ ≤ _
      rw [hS2,
        show psiS24 w1 - psiT24 w1 = -psiI24 w1 by linear_combination -(psiT24_sub_psiS24 w1),
        norm_neg]
      have hw1_im : w1.im = T := by simp [w1]
      simpa [hw1_im] using hpsiI w1 (by rw [hw1_im]; linarith)
    simpa using hbound
  have hEv : (fun T : ℝ =>
      I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
              psiTC24 (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (0 ^ 2 : ℂ))) +
           (∫ α in Set.Ioc (0 : ℝ) (π / 2),
              psiTC24 (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (0 ^ 2 : ℂ))) -
           2 * (∫ t in Set.Ioc (0 : ℝ) 1,
              (psiSC24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (0 ^ 2 : ℂ))) +
           2 * (∫ t in (1 : ℝ)..T,
              (psiIC24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (0 ^ 2 : ℂ))))) =ᶠ[
      Filter.atTop]
      (fun T : ℝ =>
        I * (∫ u in (0 : ℝ)..1,
          (psiSC24 ((u : ℂ) + (T : ℂ) * I) - psiSC24 ((u : ℂ) - 1 + (T : ℂ) * I)))) := by
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with T hT
    simpa using b24_contour_at_T 0 hT
  exact tendsto_nhds_unique hLHS (hRHS.congr' hEv.symm)

/-! #### Dimension-24 magic function `magicFunction24` and `g₂₄(x) ≤ 0` for `‖x‖ ≥ 2` -/

/-- Optimal Cohn–Elkies magic function in dimension 24:
`g₂₄(x) = (π / 113218560) a₂₄(x) - (1 / (262080 π)) b₂₄(x)`. -/
def magicFunction24 : 𝓢(E24, ℝ) :=
  (π / 113218560) • a24 - (1 / (262080 * π)) • b24

/-- Pointwise formula for `magicFunction24`. -/
theorem magicFunction24_apply (x : E24) :
    magicFunction24 x = (π / 113218560) * a24 x - (1 / (262080 * π)) * b24 x := by
  simp [magicFunction24, smul_eq_mul]

/-- Radial symmetry of `magicFunction24`. -/
theorem magicFunction24_radial (x y : E24) (hxy : ‖x‖ = ‖y‖) :
    magicFunction24 x = magicFunction24 y := by
  simp only [magicFunction24_apply, a24_radial x y hxy, b24_radial x y hxy]

/-- Normalization `g₂₄(0) = 1`. -/
theorem magicFunction24_zero : magicFunction24 0 = 1 := by
  rw [magicFunction24_apply, a24_zero, b24_zero]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  field_simp; ring

/-- Exact Fourier transform of `magicFunction24`:
`ĝ₂₄(ξ) = (π / 113218560) a₂₄(ξ) + (1 / (262080 π)) b₂₄(ξ)`. -/
theorem fourier_magicFunction24 (ξ : E24) :
    𝓕 (fun x : E24 => (magicFunction24 x : ℂ)) ξ =
      (((π / 113218560) * a24 ξ + (1 / (262080 * π)) * b24 ξ : ℝ) : ℂ) := by
  let aC : 𝓢(E24, ℂ) := SchwartzMap.postcompCLM Complex.ofRealCLM a24
  let bC : 𝓢(E24, ℂ) := SchwartzMap.postcompCLM Complex.ofRealCLM b24
  let gC : 𝓢(E24, ℂ) :=
    ((π / 113218560 : ℝ) : ℂ) • aC - ((1 / (262080 * π) : ℝ) : ℂ) • bC
  have hg_eq : (fun x : E24 => (magicFunction24 x : ℂ)) = (gC : E24 → ℂ) := by
    ext x
    simp [gC, aC, bC, magicFunction24_apply, SchwartzMap.postcompCLM_apply, smul_eq_mul]
  rw [hg_eq, ← SchwartzMap.fourier_coe]
  change (SchwartzMap.fourierTransformCLM ℂ
    (((π / 113218560 : ℝ) : ℂ) • aC - ((1 / (262080 * π) : ℝ) : ℂ) • bC)) ξ = _
  simp only [map_sub, map_smul, SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe,
    sub_apply, smul_apply, smul_eq_mul]
  have haC : (aC : E24 → ℂ) = fun x => (a24 x : ℂ) := by
    ext x; simp [aC, SchwartzMap.postcompCLM_apply]
  have hbC : (bC : E24 → ℂ) = fun x => (b24 x : ℂ) := by
    ext x; simp [bC, SchwartzMap.postcompCLM_apply]
  rw [haC, hbC, fourier_a24, fourier_b24]
  push_cast; ring

/-- Normalization `ĝ₂₄(0) = 1`. -/
theorem fourier_magicFunction24_zero :
    𝓕 (fun x : E24 => (magicFunction24 x : ℂ)) 0 = 1 := by
  rw [fourier_magicFunction24, a24_zero, b24_zero]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  norm_cast
  field_simp; ring

/-- Real-valuedness of `ĝ₂₄(ξ)` for all `ξ ∈ ℝ²⁴`. -/
theorem fourier_magicFunction24_im_eq_zero (ξ : E24) :
    (𝓕 (fun x : E24 => (magicFunction24 x : ℂ)) ξ).im = 0 := by
  rw [fourier_magicFunction24, Complex.ofReal_im]

private lemma norm_cexp_neg_two_pi_I (z : ℂ) :
    ‖cexp (-2 * π * I * z)‖ = Real.exp (2 * π * z.im) := by
  rw [Complex.norm_exp]
  congr 1
  have h1 : -2 * (π : ℂ) * I * z = ((-2 * π : ℝ) : ℂ) * (I * z) := by push_cast; ring
  rw [h1, Complex.re_ofReal_mul, Complex.I_mul_re]
  ring

private lemma exists_bound_aKernel3_24_of_half_le :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, |z.re| ≤ 1 → 1 / 2 ≤ z.im →
      ‖aKernel3_24 z‖ ≤ C * Real.exp (4 * π * z.im) := by
  obtain ⟨C0, hC0, hphi24⟩ := exists_bound_phi24_of_half_le
  obtain ⟨C10, hC10, hphiM10⟩ := exists_bound_phiM10_sub_of_half_le
  obtain ⟨C12, hC12, hphiM12⟩ := exists_bound_phiM12_of_half_le
  let M10 : ℝ := C10 + 60480 + 9434880
  let C : ℝ := 9 * C0 * (2 * (2 * π)⁻¹ ^ 2) +
    (12 / π) * (1 + (2 * π)⁻¹) * M10 + (36 / π ^ 2) * C12
  refine ⟨C, by positivity, fun z hre him => ?_⟩
  have hz_pos : 0 < z.im := by linarith
  set w : ℍ := ⟨z, hz_pos⟩
  have hw_im : w.im = z.im := rfl
  rw [aKernel3_24_eq_expand hz_pos]
  have hz_le : ‖z‖ ≤ 1 + z.im := by
    have heq : z = (z.re : ℂ) + (z.im : ℂ) * I := (Complex.re_add_im z).symm
    have htri := norm_add_le (z.re : ℂ) ((z.im : ℂ) * I)
    rw [← heq, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hz_pos.le, Complex.norm_I, mul_one] at htri
    linarith
  have hz_le3 : ‖z‖ ≤ 3 * z.im := by linarith
  have he2_ge1 : (1 : ℝ) ≤ Real.exp (2 * π * z.im) := Real.one_le_exp (by positivity)
  have he4_ge1 : (1 : ℝ) ≤ Real.exp (4 * π * z.im) := Real.one_le_exp (by positivity)
  have he4_sq : Real.exp (2 * π * z.im) * Real.exp (2 * π * z.im) = Real.exp (4 * π * z.im) := by
    rw [← Real.exp_add]; congr 1; ring
  have hphi24_b := hphi24 w him
  have hphiM12_b := hphiM12 w him
  rw [hw_im] at hphi24_b hphiM12_b
  have hphiM10_b : ‖phiM10 w‖ ≤ M10 * Real.exp (2 * π * z.im) := by
    have hb := hphiM10 w him
    rw [hw_im] at hb
    have he_neg : Real.exp (-2 * π * z.im) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, hz_pos])
    have hsplit : phiM10 w =
        (phiM10 w - 60480 * cexp (-2 * π * I * (w : ℂ)) - 9434880) +
          60480 * cexp (-2 * π * I * (w : ℂ)) + 9434880 := by ring
    rw [hsplit]
    have ht1 := norm_add_le
      ((phiM10 w - 60480 * cexp (-2 * π * I * (w : ℂ)) - 9434880) +
        60480 * cexp (-2 * π * I * (w : ℂ))) 9434880
    have ht2 := norm_add_le
      (phiM10 w - 60480 * cexp (-2 * π * I * (w : ℂ)) - 9434880)
      (60480 * cexp (-2 * π * I * (w : ℂ)))
    rw [norm_mul, Complex.norm_ofNat, norm_cexp_neg_two_pi_I] at ht2
    rw [Complex.norm_ofNat] at ht1
    change ‖phiM10 w - 60480 * cexp (-2 * π * I * z) - 9434880 +
        60480 * cexp (-2 * π * I * z)‖ ≤ _ at ht2
    have himw : (w : ℂ).im = z.im := rfl
    rw [himw] at ht2
    simp only [M10]; nlinarith
  have hterm1 : ‖z ^ 2 * phi24 w‖ ≤
      9 * C0 * (2 * (2 * π)⁻¹ ^ 2) * Real.exp (4 * π * z.im) := by
    rw [norm_mul, norm_pow]
    have hp2 := pow_mul_exp_neg_le 2 (by positivity : (0 : ℝ) < 2 * π) hz_pos.le
    simp only [Nat.factorial_two, Nat.cast_ofNat] at hp2
    have h9 : ‖z‖ ^ 2 ≤ 9 * z.im ^ 2 := by
      calc ‖z‖ ^ 2 ≤ (3 * z.im) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz_le3 2
        _ = 9 * z.im ^ 2 := by ring
    have hconst : ‖z‖ ^ 2 * ‖phi24 w‖ ≤ 9 * C0 * (2 * (2 * π)⁻¹ ^ 2) := by
      calc ‖z‖ ^ 2 * ‖phi24 w‖ ≤ (9 * z.im ^ 2) * (C0 * Real.exp (-2 * π * z.im)) := by gcongr
        _ = 9 * C0 * (z.im ^ 2 * Real.exp (-(2 * π) * z.im)) := by ring_nf
        _ ≤ 9 * C0 * (2 * (2 * π)⁻¹ ^ 2) := by gcongr
    have hnn : 0 ≤ 9 * C0 * (2 * (2 * π)⁻¹ ^ 2) := by positivity
    calc ‖z‖ ^ 2 * ‖phi24 w‖ ≤ 9 * C0 * (2 * (2 * π)⁻¹ ^ 2) * 1 := by linarith
      _ ≤ 9 * C0 * (2 * (2 * π)⁻¹ ^ 2) * Real.exp (4 * π * z.im) := by gcongr
  have hterm2 : ‖(12 * I / π) * z * phiM10 w‖ ≤
      (12 / π) * (1 + (2 * π)⁻¹) * M10 * Real.exp (4 * π * z.im) := by
    rw [norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have hze : z.im ≤ (2 * π)⁻¹ * Real.exp (2 * π * z.im) := by
      have h1 := Real.add_one_le_exp (2 * π * z.im)
      have h2 : 2 * π * z.im ≤ Real.exp (2 * π * z.im) := by linarith
      have hm := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (2 * π)⁻¹)
      have hcancel : (2 * π)⁻¹ * (2 * π * z.im) = z.im := by field_simp
      linarith
    have hz_exp : ‖z‖ ≤ (1 + (2 * π)⁻¹) * Real.exp (2 * π * z.im) := by nlinarith
    calc 12 / π * ‖z‖ * ‖phiM10 w‖
        ≤ 12 / π * ((1 + (2 * π)⁻¹) * Real.exp (2 * π * z.im)) *
            (M10 * Real.exp (2 * π * z.im)) := by gcongr
      _ = (12 / π) * (1 + (2 * π)⁻¹) * M10 *
            (Real.exp (2 * π * z.im) * Real.exp (2 * π * z.im)) := by ring
      _ = (12 / π) * (1 + (2 * π)⁻¹) * M10 * Real.exp (4 * π * z.im) := by rw [he4_sq]
  have hterm3 : ‖(36 / (π : ℂ) ^ 2) * phiM12 w‖ ≤ (36 / π ^ 2) * C12 * Real.exp (4 * π * z.im) := by
    rw [norm_mul, norm_div, Complex.norm_ofNat, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    calc 36 / π ^ 2 * ‖phiM12 w‖ ≤ 36 / π ^ 2 * (C12 * Real.exp (4 * π * z.im)) := by gcongr
      _ = (36 / π ^ 2) * C12 * Real.exp (4 * π * z.im) := by ring
  have htri1 := norm_sub_le (z ^ 2 * phi24 w - (12 * I / π) * z * phiM10 w)
    ((36 / (π : ℂ) ^ 2) * phiM12 w)
  have htri2 := norm_sub_le (z ^ 2 * phi24 w) ((12 * I / π) * z * phiM10 w)
  simp only [C]; linarith

private def gKernel3_24 (z : ℂ) : ℂ :=
  ((π / 113218560 : ℝ) : ℂ) * aKernel3_24 z - ((1 / (262080 * π) : ℝ) : ℂ) * psiSC24 z

/-- Exact Laplace representation of `magicFunction24 x` for `2 < ‖x‖`, showing
`magicFunction24 x = 4 sin²(π ‖x‖² / 2) ∫_0^∞ G24(t) exp(-π ‖x‖² t) dt ≤ 0`. -/
private lemma magicFunction24_nonpos_of_two_lt {x : E24} (hx : 2 < ‖x‖) :
    magicFunction24 x ≤ 0 := by
  have hx2 : 4 < ‖x‖ ^ 2 := by nlinarith
  have hgap : 0 < π * (‖x‖ ^ 2 - 4) := mul_pos Real.pi_pos (by linarith)
  obtain ⟨C0, hC0, hphi24⟩ := exists_bound_phi24_of_half_le
  obtain ⟨CI, hCI, hpsiI⟩ := exists_bound_psiI24_of_half_le
  obtain ⟨C3, hC3, ha3⟩ := exists_bound_aKernel3_24_of_half_le
  obtain ⟨CS, hCS, hpsiS⟩ := exists_bound_psiS24_of_half_le
  have hIt : Continuous (fun t : ℝ => I * (t : ℂ)) := continuous_const.mul Complex.continuous_ofReal
  have hg_diff : DifferentiableOn ℂ gKernel3_24 upperHalfPlaneSet :=
    ((differentiableOn_const _).mul aKernel3_24_diff).sub
      ((differentiableOn_const _).mul psiSC24_diff)
  have h_a_Ioc : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖aKernel3_24 (I * (t : ℂ))‖ ≤ C0 := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hinv : -1 / (I * (t : ℂ)) = I * ((t⁻¹ : ℝ) : ℂ) := by
      have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
      push_cast; field_simp; simp [Complex.I_sq]
    have hpos : 0 < t⁻¹ := inv_pos.mpr ht0
    unfold aKernel3_24 phi24C
    rw [hinv, ofComplex_eq_mk_of_im_pos (by simpa using hpos), norm_mul, norm_pow]
    have hnt : ‖I * (t : ℂ)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg ht0.le]; exact ht.2
    have hw_half : 1 / 2 ≤ (imPt t⁻¹ hpos).im := by
      have : 1 ≤ t⁻¹ := (one_le_inv₀ ht0).mpr ht.2; simp [imPt]; linarith
    have hb := hphi24 (imPt t⁻¹ hpos) hw_half
    have he2 : Real.exp (-2 * π * (imPt t⁻¹ hpos).im) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      rw [imPt_im]
      have hnn : 0 ≤ 2 * π * t⁻¹ := by positivity
      linarith
    calc ‖I * (t : ℂ)‖ ^ 10 * ‖phi24 (imPt t⁻¹ hpos)‖ ≤ 1 ^ 10 * (C0 * 1) := by
          have : ‖phi24 (imPt t⁻¹ hpos)‖ ≤ C0 * 1 := by nlinarith
          gcongr
      _ = C0 := by ring
  have h_b_Ioc : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖psiSC24 (I * (t : ℂ))‖ ≤ CI := by
    intro t ht
    have ht0 : 0 < t := ht.1
    set z : ℍ := imPt t ht0
    have hEq := psiS24_imPt_eq_pow_ten_mul_psiI24 t ht0
    unfold psiSC24; rw [ofComplex_eq_mk_of_im_pos (by simpa using ht0)]
    change ‖psiS24 z‖ ≤ CI
    rw [hEq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg ht0.le 10)]
    have hw_half : 1 / 2 ≤ (imPt t⁻¹ (inv_pos.mpr ht0)).im := by
      have : 1 ≤ t⁻¹ := (one_le_inv₀ ht0).mpr ht.2; simp [imPt]; linarith
    have hb := hpsiI (imPt t⁻¹ (inv_pos.mpr ht0)) hw_half
    have he2 : Real.exp (-π * (imPt t⁻¹ (inv_pos.mpr ht0)).im) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      rw [imPt_im]
      have hnn : 0 ≤ π * t⁻¹ := by positivity
      linarith
    have ht10 : t ^ 10 ≤ 1 := pow_le_one₀ ht0.le ht.2
    calc t ^ 10 * ‖psiI24 (imPt t⁻¹ (inv_pos.mpr ht0))‖ ≤ 1 * (CI * 1) := by
          have : ‖psiI24 (imPt t⁻¹ (inv_pos.mpr ht0))‖ ≤ CI * 1 := by nlinarith
          gcongr
      _ = CI := by ring
  let CG4 : ℝ := (π / 113218560) * C3 + (1 / (262080 * π)) * CS
  have hg_hi : ∀ z : ℂ, |z.re| ≤ 1 → 1 / 2 ≤ z.im →
      ‖gKernel3_24 z‖ ≤ CG4 * Real.exp (4 * π * z.im) := by
    intro z hre him
    have hz_pos : 0 < z.im := by linarith
    have h1 := ha3 z hre him
    have h2 : ‖psiSC24 z‖ ≤ CS * Real.exp (4 * π * z.im) := by
      unfold psiSC24; rw [ofComplex_eq_mk_of_im_pos hz_pos]
      simpa using hpsiS ⟨z, hz_pos⟩ him
    unfold gKernel3_24
    have htri := norm_sub_le (((π / 113218560 : ℝ) : ℂ) * aKernel3_24 z)
      (((1 / (262080 * π) : ℝ) : ℂ) * psiSC24 z)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at htri
    have hpa : 0 ≤ π / 113218560 := by positivity
    have hpb : 0 ≤ 1 / (262080 * π) := by positivity
    simp only [CG4]; nlinarith
  have hint_g : IntegrableOn (fun t : ℝ =>
      gKernel3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)))
      (Set.Ioi 0) volume := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    refine IntegrableOn.union ?_ ?_
    · have hcont : ContinuousOn (fun t : ℝ =>
          gKernel3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)))
          (Set.Ioc 0 1) :=
        (hg_diff.continuousOn.comp hIt.continuousOn
          (fun t ht => by simpa [upperHalfPlaneSet] using ht.1)).mul
          (Complex.continuous_exp.comp
            ((continuous_const.mul hIt).mul continuous_const)).continuousOn
      refine (integrableOn_const (C := (π / 113218560) * C0 + (1 / (262080 * π)) * CI)
        (hs := measure_Ioc_lt_top.ne)).mono' (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 < t := ht.1
      rw [norm_mul, Complex.norm_exp]
      have hre : (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)).re = -π * ‖x‖ ^ 2 * t := by
        have : π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ) = ((-π * ‖x‖ ^ 2 * t : ℝ) : ℂ) := by
          push_cast; ring_nf; simp only [Complex.I_sq]; ring
        rw [this, Complex.ofReal_re]
      rw [hre]
      have he1 : Real.exp (-π * ‖x‖ ^ 2 * t) ≤ 1 := by
        refine Real.exp_le_one_iff.mpr ?_
        have hnn : 0 ≤ π * ‖x‖ ^ 2 * t := by positivity
        linarith
      have htri : ‖gKernel3_24 (I * (t : ℂ))‖ ≤
          (π / 113218560) * C0 + (1 / (262080 * π)) * CI := by
        unfold gKernel3_24
        have h1 := norm_sub_le (((π / 113218560 : ℝ) : ℂ) * aKernel3_24 (I * (t : ℂ)))
          (((1 / (262080 * π) : ℝ) : ℂ) * psiSC24 (I * (t : ℂ)))
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h1
        have hpa : 0 ≤ π / 113218560 := by positivity
        have hpb : 0 ≤ 1 / (262080 * π) := by positivity
        have ha := h_a_Ioc t ht
        have hb := h_b_Ioc t ht
        nlinarith
      calc ‖gKernel3_24 (I * (t : ℂ))‖ * Real.exp (-π * ‖x‖ ^ 2 * t)
          ≤ ((π / 113218560) * C0 + (1 / (262080 * π)) * CI) * 1 := by gcongr
        _ = (π / 113218560) * C0 + (1 / (262080 * π)) * CI := mul_one _
    · have hcont : ContinuousOn (fun t : ℝ =>
          gKernel3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)))
          (Set.Ioi 1) :=
        (hg_diff.continuousOn.comp hIt.continuousOn
          (fun t ht => by simpa [upperHalfPlaneSet] using zero_lt_one.trans ht)).mul
          (Complex.continuous_exp.comp
            ((continuous_const.mul hIt).mul continuous_const)).continuousOn
      refine ((integrableOn_exp_mul_Ioi (a := -(π * (‖x‖ ^ 2 - 4)))
        (by linarith) 1).const_mul CG4).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, Complex.norm_exp]
      have hre : (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)).re = -π * ‖x‖ ^ 2 * t := by
        have : π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ) = ((-π * ‖x‖ ^ 2 * t : ℝ) : ℂ) := by
          push_cast; ring_nf; simp only [Complex.I_sq]; ring
        rw [this, Complex.ofReal_re]
      rw [hre]
      have hb := hg_hi (I * (t : ℂ)) (by simp) (by simp; linarith [ht.out])
      simp only [Complex.I_mul_im, Complex.ofReal_re] at hb
      calc ‖gKernel3_24 (I * (t : ℂ))‖ * Real.exp (-π * ‖x‖ ^ 2 * t)
          ≤ (CG4 * Real.exp (4 * π * t)) * Real.exp (-π * ‖x‖ ^ 2 * t) := by gcongr
        _ = CG4 * Real.exp (-(π * (‖x‖ ^ 2 - 4)) * t) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hLHS : Filter.Tendsto (fun T : ℝ =>
      ((π / 113218560 : ℝ) : ℂ) *
        (I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
                aKernel1_24 (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (‖x‖ ^ 2 : ℂ))) +
              (∫ α in Set.Ioc (0 : ℝ) (π / 2),
                aKernel2_24 (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (‖x‖ ^ 2 : ℂ))) -
              2 * (∫ t in Set.Ioc (0 : ℝ) 1,
                (aKernel3_24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))) +
              2 * (∫ t in (1 : ℝ)..T,
                (aKernel4_24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))))) -
      ((1 / (262080 * π) : ℝ) : ℂ) *
        (I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
                psiTC24 (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (‖x‖ ^ 2 : ℂ))) +
              (∫ α in Set.Ioc (0 : ℝ) (π / 2),
                psiTC24 (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (‖x‖ ^ 2 : ℂ))) -
              2 * (∫ t in Set.Ioc (0 : ℝ) 1,
                (psiSC24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))) +
              2 * (∫ t in (1 : ℝ)..T,
                (psiIC24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))))))
      Filter.atTop (nhds (magicFunction24 x : ℂ)) := by
    have ha4 := tendsto_intervalIntegral_Ioi_right (1 : ℝ) (integrableOn_aKernel4_24_Ioi ‖x‖)
    have hb4 := tendsto_intervalIntegral_Ioi_right (1 : ℝ) (integrableOn_psiIC24_Ioi ‖x‖)
    have h1 : Filter.Tendsto (fun T : ℝ =>
        I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
                aKernel1_24 (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (‖x‖ ^ 2 : ℂ))) +
             (∫ α in Set.Ioc (0 : ℝ) (π / 2),
                aKernel2_24 (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (‖x‖ ^ 2 : ℂ))) -
             2 * (∫ t in Set.Ioc (0 : ℝ) 1,
                (aKernel3_24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))) +
             2 * (∫ t in (1 : ℝ)..T,
                (aKernel4_24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)))))
        Filter.atTop (nhds (a24 x : ℂ)) := by
      rw [a24_apply x]; exact (tendsto_const_nhds.add (ha4.const_mul 2)).const_mul I
    have h2 : Filter.Tendsto (fun T : ℝ =>
        I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
                psiTC24 (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (‖x‖ ^ 2 : ℂ))) +
             (∫ α in Set.Ioc (0 : ℝ) (π / 2),
                psiTC24 (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (‖x‖ ^ 2 : ℂ))) -
             2 * (∫ t in Set.Ioc (0 : ℝ) 1,
                (psiSC24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))) +
             2 * (∫ t in (1 : ℝ)..T,
                (psiIC24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)))))
        Filter.atTop (nhds (b24 x : ℂ)) := by
      rw [b24_apply x]; exact (tendsto_const_nhds.add (hb4.const_mul 2)).const_mul I
    have hcomb := (h1.const_mul ((π / 113218560 : ℝ) : ℂ)).sub
      (h2.const_mul ((1 / (262080 * π) : ℝ) : ℂ))
    convert hcomb using 1
    rw [magicFunction24_apply]; push_cast; rfl
  have htop_lim : Filter.Tendsto (fun T : ℝ =>
      I * (∫ u in (0 : ℝ)..1,
        (gKernel3_24 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖x‖ ^ 2 : ℂ)) -
          gKernel3_24 ((u : ℂ) - 1 + (T : ℂ) * I)) *
          cexp (π * I * (‖x‖ ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))))
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_const_mul_exp_neg_atTop (C := 2 * CG4) hgap)
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with T hT
    rw [norm_mul, Complex.norm_I, one_mul]
    have hbound : ‖∫ u in (0 : ℝ)..1,
        (gKernel3_24 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖x‖ ^ 2 : ℂ)) -
          gKernel3_24 ((u : ℂ) - 1 + (T : ℂ) * I)) *
          cexp (π * I * (‖x‖ ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))‖ ≤
        (2 * CG4 * Real.exp (-(π * (‖x‖ ^ 2 - 4)) * T)) * |(1 : ℝ) - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
      rw [Set.uIoc_of_le zero_le_one] at hu
      rw [norm_mul, Complex.norm_exp]
      have hre : (π * I * (‖x‖ ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I)).re = -π * ‖x‖ ^ 2 * T := by
        have : π * I * (‖x‖ ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I) =
            ((π * ‖x‖ ^ 2 : ℝ) : ℂ) * (-(T : ℂ) + (u : ℂ) * I) := by
          push_cast; ring_nf; simp only [Complex.I_sq]; ring
        rw [this, Complex.re_ofReal_mul, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
          Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im]
        ring
      rw [hre]
      have hE : ‖cexp (-π * I * (‖x‖ ^ 2 : ℂ))‖ = 1 := by
        rw [show -π * I * (‖x‖ ^ 2 : ℂ) = ((-(π * ‖x‖ ^ 2) : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      have hb1 := hg_hi ((u : ℂ) + (T : ℂ) * I)
        (by simp [abs_of_pos hu.1, hu.2]) (by simp; linarith)
      have hb2 := hg_hi ((u : ℂ) - 1 + (T : ℂ) * I)
        (by simp [abs_of_nonpos (show u - 1 ≤ 0 by linarith [hu.2])]; linarith [hu.1])
        (by simp; linarith)
      simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.one_im,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_zero, mul_one,
        add_zero, sub_zero, zero_add] at hb1 hb2
      have htri := norm_sub_le
        (gKernel3_24 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖x‖ ^ 2 : ℂ)))
        (gKernel3_24 ((u : ℂ) - 1 + (T : ℂ) * I))
      rw [norm_mul, hE, mul_one] at htri
      calc ‖gKernel3_24 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖x‖ ^ 2 : ℂ)) -
              gKernel3_24 ((u : ℂ) - 1 + (T : ℂ) * I)‖ * Real.exp (-π * ‖x‖ ^ 2 * T)
          ≤ (2 * CG4 * Real.exp (4 * π * T)) * Real.exp (-π * ‖x‖ ^ 2 * T) := by
            have hle : ‖gKernel3_24 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖x‖ ^ 2 : ℂ)) -
                gKernel3_24 ((u : ℂ) - 1 + (T : ℂ) * I)‖ ≤ 2 * CG4 * Real.exp (4 * π * T) := by
              linarith
            gcongr
        _ = 2 * CG4 * Real.exp (-(π * (‖x‖ ^ 2 - 4)) * T) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    simpa using hbound
  have hIoc_lim : Filter.Tendsto (fun T : ℝ =>
      ∫ t in Set.Ioc (0 : ℝ) T,
        gKernel3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)))
      Filter.atTop (nhds (∫ t in Set.Ioi (0 : ℝ),
        gKernel3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)))) := by
    have h := tendsto_intervalIntegral_Ioi_right (0 : ℝ) hint_g
    refine h.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    exact intervalIntegral.integral_of_le hT.le
  have hRHS := (hIoc_lim.const_mul (4 * ((Real.sin (π * ‖x‖ ^ 2 / 2) : ℝ) : ℂ) ^ 2)).add htop_lim
  have hEv : (fun T : ℝ =>
      ((π / 113218560 : ℝ) : ℂ) *
        (I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
                aKernel1_24 (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (‖x‖ ^ 2 : ℂ))) +
              (∫ α in Set.Ioc (0 : ℝ) (π / 2),
                aKernel2_24 (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (‖x‖ ^ 2 : ℂ))) -
              2 * (∫ t in Set.Ioc (0 : ℝ) 1,
                (aKernel3_24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))) +
              2 * (∫ t in (1 : ℝ)..T,
                (aKernel4_24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))))) -
      ((1 / (262080 * π) : ℝ) : ℂ) *
        (I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
                psiTC24 (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (‖x‖ ^ 2 : ℂ))) +
              (∫ α in Set.Ioc (0 : ℝ) (π / 2),
                psiTC24 (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (‖x‖ ^ 2 : ℂ))) -
              2 * (∫ t in Set.Ioc (0 : ℝ) 1,
                (psiSC24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))) +
              2 * (∫ t in (1 : ℝ)..T,
                (psiIC24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)))))) =ᶠ[
      Filter.atTop]
      (fun T : ℝ =>
        4 * ((Real.sin (π * ‖x‖ ^ 2 / 2) : ℝ) : ℂ) ^ 2 *
          (∫ t in Set.Ioc (0 : ℝ) T,
            gKernel3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))) +
        I * (∫ u in (0 : ℝ)..1,
          (gKernel3_24 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖x‖ ^ 2 : ℂ)) -
            gKernel3_24 ((u : ℂ) - 1 + (T : ℂ) * I)) *
            cexp (π * I * (‖x‖ ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I)))) := by
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with T hT
    rw [a24_contour_at_T ‖x‖ hT, b24_contour_at_T ‖x‖ hT]
    have hT0 : 0 < T := zero_lt_one.trans hT
    have hi_aT : IntegrableOn (fun t : ℝ =>
        aKernel3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)))
        (Set.Ioc 0 T) volume := by
      rw [← Set.Ioc_union_Ioc_eq_Ioc zero_le_one hT.le]
      refine IntegrableOn.union ?_ ?_
      · have hcont : ContinuousOn (fun t : ℝ =>
            aKernel3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)))
            (Set.Ioc 0 1) :=
          (aKernel3_24_diff.continuousOn.comp hIt.continuousOn
            (fun t ht => by simpa [upperHalfPlaneSet] using ht.1)).mul
            (Complex.continuous_exp.comp
              ((continuous_const.mul hIt).mul continuous_const)).continuousOn
        refine (integrableOn_const (C := C0) (hs := measure_Ioc_lt_top.ne)).mono'
          (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [norm_mul, Complex.norm_exp]
        have hre : (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)).re = -π * ‖x‖ ^ 2 * t := by
          have : π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ) = ((-π * ‖x‖ ^ 2 * t : ℝ) : ℂ) := by
            push_cast; ring_nf; simp only [Complex.I_sq]; ring
          rw [this, Complex.ofReal_re]
        rw [hre]
        have he1 : Real.exp (-π * ‖x‖ ^ 2 * t) ≤ 1 := by
          refine Real.exp_le_one_iff.mpr ?_
          have ht0 : 0 < t := ht.1
          have hnn : 0 ≤ π * ‖x‖ ^ 2 * t := by positivity
          linarith
        calc ‖aKernel3_24 (I * (t : ℂ))‖ * Real.exp (-π * ‖x‖ ^ 2 * t)
            ≤ C0 * 1 := mul_le_mul (h_a_Ioc t ht) he1 (Real.exp_pos _).le (by positivity)
          _ = C0 := mul_one C0
      · exact ((aKernel3_24_diff.continuousOn.comp hIt.continuousOn
          (fun t ht => by simpa [upperHalfPlaneSet] using lt_of_lt_of_le zero_lt_one ht.1)).mul
          (Complex.continuous_exp.comp
            ((continuous_const.mul hIt).mul
              continuous_const)).continuousOn).integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self
    have hi_bT : IntegrableOn (fun t : ℝ =>
        psiSC24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)))
        (Set.Ioc 0 T) volume := by
      rw [← Set.Ioc_union_Ioc_eq_Ioc zero_le_one hT.le]
      refine IntegrableOn.union ?_ ?_
      · have hcont : ContinuousOn (fun t : ℝ =>
            psiSC24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)))
            (Set.Ioc 0 1) :=
          (psiSC24_diff.continuousOn.comp hIt.continuousOn
            (fun t ht => by simpa [upperHalfPlaneSet] using ht.1)).mul
            (Complex.continuous_exp.comp
              ((continuous_const.mul hIt).mul continuous_const)).continuousOn
        refine (integrableOn_const (C := CI) (hs := measure_Ioc_lt_top.ne)).mono'
          (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [norm_mul, Complex.norm_exp]
        have hre : (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)).re = -π * ‖x‖ ^ 2 * t := by
          have : π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ) = ((-π * ‖x‖ ^ 2 * t : ℝ) : ℂ) := by
            push_cast; ring_nf; simp only [Complex.I_sq]; ring
          rw [this, Complex.ofReal_re]
        rw [hre]
        have he1 : Real.exp (-π * ‖x‖ ^ 2 * t) ≤ 1 := by
          refine Real.exp_le_one_iff.mpr ?_
          have ht0 : 0 < t := ht.1
          have hnn : 0 ≤ π * ‖x‖ ^ 2 * t := by positivity
          linarith
        calc ‖psiSC24 (I * (t : ℂ))‖ * Real.exp (-π * ‖x‖ ^ 2 * t)
            ≤ CI * 1 := mul_le_mul (h_b_Ioc t ht) he1 (Real.exp_pos _).le (by positivity)
          _ = CI := mul_one CI
      · exact ((psiSC24_diff.continuousOn.comp hIt.continuousOn
          (fun t ht => by simpa [upperHalfPlaneSet] using lt_of_lt_of_le zero_lt_one ht.1)).mul
          (Complex.continuous_exp.comp
            ((continuous_const.mul hIt).mul
              continuous_const)).continuousOn).integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self
    have hcomb1 :
        ((π / 113218560 : ℝ) : ℂ) * (∫ t in Set.Ioc (0 : ℝ) T,
          aKernel3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))) -
        ((1 / (262080 * π) : ℝ) : ℂ) * (∫ t in Set.Ioc (0 : ℝ) T,
          psiSC24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))) =
        ∫ t in Set.Ioc (0 : ℝ) T,
          gKernel3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)) := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_sub (hi_aT.const_mul _) (hi_bT.const_mul _)]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
      unfold gKernel3_24; ring
    have hi_topA : IntervalIntegrable (fun u : ℝ =>
        (aKernel3_24 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖x‖ ^ 2 : ℂ)) -
          aKernel3_24 ((u : ℂ) - 1 + (T : ℂ) * I)) *
          cexp (π * I * (‖x‖ ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      exact (((aKernel3_24_diff.continuousOn.comp
        (Complex.continuous_ofReal.add continuous_const).continuousOn
        (fun u _ => by simpa [upperHalfPlaneSet] using hT0)).mul continuousOn_const).sub
        (aKernel3_24_diff.continuousOn.comp
          ((Complex.continuous_ofReal.sub continuous_const).add continuous_const).continuousOn
          (fun u _ => by simpa [upperHalfPlaneSet] using hT0))).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.add continuous_const))).continuousOn
    have hi_topB : IntervalIntegrable (fun u : ℝ =>
        (psiSC24 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖x‖ ^ 2 : ℂ)) -
          psiSC24 ((u : ℂ) - 1 + (T : ℂ) * I)) *
          cexp (π * I * (‖x‖ ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      exact (((psiSC24_diff.continuousOn.comp
        (Complex.continuous_ofReal.add continuous_const).continuousOn
        (fun u _ => by simpa [upperHalfPlaneSet] using hT0)).mul continuousOn_const).sub
        (psiSC24_diff.continuousOn.comp
          ((Complex.continuous_ofReal.sub continuous_const).add continuous_const).continuousOn
          (fun u _ => by simpa [upperHalfPlaneSet] using hT0))).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.add continuous_const))).continuousOn
    have hcomb2 :
        ((π / 113218560 : ℝ) : ℂ) * (∫ u in (0 : ℝ)..1,
          (aKernel3_24 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖x‖ ^ 2 : ℂ)) -
            aKernel3_24 ((u : ℂ) - 1 + (T : ℂ) * I)) *
            cexp (π * I * (‖x‖ ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))) -
        ((1 / (262080 * π) : ℝ) : ℂ) * (∫ u in (0 : ℝ)..1,
          (psiSC24 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖x‖ ^ 2 : ℂ)) -
            psiSC24 ((u : ℂ) - 1 + (T : ℂ) * I)) *
            cexp (π * I * (‖x‖ ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))) =
        ∫ u in (0 : ℝ)..1,
          (gKernel3_24 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖x‖ ^ 2 : ℂ)) -
            gKernel3_24 ((u : ℂ) - 1 + (T : ℂ) * I)) *
            cexp (π * I * (‖x‖ ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (hi_topA.const_mul _) (hi_topB.const_mul _)]
      refine intervalIntegral.integral_congr fun u _ => ?_
      unfold gKernel3_24; ring
    linear_combination (4 * ((Real.sin (π * ‖x‖ ^ 2 / 2) : ℝ) : ℂ) ^ 2) * hcomb1 + I * hcomb2
  have hC_eq := tendsto_nhds_unique hLHS (hRHS.congr' hEv.symm)
  rw [add_zero] at hC_eq
  have hre_eq := congrArg Complex.re hC_eq
  rw [Complex.ofReal_re] at hre_eq
  have hfac_re : (4 * ((Real.sin (π * ‖x‖ ^ 2 / 2) : ℝ) : ℂ) ^ 2 *
      ∫ t in Set.Ioi (0 : ℝ),
        gKernel3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))).re =
      4 * Real.sin (π * ‖x‖ ^ 2 / 2) ^ 2 *
        (∫ t in Set.Ioi (0 : ℝ),
          gKernel3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))).re := by
    have : (4 * ((Real.sin (π * ‖x‖ ^ 2 / 2) : ℝ) : ℂ) ^ 2) =
        ((4 * Real.sin (π * ‖x‖ ^ 2 / 2) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul]
  rw [hfac_re] at hre_eq
  have hcomm := Complex.reCLM.integral_comp_comm hint_g
  change (∫ t in Set.Ioi (0 : ℝ),
      (gKernel3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))).re) =
      (∫ t in Set.Ioi (0 : ℝ),
        gKernel3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))).re at hcomm
  rw [hre_eq, ← hcomm]
  have hfac_nn : 0 ≤ 4 * Real.sin (π * ‖x‖ ^ 2 / 2) ^ 2 := by positivity
  refine mul_nonpos_of_nonneg_of_nonpos hfac_nn
    (setIntegral_nonpos measurableSet_Ioi fun t (ht : 0 < t) => ?_)
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hinv_pos : 0 < t⁻¹ := inv_pos.mpr ht
  have hinv : -1 / (I * (t : ℂ)) = I * ((t⁻¹ : ℝ) : ℂ) := by
    push_cast; field_simp; simp [Complex.I_sq]
  have hexp : cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)) =
      ((Real.exp (-π * ‖x‖ ^ 2 * t) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring_nf; simp only [Complex.I_sq]; ring
  have hpow10 : (I * (t : ℂ)) ^ 10 = ((-(t ^ 10) : ℝ) : ℂ) := by
    push_cast; rw [mul_pow, cI_pow_ten]; ring
  have hre_pt : (gKernel3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))).re =
      G24 t ht * Real.exp (-π * ‖x‖ ^ 2 * t) := by
    unfold gKernel3_24 aKernel3_24 phi24C psiSC24 G24
    rw [hinv, hpow10, hexp, ofComplex_eq_mk_of_im_pos (by simpa using hinv_pos),
      ofComplex_eq_mk_of_im_pos (by simpa using ht),
      mul_comm _ (((Real.exp (-π * ‖x‖ ^ 2 * t) : ℝ) : ℂ)),
      Complex.re_ofReal_mul, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul]
    simp only [imPt]
    ring
  rw [hre_pt]
  exact mul_nonpos_of_nonpos_of_nonneg (G24_imPt_nonpos t ht) (Real.exp_pos _).le

/-- Nonpositivity `g₂₄(x) ≤ 0` of the dimension-24 magic function for all `‖x‖ ≥ 2`. -/
theorem magicFunction24_nonpos_of_two_le {x : E24} (hx : 2 ≤ ‖x‖) :
    magicFunction24 x ≤ 0 := by
  have hlim : Filter.Tendsto (fun s : ℝ => magicFunction24 (s • x))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (magicFunction24 x)) := by
    have hcont : Continuous (fun s : ℝ => magicFunction24 (s • x)) :=
      magicFunction24.continuous.comp (continuous_id.smul continuous_const)
    simpa [one_smul] using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  refine magicFunction24_nonpos_of_two_lt ?_
  rw [norm_smul, Real.norm_of_nonneg (by linarith)]
  nlinarith

/-! ### Section 4: Pole-subtracted positivity `ĝ₂₄(ξ) ≥ 0` and Cohn–Elkies existence theorem -/

private def ghatKernel3_24 (z : ℂ) : ℂ :=
  ((π / 113218560 : ℝ) : ℂ) * aKernel3_24 z + ((1 / (262080 * π) : ℝ) : ℂ) * psiSC24 z

private def ghatSing24 (z : ℂ) : ℂ :=
  (1 / 156 : ℂ) * (-I * z - 10 / (3 * (π : ℂ))) * cexp (-2 * π * I * z)

private def ghatReg3_24 (z : ℂ) : ℂ :=
  ghatKernel3_24 z - ghatSing24 z

private lemma ghatReg3_24_eq_expand {z : ℂ} (hz : 0 < z.im) :
    ghatReg3_24 z =
      ((π / 113218560 : ℝ) : ℂ) * (z ^ 2 * phi24 ⟨z, hz⟩) -
      (I / 9434880) * z * (phiM10 ⟨z, hz⟩ - 60480 * cexp (-2 * π * I * z)) +
      ((1 / (262080 * π) : ℝ) : ℂ) *
        ((psiS24 ⟨z, hz⟩ - (1 / 12 : ℂ) * phiM12 ⟨z, hz⟩) +
          5600 * cexp (-2 * π * I * z)) := by
  unfold ghatReg3_24 ghatKernel3_24 ghatSing24 psiSC24
  rw [aKernel3_24_eq_expand hz, ofComplex_eq_mk_of_im_pos hz]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp; ring

private lemma exists_bound_ghatReg3_24_of_half_le :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, |z.re| ≤ 1 → 1 / 2 ≤ z.im →
      ‖ghatReg3_24 z‖ ≤ C * (1 + z.im) := by
  obtain ⟨C0, hC0, hphi24⟩ := exists_bound_phi24_of_half_le
  obtain ⟨C10, hC10, hphiM10⟩ := exists_bound_phiM10_sub_of_half_le
  obtain ⟨CD, hCD, hdiff⟩ := exists_bound_psiS24_sub_twelfth_phiM12_of_half_le
  let C : ℝ := (π / 113218560) * (9 * C0 * 2 * (2 * π)⁻¹ ^ 2) +
    (1 / 9434880) * (C10 + 9434880) * 3 + (1 / (262080 * π)) * CD
  refine ⟨C, by positivity, fun z hre him => ?_⟩
  have hz_pos : 0 < z.im := by linarith
  set w : ℍ := ⟨z, hz_pos⟩
  have hw_im : w.im = z.im := rfl
  rw [ghatReg3_24_eq_expand hz_pos]
  have hz_le : ‖z‖ ≤ 1 + z.im := by
    have heq : z = (z.re : ℂ) + (z.im : ℂ) * I := (Complex.re_add_im z).symm
    have htri := norm_add_le (z.re : ℂ) ((z.im : ℂ) * I)
    rw [← heq, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hz_pos.le, Complex.norm_I, mul_one] at htri
    linarith
  have hz_le3 : ‖z‖ ≤ 3 * z.im := by linarith
  have hphi24_b := hphi24 w him
  rw [hw_im] at hphi24_b
  have hphiM10_b : ‖phiM10 w - 60480 * cexp (-2 * π * I * z)‖ ≤ C10 + 9434880 := by
    have h1 := hphiM10 w him
    have he1 : Real.exp (-2 * π * w.im) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, hz_pos])
    have htri := norm_add_le (phiM10 w - 60480 * cexp (-2 * π * I * (w : ℂ)) - 9434880) 9434880
    simp only [sub_add_cancel, Complex.norm_ofNat] at htri
    change ‖phiM10 w - 60480 * cexp (-2 * π * I * z)‖ ≤ _ at htri
    nlinarith
  have hdiff_b : ‖(psiS24 w - (1 / 12 : ℂ) * phiM12 w) + 5600 * cexp (-2 * π * I * z)‖ ≤ CD :=
    hdiff w him
  have ht1 : ‖((π / 113218560 : ℝ) : ℂ) * (z ^ 2 * phi24 w)‖ ≤
      (π / 113218560) * (9 * C0 * 2 * (2 * π)⁻¹ ^ 2) * (1 + z.im) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, norm_pow]
    have hp2 := pow_mul_exp_neg_le 2 (by positivity : (0 : ℝ) < 2 * π) hz_pos.le
    simp only [Nat.factorial_two, Nat.cast_ofNat] at hp2
    have h9 : ‖z‖ ^ 2 ≤ 9 * z.im ^ 2 := by
      calc ‖z‖ ^ 2 ≤ (3 * z.im) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz_le3 2
        _ = 9 * z.im ^ 2 := by ring
    have hz_b : ‖z‖ ^ 2 * ‖phi24 w‖ ≤ 9 * C0 * 2 * (2 * π)⁻¹ ^ 2 := by
      calc ‖z‖ ^ 2 * ‖phi24 w‖ ≤ (9 * z.im ^ 2) * (C0 * Real.exp (-2 * π * z.im)) := by gcongr
        _ = 9 * C0 * (z.im ^ 2 * Real.exp (-(2 * π) * z.im)) := by ring_nf
        _ ≤ 9 * C0 * (2 * (2 * π)⁻¹ ^ 2) := by gcongr
        _ = 9 * C0 * 2 * (2 * π)⁻¹ ^ 2 := by ring
    have h1z : (1 : ℝ) ≤ 1 + z.im := by linarith
    have hnn : 0 ≤ (π / 113218560) * (9 * C0 * 2 * (2 * π)⁻¹ ^ 2) := by positivity
    calc π / 113218560 * (‖z‖ ^ 2 * ‖phi24 w‖)
        ≤ π / 113218560 * (9 * C0 * 2 * (2 * π)⁻¹ ^ 2) := by gcongr
      _ ≤ π / 113218560 * (9 * C0 * 2 * (2 * π)⁻¹ ^ 2) * (1 + z.im) := by nlinarith
  have ht2 : ‖(I / 9434880) * z * (phiM10 w - 60480 * cexp (-2 * π * I * z))‖ ≤
      (1 / 9434880) * (C10 + 9434880) * 3 * (1 + z.im) := by
    rw [norm_mul, norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat]
    have h1 : ‖z‖ ≤ 3 * (1 + z.im) := by linarith
    calc 1 / 9434880 * ‖z‖ * ‖phiM10 w - 60480 * cexp (-2 * π * I * z)‖
        ≤ 1 / 9434880 * (3 * (1 + z.im)) * (C10 + 9434880) := by gcongr
      _ = (1 / 9434880) * (C10 + 9434880) * 3 * (1 + z.im) := by ring
  have ht3 : ‖((1 / (262080 * π) : ℝ) : ℂ) *
      ((psiS24 w - (1 / 12 : ℂ) * phiM12 w) + 5600 * cexp (-2 * π * I * z))‖ ≤
      (1 / (262080 * π)) * CD * (1 + z.im) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1z : (1 : ℝ) ≤ 1 + z.im := by linarith
    have hnn : 0 ≤ (1 / (262080 * π)) * CD := by positivity
    calc 1 / (262080 * π) *
            ‖(psiS24 w - (1 / 12 : ℂ) * phiM12 w) + 5600 * cexp (-2 * π * I * z)‖
        ≤ 1 / (262080 * π) * CD := by gcongr
      _ ≤ 1 / (262080 * π) * CD * (1 + z.im) := by nlinarith
  have htri1 := norm_add_le
    (((π / 113218560 : ℝ) : ℂ) * (z ^ 2 * phi24 w) -
      (I / 9434880) * z * (phiM10 w - 60480 * cexp (-2 * π * I * z)))
    (((1 / (262080 * π) : ℝ) : ℂ) *
      ((psiS24 w - (1 / 12 : ℂ) * phiM12 w) + 5600 * cexp (-2 * π * I * z)))
  have htri2 := norm_sub_le (((π / 113218560 : ℝ) : ℂ) * (z ^ 2 * phi24 w))
    ((I / 9434880) * z * (phiM10 w - 60480 * cexp (-2 * π * I * z)))
  simp only [C]; linarith

private lemma exists_bound_ghatKernel3_24_of_half_le :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, |z.re| ≤ 1 → 1 / 2 ≤ z.im →
      ‖ghatKernel3_24 z‖ ≤ C * (1 + z.im) * Real.exp (2 * π * z.im) := by
  obtain ⟨CR, hCR, hreg⟩ := exists_bound_ghatReg3_24_of_half_le
  let C : ℝ := CR + (1 / 156) * (1 + 10 / (3 * π))
  refine ⟨C, by positivity, fun z hre him => ?_⟩
  have hz_pos : 0 < z.im := by linarith
  have he_ge1 : (1 : ℝ) ≤ Real.exp (2 * π * z.im) := Real.one_le_exp (by positivity)
  have hz_le : ‖z‖ ≤ 1 + z.im := by
    have heq : z = (z.re : ℂ) + (z.im : ℂ) * I := (Complex.re_add_im z).symm
    have htri := norm_add_le (z.re : ℂ) ((z.im : ℂ) * I)
    rw [← heq, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hz_pos.le, Complex.norm_I, mul_one] at htri
    linarith
  have hsing : ‖ghatSing24 z‖ ≤
      (1 / 156) * (1 + 10 / (3 * π)) * (1 + z.im) * Real.exp (2 * π * z.im) := by
    unfold ghatSing24
    rw [norm_mul, norm_mul, norm_div, norm_one, Complex.norm_ofNat, norm_cexp_neg_two_pi_I]
    have hlin : ‖-I * z - 10 / (3 * (π : ℂ))‖ ≤ (1 + 10 / (3 * π)) * (1 + z.im) := by
      have htri := norm_sub_le (-I * z) (10 / (3 * (π : ℂ)))
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_div, Complex.norm_ofNat,
        norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le] at htri
      have h1z : (1 : ℝ) ≤ 1 + z.im := by linarith
      have hpi : 0 ≤ 10 / (3 * π) := by positivity
      nlinarith
    have hnn : 0 ≤ Real.exp (2 * π * z.im) := (Real.exp_pos _).le
    calc 1 / 156 * ‖-I * z - 10 / (3 * (π : ℂ))‖ * Real.exp (2 * π * z.im)
        ≤ 1 / 156 * ((1 + 10 / (3 * π)) * (1 + z.im)) * Real.exp (2 * π * z.im) := by gcongr
      _ = (1 / 156) * (1 + 10 / (3 * π)) * (1 + z.im) * Real.exp (2 * π * z.im) := by ring
  have hsplit : ghatKernel3_24 z = ghatReg3_24 z + ghatSing24 z := by
    unfold ghatReg3_24; ring
  rw [hsplit]
  have htri := norm_add_le (ghatReg3_24 z) (ghatSing24 z)
  have hreg_b := hreg z hre him
  have hreg_e : ‖ghatReg3_24 z‖ ≤ CR * (1 + z.im) * Real.exp (2 * π * z.im) := by
    have hnn : 0 ≤ CR * (1 + z.im) := by positivity
    calc ‖ghatReg3_24 z‖ ≤ CR * (1 + z.im) * 1 := by linarith
      _ ≤ CR * (1 + z.im) * Real.exp (2 * π * z.im) := by gcongr
  simp only [C]; linarith

private lemma ghat_Ioc_bounds :
    ∃ (C0 CI : ℝ), 0 < C0 ∧ 0 < CI ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖aKernel3_24 (I * (t : ℂ))‖ ≤ C0) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖psiSC24 (I * (t : ℂ))‖ ≤ CI) := by
  obtain ⟨C0, hC0, hphi24⟩ := exists_bound_phi24_of_half_le
  obtain ⟨CI, hCI, hpsiI⟩ := exists_bound_psiI24_of_half_le
  refine ⟨C0, CI, hC0, hCI, fun t ht => ?_, fun t ht => ?_⟩
  · have ht0 : 0 < t := ht.1
    have hinv : -1 / (I * (t : ℂ)) = I * ((t⁻¹ : ℝ) : ℂ) := by
      have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
      push_cast; field_simp; simp [Complex.I_sq]
    have hpos : 0 < t⁻¹ := inv_pos.mpr ht0
    unfold aKernel3_24 phi24C
    rw [hinv, ofComplex_eq_mk_of_im_pos (by simpa using hpos), norm_mul, norm_pow]
    have hnt : ‖I * (t : ℂ)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg ht0.le]; exact ht.2
    have hw_half : 1 / 2 ≤ (imPt t⁻¹ hpos).im := by
      have : 1 ≤ t⁻¹ := (one_le_inv₀ ht0).mpr ht.2; simp [imPt]; linarith
    have hb := hphi24 (imPt t⁻¹ hpos) hw_half
    have he2 : Real.exp (-2 * π * (imPt t⁻¹ hpos).im) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      rw [imPt_im]
      have hnn : 0 ≤ 2 * π * t⁻¹ := by positivity
      linarith
    calc ‖I * (t : ℂ)‖ ^ 10 * ‖phi24 (imPt t⁻¹ hpos)‖ ≤ 1 ^ 10 * (C0 * 1) := by
          have : ‖phi24 (imPt t⁻¹ hpos)‖ ≤ C0 * 1 := by nlinarith
          gcongr
      _ = C0 := by ring
  · have ht0 : 0 < t := ht.1
    set z : ℍ := imPt t ht0
    have hEq := psiS24_imPt_eq_pow_ten_mul_psiI24 t ht0
    unfold psiSC24; rw [ofComplex_eq_mk_of_im_pos (by simpa using ht0)]
    change ‖psiS24 z‖ ≤ CI
    rw [hEq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg ht0.le 10)]
    have hw_half : 1 / 2 ≤ (imPt t⁻¹ (inv_pos.mpr ht0)).im := by
      have : 1 ≤ t⁻¹ := (one_le_inv₀ ht0).mpr ht.2; simp [imPt]; linarith
    have hb := hpsiI (imPt t⁻¹ (inv_pos.mpr ht0)) hw_half
    have he2 : Real.exp (-π * (imPt t⁻¹ (inv_pos.mpr ht0)).im) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      rw [imPt_im]
      have hnn : 0 ≤ π * t⁻¹ := by positivity
      linarith
    have ht10 : t ^ 10 ≤ 1 := pow_le_one₀ ht0.le ht.2
    calc t ^ 10 * ‖psiI24 (imPt t⁻¹ (inv_pos.mpr ht0))‖ ≤ 1 * (CI * 1) := by
          have : ‖psiI24 (imPt t⁻¹ (inv_pos.mpr ht0))‖ ≤ CI * 1 := by nlinarith
          gcongr
      _ = CI := by ring

private lemma ghat_contour_at_T (r : ℝ) {T : ℝ} (hT : 1 < T) :
    ((π / 113218560 : ℝ) : ℂ) *
      (I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
              aKernel1_24 (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (r ^ 2 : ℂ))) +
            (∫ α in Set.Ioc (0 : ℝ) (π / 2),
              aKernel2_24 (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (r ^ 2 : ℂ))) -
            2 * (∫ t in Set.Ioc (0 : ℝ) 1,
              (aKernel3_24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))) +
            2 * (∫ t in (1 : ℝ)..T,
              (aKernel4_24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))))) +
    ((1 / (262080 * π) : ℝ) : ℂ) *
      (I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
              psiTC24 (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (r ^ 2 : ℂ))) +
            (∫ α in Set.Ioc (0 : ℝ) (π / 2),
              psiTC24 (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (r ^ 2 : ℂ))) -
            2 * (∫ t in Set.Ioc (0 : ℝ) 1,
              (psiSC24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))) +
            2 * (∫ t in (1 : ℝ)..T,
              (psiIC24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))))) =
    4 * ((Real.sin (π * r ^ 2 / 2) : ℝ) : ℂ) ^ 2 *
      (∫ t in Set.Ioc (0 : ℝ) T,
        ghatKernel3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))) +
    I * (∫ u in (0 : ℝ)..1,
      (ghatKernel3_24 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (r ^ 2 : ℂ)) -
        ghatKernel3_24 ((u : ℂ) - 1 + (T : ℂ) * I)) *
        cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))) := by
  obtain ⟨C0, CI, hC0, hCI, h_a_Ioc, h_b_Ioc⟩ := ghat_Ioc_bounds
  have hIt : Continuous (fun t : ℝ => I * (t : ℂ)) := continuous_const.mul Complex.continuous_ofReal
  have hT0 : 0 < T := zero_lt_one.trans hT
  rw [a24_contour_at_T r hT, b24_contour_at_T r hT]
  have hi_aT : IntegrableOn (fun t : ℝ =>
      aKernel3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ)))
      (Set.Ioc 0 T) volume := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc zero_le_one hT.le]
    refine IntegrableOn.union ?_ ?_
    · have hcont : ContinuousOn (fun t : ℝ =>
          aKernel3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ)))
          (Set.Ioc 0 1) :=
        (aKernel3_24_diff.continuousOn.comp hIt.continuousOn
          (fun t ht => by simpa [upperHalfPlaneSet] using ht.1)).mul
          (Complex.continuous_exp.comp
            ((continuous_const.mul hIt).mul continuous_const)).continuousOn
      refine (integrableOn_const (C := C0) (hs := measure_Ioc_lt_top.ne)).mono'
        (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [norm_mul, Complex.norm_exp]
      have hre : (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ)).re = -π * r ^ 2 * t := by
        have : π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ) = ((-π * r ^ 2 * t : ℝ) : ℂ) := by
          push_cast; ring_nf; simp only [Complex.I_sq]; ring
        rw [this, Complex.ofReal_re]
      rw [hre]
      have he1 : Real.exp (-π * r ^ 2 * t) ≤ 1 := by
        refine Real.exp_le_one_iff.mpr ?_
        have ht0 : 0 < t := ht.1
        have hnn : 0 ≤ π * r ^ 2 * t := by positivity
        linarith
      calc ‖aKernel3_24 (I * (t : ℂ))‖ * Real.exp (-π * r ^ 2 * t)
          ≤ C0 * 1 := mul_le_mul (h_a_Ioc t ht) he1 (Real.exp_pos _).le (by positivity)
        _ = C0 := mul_one C0
    · exact ((aKernel3_24_diff.continuousOn.comp hIt.continuousOn
        (fun t ht => by simpa [upperHalfPlaneSet] using lt_of_lt_of_le zero_lt_one ht.1)).mul
        (Complex.continuous_exp.comp
          ((continuous_const.mul hIt).mul
            continuous_const)).continuousOn).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
  have hi_bT : IntegrableOn (fun t : ℝ =>
      psiSC24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ)))
      (Set.Ioc 0 T) volume := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc zero_le_one hT.le]
    refine IntegrableOn.union ?_ ?_
    · have hcont : ContinuousOn (fun t : ℝ =>
          psiSC24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ)))
          (Set.Ioc 0 1) :=
        (psiSC24_diff.continuousOn.comp hIt.continuousOn
          (fun t ht => by simpa [upperHalfPlaneSet] using ht.1)).mul
          (Complex.continuous_exp.comp
            ((continuous_const.mul hIt).mul continuous_const)).continuousOn
      refine (integrableOn_const (C := CI) (hs := measure_Ioc_lt_top.ne)).mono'
        (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [norm_mul, Complex.norm_exp]
      have hre : (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ)).re = -π * r ^ 2 * t := by
        have : π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ) = ((-π * r ^ 2 * t : ℝ) : ℂ) := by
          push_cast; ring_nf; simp only [Complex.I_sq]; ring
        rw [this, Complex.ofReal_re]
      rw [hre]
      have he1 : Real.exp (-π * r ^ 2 * t) ≤ 1 := by
        refine Real.exp_le_one_iff.mpr ?_
        have ht0 : 0 < t := ht.1
        have hnn : 0 ≤ π * r ^ 2 * t := by positivity
        linarith
      calc ‖psiSC24 (I * (t : ℂ))‖ * Real.exp (-π * r ^ 2 * t)
          ≤ CI * 1 := mul_le_mul (h_b_Ioc t ht) he1 (Real.exp_pos _).le (by positivity)
        _ = CI := mul_one CI
    · exact ((psiSC24_diff.continuousOn.comp hIt.continuousOn
        (fun t ht => by simpa [upperHalfPlaneSet] using lt_of_lt_of_le zero_lt_one ht.1)).mul
        (Complex.continuous_exp.comp
          ((continuous_const.mul hIt).mul
            continuous_const)).continuousOn).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
  have hcomb1 :
      ((π / 113218560 : ℝ) : ℂ) * (∫ t in Set.Ioc (0 : ℝ) T,
        aKernel3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))) +
      ((1 / (262080 * π) : ℝ) : ℂ) * (∫ t in Set.Ioc (0 : ℝ) T,
        psiSC24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))) =
      ∫ t in Set.Ioc (0 : ℝ) T,
        ghatKernel3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ)) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hi_aT.const_mul _) (hi_bT.const_mul _)]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    unfold ghatKernel3_24; ring
  have hi_topA : IntervalIntegrable (fun u : ℝ =>
      (aKernel3_24 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (r ^ 2 : ℂ)) -
        aKernel3_24 ((u : ℂ) - 1 + (T : ℂ) * I)) *
        cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    exact (((aKernel3_24_diff.continuousOn.comp
      (Complex.continuous_ofReal.add continuous_const).continuousOn
      (fun u _ => by simpa [upperHalfPlaneSet] using hT0)).mul continuousOn_const).sub
      (aKernel3_24_diff.continuousOn.comp
        ((Complex.continuous_ofReal.sub continuous_const).add continuous_const).continuousOn
        (fun u _ => by simpa [upperHalfPlaneSet] using hT0))).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.add continuous_const))).continuousOn
  have hi_topB : IntervalIntegrable (fun u : ℝ =>
      (psiSC24 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (r ^ 2 : ℂ)) -
        psiSC24 ((u : ℂ) - 1 + (T : ℂ) * I)) *
        cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    exact (((psiSC24_diff.continuousOn.comp
      (Complex.continuous_ofReal.add continuous_const).continuousOn
      (fun u _ => by simpa [upperHalfPlaneSet] using hT0)).mul continuousOn_const).sub
      (psiSC24_diff.continuousOn.comp
        ((Complex.continuous_ofReal.sub continuous_const).add continuous_const).continuousOn
        (fun u _ => by simpa [upperHalfPlaneSet] using hT0))).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.add continuous_const))).continuousOn
  have hcomb2 :
      ((π / 113218560 : ℝ) : ℂ) * (∫ u in (0 : ℝ)..1,
        (aKernel3_24 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (r ^ 2 : ℂ)) -
          aKernel3_24 ((u : ℂ) - 1 + (T : ℂ) * I)) *
          cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))) +
      ((1 / (262080 * π) : ℝ) : ℂ) * (∫ u in (0 : ℝ)..1,
        (psiSC24 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (r ^ 2 : ℂ)) -
          psiSC24 ((u : ℂ) - 1 + (T : ℂ) * I)) *
          cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))) =
      ∫ u in (0 : ℝ)..1,
        (ghatKernel3_24 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (r ^ 2 : ℂ)) -
          ghatKernel3_24 ((u : ℂ) - 1 + (T : ℂ) * I)) *
          cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hi_topA.const_mul _) (hi_topB.const_mul _)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    unfold ghatKernel3_24; ring
  linear_combination (4 * ((Real.sin (π * r ^ 2 / 2) : ℝ) : ℂ) ^ 2) * hcomb1 + I * hcomb2

private lemma ghat_LHS_tendsto (ξ : E24) :
    Filter.Tendsto (fun T : ℝ =>
      ((π / 113218560 : ℝ) : ℂ) *
        (I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
                aKernel1_24 (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (‖ξ‖ ^ 2 : ℂ))) +
              (∫ α in Set.Ioc (0 : ℝ) (π / 2),
                aKernel2_24 (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (‖ξ‖ ^ 2 : ℂ))) -
              2 * (∫ t in Set.Ioc (0 : ℝ) 1,
                (aKernel3_24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))) +
              2 * (∫ t in (1 : ℝ)..T,
                (aKernel4_24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))))) +
      ((1 / (262080 * π) : ℝ) : ℂ) *
        (I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
                psiTC24 (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (‖ξ‖ ^ 2 : ℂ))) +
              (∫ α in Set.Ioc (0 : ℝ) (π / 2),
                psiTC24 (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (‖ξ‖ ^ 2 : ℂ))) -
              2 * (∫ t in Set.Ioc (0 : ℝ) 1,
                (psiSC24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))) +
              2 * (∫ t in (1 : ℝ)..T,
                (psiIC24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))))))
      Filter.atTop (nhds (((π / 113218560) * a24 ξ + (1 / (262080 * π)) * b24 ξ : ℝ) : ℂ)) := by
  have ha4 := tendsto_intervalIntegral_Ioi_right (1 : ℝ) (integrableOn_aKernel4_24_Ioi ‖ξ‖)
  have hb4 := tendsto_intervalIntegral_Ioi_right (1 : ℝ) (integrableOn_psiIC24_Ioi ‖ξ‖)
  have h1 : Filter.Tendsto (fun T : ℝ =>
      I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
              aKernel1_24 (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (‖ξ‖ ^ 2 : ℂ))) +
           (∫ α in Set.Ioc (0 : ℝ) (π / 2),
              aKernel2_24 (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (‖ξ‖ ^ 2 : ℂ))) -
           2 * (∫ t in Set.Ioc (0 : ℝ) 1,
              (aKernel3_24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))) +
           2 * (∫ t in (1 : ℝ)..T,
              (aKernel4_24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ)))))
      Filter.atTop (nhds (a24 ξ : ℂ)) := by
    rw [a24_apply ξ]; exact (tendsto_const_nhds.add (ha4.const_mul 2)).const_mul I
  have h2 : Filter.Tendsto (fun T : ℝ =>
      I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
              psiTC24 (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (‖ξ‖ ^ 2 : ℂ))) +
           (∫ α in Set.Ioc (0 : ℝ) (π / 2),
              psiTC24 (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (‖ξ‖ ^ 2 : ℂ))) -
           2 * (∫ t in Set.Ioc (0 : ℝ) 1,
              (psiSC24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))) +
           2 * (∫ t in (1 : ℝ)..T,
              (psiIC24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ)))))
      Filter.atTop (nhds (b24 ξ : ℂ)) := by
    rw [b24_apply ξ]; exact (tendsto_const_nhds.add (hb4.const_mul 2)).const_mul I
  have hcomb := (h1.const_mul ((π / 113218560 : ℝ) : ℂ)).add
    (h2.const_mul ((1 / (262080 * π) : ℝ) : ℂ))
  convert hcomb using 1
  push_cast; rfl

private lemma ghatKernel3_24_imPt_re (r t : ℝ) (ht : 0 < t) :
    (ghatKernel3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))).re =
      B24 t ht * Real.exp (-π * r ^ 2 * t) := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hinv_pos : 0 < t⁻¹ := inv_pos.mpr ht
  have hinv : -1 / (I * (t : ℂ)) = I * ((t⁻¹ : ℝ) : ℂ) := by
    push_cast; field_simp; simp [Complex.I_sq]
  have hexp : cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ)) =
      ((Real.exp (-π * r ^ 2 * t) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring_nf; simp only [Complex.I_sq]; ring
  have hpow10 : (I * (t : ℂ)) ^ 10 = ((-(t ^ 10) : ℝ) : ℂ) := by
    push_cast; rw [mul_pow, cI_pow_ten]; ring
  unfold ghatKernel3_24 aKernel3_24 phi24C psiSC24 B24
  rw [hinv, hpow10, hexp, ofComplex_eq_mk_of_im_pos (by simpa using hinv_pos),
    ofComplex_eq_mk_of_im_pos (by simpa using ht),
    mul_comm _ (((Real.exp (-π * r ^ 2 * t) : ℝ) : ℂ)),
    Complex.re_ofReal_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul]
  simp only [imPt]
  ring

private lemma ghatSing24_imPt_eq (t : ℝ) :
    ghatSing24 (I * (t : ℂ)) =
      (((1 / 156 : ℝ) * (t - 10 / (3 * π)) * Real.exp (2 * π * t) : ℝ) : ℂ) := by
  unfold ghatSing24
  have h1 : -I * (I * (t : ℂ)) = (t : ℂ) := by ring_nf; simp [Complex.I_sq]
  have h2 : -2 * (π : ℂ) * I * (I * (t : ℂ)) = ((2 * π * t : ℝ) : ℂ) := by
    push_cast; ring_nf; simp [Complex.I_sq]
  rw [h1, h2, ← Complex.ofReal_exp]
  push_cast; ring

/-! #### Case 2: `ĝ₂₄(ξ) ≥ 0` for `‖ξ‖ > √2` (direct Laplace integral with `B24 ≥ 0`) -/

private lemma fourier_magicFunction24_re_nonneg_of_sqrt_two_lt {ξ : E24}
    (hξ : Real.sqrt 2 < ‖ξ‖) :
    0 ≤ (𝓕 (fun x : E24 => (magicFunction24 x : ℂ)) ξ).re := by
  have hx2 : 2 < ‖ξ‖ ^ 2 := by
    have h1 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have h2 : Real.sqrt 2 ^ 2 < ‖ξ‖ ^ 2 := by gcongr
    linarith
  have hgap : 0 < π * (‖ξ‖ ^ 2 - 2) := mul_pos Real.pi_pos (by linarith)
  obtain ⟨C0, CI, hC0, hCI, h_a_Ioc, h_b_Ioc⟩ := ghat_Ioc_bounds
  obtain ⟨CK, hCK, hghat⟩ := exists_bound_ghatKernel3_24_of_half_le
  have hIt : Continuous (fun t : ℝ => I * (t : ℂ)) := continuous_const.mul Complex.continuous_ofReal
  have hghat_diff : DifferentiableOn ℂ ghatKernel3_24 upperHalfPlaneSet :=
    ((differentiableOn_const _).mul aKernel3_24_diff).add
      ((differentiableOn_const _).mul psiSC24_diff)
  have hint_g : IntegrableOn (fun t : ℝ =>
      ghatKernel3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ)))
      (Set.Ioi 0) volume := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    refine IntegrableOn.union ?_ ?_
    · have hcont : ContinuousOn (fun t : ℝ =>
          ghatKernel3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ)))
          (Set.Ioc 0 1) :=
        (hghat_diff.continuousOn.comp hIt.continuousOn
          (fun t ht => by simpa [upperHalfPlaneSet] using ht.1)).mul
          (Complex.continuous_exp.comp
            ((continuous_const.mul hIt).mul continuous_const)).continuousOn
      refine (integrableOn_const (C := (π / 113218560) * C0 + (1 / (262080 * π)) * CI)
        (hs := measure_Ioc_lt_top.ne)).mono' (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [norm_mul, Complex.norm_exp]
      have hre : (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ)).re = -π * ‖ξ‖ ^ 2 * t := by
        have : π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ) = ((-π * ‖ξ‖ ^ 2 * t : ℝ) : ℂ) := by
          push_cast; ring_nf; simp only [Complex.I_sq]; ring
        rw [this, Complex.ofReal_re]
      rw [hre]
      have he1 : Real.exp (-π * ‖ξ‖ ^ 2 * t) ≤ 1 := by
        refine Real.exp_le_one_iff.mpr ?_
        have ht0 : 0 < t := ht.1
        have hnn : 0 ≤ π * ‖ξ‖ ^ 2 * t := by positivity
        linarith
      have htri : ‖ghatKernel3_24 (I * (t : ℂ))‖ ≤
          (π / 113218560) * C0 + (1 / (262080 * π)) * CI := by
        unfold ghatKernel3_24
        have h1 := norm_add_le (((π / 113218560 : ℝ) : ℂ) * aKernel3_24 (I * (t : ℂ)))
          (((1 / (262080 * π) : ℝ) : ℂ) * psiSC24 (I * (t : ℂ)))
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h1
        have hpa : 0 ≤ π / 113218560 := by positivity
        have hpb : 0 ≤ 1 / (262080 * π) := by positivity
        have ha := h_a_Ioc t ht
        have hb := h_b_Ioc t ht
        nlinarith
      calc ‖ghatKernel3_24 (I * (t : ℂ))‖ * Real.exp (-π * ‖ξ‖ ^ 2 * t)
          ≤ ((π / 113218560) * C0 + (1 / (262080 * π)) * CI) * 1 := by gcongr
        _ = (π / 113218560) * C0 + (1 / (262080 * π)) * CI := mul_one _
    · have hcont : ContinuousOn (fun t : ℝ =>
          ghatKernel3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ)))
          (Set.Ioi 1) :=
        (hghat_diff.continuousOn.comp hIt.continuousOn
          (fun t ht => by simpa [upperHalfPlaneSet] using zero_lt_one.trans ht)).mul
          (Complex.continuous_exp.comp
            ((continuous_const.mul hIt).mul continuous_const)).continuousOn
      let M : ℝ := 2 * CK * (π * (‖ξ‖ ^ 2 - 2) / 2)⁻¹
      refine ((integrableOn_exp_mul_Ioi (a := -(π * (‖ξ‖ ^ 2 - 2) / 2))
        (by linarith) 1).const_mul M).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : 1 < t := ht
      have ht0 : 0 < t := zero_lt_one.trans ht1
      rw [norm_mul, Complex.norm_exp]
      have hre : (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ)).re = -π * ‖ξ‖ ^ 2 * t := by
        have : π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ) = ((-π * ‖ξ‖ ^ 2 * t : ℝ) : ℂ) := by
          push_cast; ring_nf; simp only [Complex.I_sq]; ring
        rw [this, Complex.ofReal_re]
      rw [hre]
      have hb := hghat (I * (t : ℂ)) (by simp) (by simp; linarith)
      simp only [Complex.I_mul_im, Complex.ofReal_re] at hb
      have hpe := pow_mul_exp_neg_le 1 (half_pos hgap) ht0.le
      simp only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul] at hpe
      have hsplit : Real.exp (2 * π * t) * Real.exp (-π * ‖ξ‖ ^ 2 * t) =
          Real.exp (-(π * (‖ξ‖ ^ 2 - 2) / 2) * t) *
            Real.exp (-(π * (‖ξ‖ ^ 2 - 2) / 2) * t) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have h1t : 1 + t ≤ 2 * t := by linarith
      calc ‖ghatKernel3_24 (I * (t : ℂ))‖ * Real.exp (-π * ‖ξ‖ ^ 2 * t)
          ≤ (CK * (2 * t) * Real.exp (2 * π * t)) * Real.exp (-π * ‖ξ‖ ^ 2 * t) := by
            have hb' : ‖ghatKernel3_24 (I * (t : ℂ))‖ ≤
                CK * (2 * t) * Real.exp (2 * π * t) := hb.trans (by gcongr)
            gcongr
        _ = 2 * CK * (t * (Real.exp (2 * π * t) * Real.exp (-π * ‖ξ‖ ^ 2 * t))) := by ring
        _ = 2 * CK * (t * Real.exp (-(π * (‖ξ‖ ^ 2 - 2) / 2) * t)) *
              Real.exp (-(π * (‖ξ‖ ^ 2 - 2) / 2) * t) := by rw [hsplit]; ring
        _ ≤ 2 * CK * (π * (‖ξ‖ ^ 2 - 2) / 2)⁻¹ *
              Real.exp (-(π * (‖ξ‖ ^ 2 - 2) / 2) * t) := by gcongr
        _ = M * Real.exp (-(π * (‖ξ‖ ^ 2 - 2) / 2) * t) := rfl
  have htop_lim : Filter.Tendsto (fun T : ℝ =>
      I * (∫ u in (0 : ℝ)..1,
        (ghatKernel3_24 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖ξ‖ ^ 2 : ℂ)) -
          ghatKernel3_24 ((u : ℂ) - 1 + (T : ℂ) * I)) *
          cexp (π * I * (‖ξ‖ ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))))
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let M : ℝ := 4 * CK * (π * (‖ξ‖ ^ 2 - 2) / 2)⁻¹
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_const_mul_exp_neg_atTop (C := M) (half_pos hgap))
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with T hT
    have hT0 : 0 < T := zero_lt_one.trans hT
    rw [norm_mul, Complex.norm_I, one_mul]
    have hbound : ‖∫ u in (0 : ℝ)..1,
        (ghatKernel3_24 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖ξ‖ ^ 2 : ℂ)) -
          ghatKernel3_24 ((u : ℂ) - 1 + (T : ℂ) * I)) *
          cexp (π * I * (‖ξ‖ ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))‖ ≤
        (M * Real.exp (-(π * (‖ξ‖ ^ 2 - 2) / 2) * T)) * |(1 : ℝ) - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
      rw [Set.uIoc_of_le zero_le_one] at hu
      rw [norm_mul, Complex.norm_exp]
      have hre : (π * I * (‖ξ‖ ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I)).re = -π * ‖ξ‖ ^ 2 * T := by
        have : π * I * (‖ξ‖ ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I) =
            ((π * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (-(T : ℂ) + (u : ℂ) * I) := by
          push_cast; ring_nf; simp only [Complex.I_sq]; ring
        rw [this, Complex.re_ofReal_mul, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
          Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im]
        ring
      rw [hre]
      have hE : ‖cexp (-π * I * (‖ξ‖ ^ 2 : ℂ))‖ = 1 := by
        rw [show -π * I * (‖ξ‖ ^ 2 : ℂ) = ((-(π * ‖ξ‖ ^ 2) : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      have hb1 := hghat ((u : ℂ) + (T : ℂ) * I)
        (by simp [abs_of_pos hu.1, hu.2]) (by simp; linarith)
      have hb2 := hghat ((u : ℂ) - 1 + (T : ℂ) * I)
        (by simp [abs_of_nonpos (show u - 1 ≤ 0 by linarith [hu.2])]; linarith [hu.1])
        (by simp; linarith)
      simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.one_im,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_zero, mul_one,
        add_zero, sub_zero, zero_add] at hb1 hb2
      have htri := norm_sub_le
        (ghatKernel3_24 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖ξ‖ ^ 2 : ℂ)))
        (ghatKernel3_24 ((u : ℂ) - 1 + (T : ℂ) * I))
      rw [norm_mul, hE, mul_one] at htri
      have hpe := pow_mul_exp_neg_le 1 (half_pos hgap) hT0.le
      simp only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul] at hpe
      have hsplit : Real.exp (2 * π * T) * Real.exp (-π * ‖ξ‖ ^ 2 * T) =
          Real.exp (-(π * (‖ξ‖ ^ 2 - 2) / 2) * T) *
            Real.exp (-(π * (‖ξ‖ ^ 2 - 2) / 2) * T) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hle : ‖ghatKernel3_24 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖ξ‖ ^ 2 : ℂ)) -
          ghatKernel3_24 ((u : ℂ) - 1 + (T : ℂ) * I)‖ ≤
          4 * CK * T * Real.exp (2 * π * T) := by
        have h1T : 1 + T ≤ 2 * T := by linarith
        have hsum : CK * (1 + T) * Real.exp (2 * π * T) +
            CK * (1 + T) * Real.exp (2 * π * T) ≤
            4 * CK * T * Real.exp (2 * π * T) := by
          have hp : 0 ≤ CK * Real.exp (2 * π * T) := by positivity
          nlinarith
        linarith
      calc ‖ghatKernel3_24 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖ξ‖ ^ 2 : ℂ)) -
              ghatKernel3_24 ((u : ℂ) - 1 + (T : ℂ) * I)‖ * Real.exp (-π * ‖ξ‖ ^ 2 * T)
          ≤ (4 * CK * T * Real.exp (2 * π * T)) * Real.exp (-π * ‖ξ‖ ^ 2 * T) := by gcongr
        _ = 4 * CK * (T * Real.exp (-(π * (‖ξ‖ ^ 2 - 2) / 2) * T)) *
              Real.exp (-(π * (‖ξ‖ ^ 2 - 2) / 2) * T) := by
            rw [mul_assoc (4 * CK * T), hsplit]; ring
        _ ≤ 4 * CK * (π * (‖ξ‖ ^ 2 - 2) / 2)⁻¹ *
              Real.exp (-(π * (‖ξ‖ ^ 2 - 2) / 2) * T) := by gcongr
        _ = M * Real.exp (-(π * (‖ξ‖ ^ 2 - 2) / 2) * T) := rfl
    simpa using hbound
  have hIoc_lim : Filter.Tendsto (fun T : ℝ =>
      ∫ t in Set.Ioc (0 : ℝ) T,
        ghatKernel3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ)))
      Filter.atTop (nhds (∫ t in Set.Ioi (0 : ℝ),
        ghatKernel3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ)))) := by
    have h := tendsto_intervalIntegral_Ioi_right (0 : ℝ) hint_g
    refine h.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    exact intervalIntegral.integral_of_le hT.le
  have hRHS := (hIoc_lim.const_mul (4 * ((Real.sin (π * ‖ξ‖ ^ 2 / 2) : ℝ) : ℂ) ^ 2)).add htop_lim
  have hEv : (fun T : ℝ =>
      ((π / 113218560 : ℝ) : ℂ) *
        (I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
                aKernel1_24 (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (‖ξ‖ ^ 2 : ℂ))) +
              (∫ α in Set.Ioc (0 : ℝ) (π / 2),
                aKernel2_24 (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (‖ξ‖ ^ 2 : ℂ))) -
              2 * (∫ t in Set.Ioc (0 : ℝ) 1,
                (aKernel3_24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))) +
              2 * (∫ t in (1 : ℝ)..T,
                (aKernel4_24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))))) +
      ((1 / (262080 * π) : ℝ) : ℂ) *
        (I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
                psiTC24 (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (‖ξ‖ ^ 2 : ℂ))) +
              (∫ α in Set.Ioc (0 : ℝ) (π / 2),
                psiTC24 (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (‖ξ‖ ^ 2 : ℂ))) -
              2 * (∫ t in Set.Ioc (0 : ℝ) 1,
                (psiSC24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))) +
              2 * (∫ t in (1 : ℝ)..T,
                (psiIC24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ)))))) =ᶠ[
      Filter.atTop]
      (fun T : ℝ =>
        4 * ((Real.sin (π * ‖ξ‖ ^ 2 / 2) : ℝ) : ℂ) ^ 2 *
          (∫ t in Set.Ioc (0 : ℝ) T,
            ghatKernel3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))) +
        I * (∫ u in (0 : ℝ)..1,
          (ghatKernel3_24 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖ξ‖ ^ 2 : ℂ)) -
            ghatKernel3_24 ((u : ℂ) - 1 + (T : ℂ) * I)) *
            cexp (π * I * (‖ξ‖ ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I)))) := by
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with T hT
    exact ghat_contour_at_T ‖ξ‖ hT
  have hC_eq := tendsto_nhds_unique (ghat_LHS_tendsto ξ) (hRHS.congr' hEv.symm)
  rw [add_zero] at hC_eq
  rw [fourier_magicFunction24]
  have hre_eq := congrArg Complex.re hC_eq
  have hfac_re : (4 * ((Real.sin (π * ‖ξ‖ ^ 2 / 2) : ℝ) : ℂ) ^ 2 *
      ∫ t in Set.Ioi (0 : ℝ),
        ghatKernel3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))).re =
      4 * Real.sin (π * ‖ξ‖ ^ 2 / 2) ^ 2 *
        (∫ t in Set.Ioi (0 : ℝ),
          ghatKernel3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))).re := by
    have : (4 * ((Real.sin (π * ‖ξ‖ ^ 2 / 2) : ℝ) : ℂ) ^ 2) =
        ((4 * Real.sin (π * ‖ξ‖ ^ 2 / 2) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul]
  rw [hfac_re] at hre_eq
  have hcomm := Complex.reCLM.integral_comp_comm hint_g
  change (∫ t in Set.Ioi (0 : ℝ),
      (ghatKernel3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))).re) =
      (∫ t in Set.Ioi (0 : ℝ),
        ghatKernel3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))).re at hcomm
  rw [hre_eq, ← hcomm]
  refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) => ?_)
  rw [ghatKernel3_24_imPt_re ‖ξ‖ t ht]
  exact mul_nonneg (B24_imPt_nonneg t ht) (Real.exp_pos _).le

/-! #### Case 3: `ĝ₂₄(ξ) ≥ 0` for `0 < ‖ξ‖ < √2` (exact pole-antiderivative `T`-cancellation) -/

private def ghatAntideriv (r : ℝ) (z : ℂ) : ℂ :=
  let ω : ℂ := π * I * ((r ^ 2 - 2 : ℝ) : ℂ)
  (1 / 156 : ℂ) * (((-I * z - 10 / (3 * (π : ℂ))) / ω) + I / ω ^ 2) * cexp (ω * z)

private lemma hasDerivAt_ghatAntideriv {r : ℝ} (hr : r ^ 2 ≠ 2) (z : ℂ) :
    HasDerivAt (ghatAntideriv r) (ghatSing24 z * cexp (π * I * (r ^ 2 : ℂ) * z)) z := by
  set ω : ℂ := π * I * ((r ^ 2 - 2 : ℝ) : ℂ)
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hr2 : ((r ^ 2 - 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hr)
  have hω : ω ≠ 0 := mul_ne_zero (mul_ne_zero hpi Complex.I_ne_zero) hr2
  have hlin : HasDerivAt (fun w : ℂ =>
      (1 / 156 : ℂ) * (((-I * w - 10 / (3 * (π : ℂ))) / ω) + I / ω ^ 2))
      ((1 / 156 : ℂ) * (-I / ω)) z := by
    have h1 : HasDerivAt (fun w : ℂ => -I * w - 10 / (3 * (π : ℂ))) (-I) z := by
      simpa using ((hasDerivAt_id z).const_mul (-I)).sub_const (10 / (3 * (π : ℂ)))
    have h2 := ((h1.div_const ω).add_const (I / ω ^ 2)).const_mul (1 / 156 : ℂ)
    exact h2
  have hexp : HasDerivAt (fun w : ℂ => cexp (ω * w)) (cexp (ω * z) * ω) z := by
    have h1 : HasDerivAt (fun w : ℂ => ω * w) ω z := by
      simpa using (hasDerivAt_id z).const_mul ω
    exact h1.cexp
  have hprod := hlin.mul hexp
  change HasDerivAt (fun w : ℂ =>
    (1 / 156 : ℂ) * (((-I * w - 10 / (3 * (π : ℂ))) / ω) + I / ω ^ 2) * cexp (ω * w)) _ z
  convert hprod using 1
  unfold ghatSing24
  have hexp_eq : cexp (ω * z) = cexp (-2 * π * I * z) * cexp (π * I * (r ^ 2 : ℂ) * z) := by
    rw [← Complex.exp_add]; congr 1; simp only [ω]; push_cast; ring
  rw [hexp_eq]
  field_simp
  ring

private lemma ghatAntideriv_shift (r : ℝ) (z : ℂ) :
    cexp (-π * I * (r ^ 2 : ℂ)) * ghatAntideriv r (z + 1) +
      cexp (π * I * (r ^ 2 : ℂ)) * ghatAntideriv r (z - 1) =
    2 * ghatAntideriv r z := by
  set ω : ℂ := π * I * ((r ^ 2 - 2 : ℝ) : ℂ)
  have he_p : cexp (-π * I * (r ^ 2 : ℂ)) * cexp (ω * (z + 1)) = cexp (ω * z) := by
    rw [← Complex.exp_add]
    have harg : -π * I * (r ^ 2 : ℂ) + ω * (z + 1) = -(2 * π * I) + ω * z := by
      simp only [ω]; push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, one_mul]
  have he_m : cexp (π * I * (r ^ 2 : ℂ)) * cexp (ω * (z - 1)) = cexp (ω * z) := by
    rw [← Complex.exp_add]
    have harg : π * I * (r ^ 2 : ℂ) + ω * (z - 1) = 2 * π * I + ω * z := by
      simp only [ω]; push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
  unfold ghatAntideriv
  change cexp (-π * I * (r ^ 2 : ℂ)) *
      ((1 / 156 : ℂ) * (((-I * (z + 1) - 10 / (3 * (π : ℂ))) / ω) + I / ω ^ 2) *
        cexp (ω * (z + 1))) +
    cexp (π * I * (r ^ 2 : ℂ)) *
      ((1 / 156 : ℂ) * (((-I * (z - 1) - 10 / (3 * (π : ℂ))) / ω) + I / ω ^ 2) *
        cexp (ω * (z - 1))) =
    2 * ((1 / 156 : ℂ) * (((-I * z - 10 / (3 * (π : ℂ))) / ω) + I / ω ^ 2) * cexp (ω * z))
  calc _ = (1 / 156 : ℂ) * (((-I * (z + 1) - 10 / (3 * (π : ℂ))) / ω) + I / ω ^ 2) *
              (cexp (-π * I * (r ^ 2 : ℂ)) * cexp (ω * (z + 1))) +
            (1 / 156 : ℂ) * (((-I * (z - 1) - 10 / (3 * (π : ℂ))) / ω) + I / ω ^ 2) *
              (cexp (π * I * (r ^ 2 : ℂ)) * cexp (ω * (z - 1))) := by ring
    _ = (1 / 156 : ℂ) * (((-I * (z + 1) - 10 / (3 * (π : ℂ))) / ω) + I / ω ^ 2) * cexp (ω * z) +
        (1 / 156 : ℂ) * (((-I * (z - 1) - 10 / (3 * (π : ℂ))) / ω) + I / ω ^ 2) * cexp (ω * z) := by
          rw [he_p, he_m]
    _ = 2 * ((1 / 156 : ℂ) * (((-I * z - 10 / (3 * (π : ℂ))) / ω) + I / ω ^ 2) *
          cexp (ω * z)) := by ring

private lemma ghatSing24_contour_cancel {r T : ℝ} (hr : r ^ 2 ≠ 2) (hT : 1 < T) :
    4 * ((Real.sin (π * r ^ 2 / 2) : ℝ) : ℂ) ^ 2 *
      (∫ t in Set.Ioc (1 : ℝ) T,
        ghatSing24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))) +
    I * (∫ u in (0 : ℝ)..1,
      (ghatSing24 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (r ^ 2 : ℂ)) -
        ghatSing24 ((u : ℂ) - 1 + (T : ℂ) * I)) *
        cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))) =
    4 * ((Real.sin (π * r ^ 2 / 2) : ℝ) : ℂ) ^ 2 * (I * ghatAntideriv r I) := by
  let H : ℂ → ℂ := ghatAntideriv r
  let f : ℂ → ℂ := fun z => ghatSing24 z * cexp (π * I * (r ^ 2 : ℂ) * z)
  let Em1 : ℂ := cexp (-π * I * (r ^ 2 : ℂ))
  let E1 : ℂ := cexp (π * I * (r ^ 2 : ℂ))
  have hf_cont : Continuous f := by
    unfold f ghatSing24; fun_prop
  have hvert : ∫ t in (1 : ℝ)..T, f (I * (t : ℂ)) * I = H (I * (T : ℂ)) - H I := by
    have h1 : H (I * ((1 : ℝ) : ℂ)) = H I := by simp
    rw [← h1]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => H (I * (t : ℂ)))
      (fun t _ => ?_) (((hf_cont.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        continuous_const).intervalIntegrable 1 T)
    have hlin : HasDerivAt (fun u : ℝ => I * (u : ℂ)) I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul I
    exact ((hasDerivAt_ghatAntideriv hr (I * (t : ℂ))).scomp t hlin).congr_deriv
      (by rw [smul_eq_mul, mul_comm])
  have hvert' : I * (∫ t in Set.Ioc (1 : ℝ) T,
      ghatSing24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))) =
      H (I * (T : ℂ)) - H I := by
    rw [← intervalIntegral.integral_of_le hT.le, ← intervalIntegral.integral_const_mul, ← hvert]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [f]
    have harg : π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ) = π * I * (r ^ 2 : ℂ) * (I * (t : ℂ)) := by
      ring
    rw [harg]; ring
  have hhoriz : ∀ (a b : ℝ),
      ∫ u in a..b, f ((u : ℂ) + (T : ℂ) * I) =
        H ((b : ℂ) + (T : ℂ) * I) - H ((a : ℂ) + (T : ℂ) * I) := by
    intro a b
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ => H ((u : ℂ) + (T : ℂ) * I)) (fun u _ => ?_)
      ((hf_cont.comp (Complex.continuous_ofReal.add continuous_const)).intervalIntegrable a b)
    have hlin : HasDerivAt (fun x : ℝ => (x : ℂ) + (T : ℂ) * I) 1 u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).add_const ((T : ℂ) * I)
    have h0 := (hasDerivAt_ghatAntideriv hr ((u : ℂ) + (T : ℂ) * I)).scomp u hlin
    rw [one_smul] at h0
    exact h0
  have htop1 : ∫ u in (0 : ℝ)..1, f ((u : ℂ) + (T : ℂ) * I) =
      H (I * (T : ℂ) + 1) - H (I * (T : ℂ)) := by
    simpa [add_comm, mul_comm] using hhoriz 0 1
  have htop2 : ∫ u in (0 : ℝ)..1, f ((u : ℂ) - 1 + (T : ℂ) * I) =
      H (I * (T : ℂ)) - H (I * (T : ℂ) - 1) := by
    have h := hhoriz (-1) 0
    have hsh := intervalIntegral.integral_comp_sub_right
      (f := fun u : ℝ => f ((u : ℂ) + (T : ℂ) * I)) (a := (0 : ℝ)) (b := 1) (d := 1)
    simp only [sub_self, zero_sub] at hsh
    rw [← hsh] at h
    convert h using 1
    · refine intervalIntegral.integral_congr fun u _ => ?_
      simp [sub_add_eq_add_sub]
    · simp only [Complex.ofReal_zero, zero_add, Complex.ofReal_neg, Complex.ofReal_one]
      congr 1 <;> ring_nf
  have htop : ∫ u in (0 : ℝ)..1,
      (ghatSing24 ((u : ℂ) + (T : ℂ) * I) * Em1 - ghatSing24 ((u : ℂ) - 1 + (T : ℂ) * I)) *
        cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I)) =
      -(Em1 + E1 - 2) * H (I * (T : ℂ)) := by
    have hsplit : ∀ u : ℝ,
        (ghatSing24 ((u : ℂ) + (T : ℂ) * I) * Em1 - ghatSing24 ((u : ℂ) - 1 + (T : ℂ) * I)) *
          cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I)) =
        Em1 * f ((u : ℂ) + (T : ℂ) * I) - E1 * f ((u : ℂ) - 1 + (T : ℂ) * I) := by
      intro u
      simp only [f, Em1, E1]
      have hE1 : cexp (π * I * (r ^ 2 : ℂ)) *
          cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) - 1 + (T : ℂ) * I)) =
          cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I)) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [mul_left_comm (cexp (π * I * (r ^ 2 : ℂ))), hE1]; ring
    simp_rw [hsplit]
    have hi1 : IntervalIntegrable (fun u : ℝ => Em1 * f ((u : ℂ) + (T : ℂ) * I)) volume 0 1 :=
      (continuous_const.mul (hf_cont.comp
        (Complex.continuous_ofReal.add continuous_const))).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun u : ℝ => E1 * f ((u : ℂ) - 1 + (T : ℂ) * I)) volume 0 1 :=
      (continuous_const.mul (hf_cont.comp
        ((Complex.continuous_ofReal.sub continuous_const).add continuous_const))).intervalIntegrable
        0 1
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, htop1, htop2]
    have hsh := ghatAntideriv_shift r (I * (T : ℂ))
    change Em1 * H (I * (T : ℂ) + 1) + E1 * H (I * (T : ℂ) - 1) = 2 * H (I * (T : ℂ)) at hsh
    linear_combination hsh
  have hE_sum : Em1 + E1 - 2 = -4 * ((Real.sin (π * r ^ 2 / 2) : ℝ) : ℂ) ^ 2 :=
    cexp_pi_I_sub_two r
  have h4sin : 4 * ((Real.sin (π * r ^ 2 / 2) : ℝ) : ℂ) ^ 2 *
      (∫ t in Set.Ioc (1 : ℝ) T,
        ghatSing24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))) =
      (Em1 + E1 - 2) * I * (H (I * (T : ℂ)) - H I) := by
    rw [← hvert', hE_sum]
    calc 4 * ((Real.sin (π * r ^ 2 / 2) : ℝ) : ℂ) ^ 2 *
            (∫ t in Set.Ioc (1 : ℝ) T,
              ghatSing24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ)))
        = -4 * ((Real.sin (π * r ^ 2 / 2) : ℝ) : ℂ) ^ 2 * (I * I) *
            (∫ t in Set.Ioc (1 : ℝ) T,
              ghatSing24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))) := by
          rw [Complex.I_mul_I]; ring
      _ = -4 * ((Real.sin (π * r ^ 2 / 2) : ℝ) : ℂ) ^ 2 * I *
            (I * ∫ t in Set.Ioc (1 : ℝ) T,
              ghatSing24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))) := by ring
  change 4 * ((Real.sin (π * r ^ 2 / 2) : ℝ) : ℂ) ^ 2 *
      (∫ t in Set.Ioc (1 : ℝ) T,
        ghatSing24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))) +
    I * (∫ u in (0 : ℝ)..1,
      (ghatSing24 ((u : ℂ) + (T : ℂ) * I) * Em1 - ghatSing24 ((u : ℂ) - 1 + (T : ℂ) * I)) *
        cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))) =
    4 * ((Real.sin (π * r ^ 2 / 2) : ℝ) : ℂ) ^ 2 * (I * H I)
  rw [h4sin, htop, hE_sum]
  ring

private lemma ghatAntideriv_I_nonneg {r : ℝ} (hr : r ^ 2 < 2) :
    0 ≤ (I * ghatAntideriv r I).re := by
  have hδ : 0 < 2 - r ^ 2 := by linarith
  have hpi_hi : π < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have h10 : 0 < 10 - 3 * π := by linarith
  have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hδ_ne : ((2 - r ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  set ω : ℂ := π * I * ((r ^ 2 - 2 : ℝ) : ℂ)
  have hω_eq : ω = -(((π * (2 - r ^ 2) : ℝ) : ℂ) * I) := by
    simp only [ω]; push_cast; ring
  have hω_ne : ω ≠ 0 := by
    rw [hω_eq]; exact neg_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
      Complex.I_ne_zero)
  have hexp : cexp (ω * I) = ((Real.exp (π * (2 - r ^ 2)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1
    rw [hω_eq]; push_cast; ring_nf; simp only [Complex.I_sq]; ring
  have hval : I * ghatAntideriv r I =
      (((1 / 156 : ℝ) * ((10 - 3 * π) / (3 * π ^ 2 * (2 - r ^ 2)) +
        1 / (π * (2 - r ^ 2)) ^ 2) * Real.exp (π * (2 - r ^ 2)) : ℝ) : ℂ) := by
    unfold ghatAntideriv
    change I * ((1 / 156 : ℂ) * (((-I * I - 10 / (3 * (π : ℂ))) / ω) + I / ω ^ 2) *
      cexp (ω * I)) = _
    rw [hexp, hω_eq]
    push_cast
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [hval, Complex.ofReal_re]
  positivity

private lemma fourier_magicFunction24_re_nonneg_of_lt_sqrt_two {ξ : E24}
    (hξ0 : ξ ≠ 0) (hξ : ‖ξ‖ < Real.sqrt 2) :
    0 ≤ (𝓕 (fun x : E24 => (magicFunction24 x : ℂ)) ξ).re := by
  have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
  have hc_pos : 0 < π * ‖ξ‖ ^ 2 := by positivity
  have hx2 : ‖ξ‖ ^ 2 < 2 := by
    have h1 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have h2 : ‖ξ‖ ^ 2 < Real.sqrt 2 ^ 2 := by gcongr
    linarith
  have hr_ne : ‖ξ‖ ^ 2 ≠ 2 := hx2.ne
  obtain ⟨C0, CI, hC0, hCI, h_a_Ioc, h_b_Ioc⟩ := ghat_Ioc_bounds
  obtain ⟨CR, hCR, hreg⟩ := exists_bound_ghatReg3_24_of_half_le
  have hIt : Continuous (fun t : ℝ => I * (t : ℂ)) := continuous_const.mul Complex.continuous_ofReal
  have hghat_diff : DifferentiableOn ℂ ghatKernel3_24 upperHalfPlaneSet :=
    ((differentiableOn_const _).mul aKernel3_24_diff).add
      ((differentiableOn_const _).mul psiSC24_diff)
  have hsing_cont : Continuous ghatSing24 := by unfold ghatSing24; fun_prop
  have hreg_cont : ContinuousOn ghatReg3_24 upperHalfPlaneSet :=
    hghat_diff.continuousOn.sub hsing_cont.continuousOn
  have hint_Ioc : IntegrableOn (fun t : ℝ =>
      ghatKernel3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ)))
      (Set.Ioc 0 1) volume := by
    have hcont : ContinuousOn (fun t : ℝ =>
        ghatKernel3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ)))
        (Set.Ioc 0 1) :=
      (hghat_diff.continuousOn.comp hIt.continuousOn
        (fun t ht => by simpa [upperHalfPlaneSet] using ht.1)).mul
        (Complex.continuous_exp.comp
          ((continuous_const.mul hIt).mul continuous_const)).continuousOn
    refine (integrableOn_const (C := (π / 113218560) * C0 + (1 / (262080 * π)) * CI)
      (hs := measure_Ioc_lt_top.ne)).mono' (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul, Complex.norm_exp]
    have hre : (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ)).re = -π * ‖ξ‖ ^ 2 * t := by
      have : π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ) = ((-π * ‖ξ‖ ^ 2 * t : ℝ) : ℂ) := by
        push_cast; ring_nf; simp only [Complex.I_sq]; ring
      rw [this, Complex.ofReal_re]
    rw [hre]
    have he1 : Real.exp (-π * ‖ξ‖ ^ 2 * t) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have ht0 : 0 < t := ht.1
      have hnn : 0 ≤ π * ‖ξ‖ ^ 2 * t := by positivity
      linarith
    have htri : ‖ghatKernel3_24 (I * (t : ℂ))‖ ≤
        (π / 113218560) * C0 + (1 / (262080 * π)) * CI := by
      unfold ghatKernel3_24
      have h1 := norm_add_le (((π / 113218560 : ℝ) : ℂ) * aKernel3_24 (I * (t : ℂ)))
        (((1 / (262080 * π) : ℝ) : ℂ) * psiSC24 (I * (t : ℂ)))
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h1
      have hpa : 0 ≤ π / 113218560 := by positivity
      have hpb : 0 ≤ 1 / (262080 * π) := by positivity
      have ha := h_a_Ioc t ht
      have hb := h_b_Ioc t ht
      nlinarith
    calc ‖ghatKernel3_24 (I * (t : ℂ))‖ * Real.exp (-π * ‖ξ‖ ^ 2 * t)
        ≤ ((π / 113218560) * C0 + (1 / (262080 * π)) * CI) * 1 := by gcongr
      _ = (π / 113218560) * C0 + (1 / (262080 * π)) * CI := mul_one _
  have hint_reg : IntegrableOn (fun t : ℝ =>
      ghatReg3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ)))
      (Set.Ioi 1) volume := by
    have hcont : ContinuousOn (fun t : ℝ =>
        ghatReg3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))) (Set.Ioi 1) :=
      (hreg_cont.comp hIt.continuousOn
        (fun t ht => by simpa [upperHalfPlaneSet] using zero_lt_one.trans ht)).mul
        (Complex.continuous_exp.comp
          ((continuous_const.mul hIt).mul continuous_const)).continuousOn
    let M : ℝ := 2 * CR * (π * ‖ξ‖ ^ 2 / 2)⁻¹
    refine ((integrableOn_exp_mul_Ioi (a := -(π * ‖ξ‖ ^ 2 / 2))
      (by linarith) 1).const_mul M).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 < t := ht
    have ht0 : 0 < t := zero_lt_one.trans ht1
    rw [norm_mul, Complex.norm_exp]
    have hre : (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ)).re = -π * ‖ξ‖ ^ 2 * t := by
      have : π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ) = ((-π * ‖ξ‖ ^ 2 * t : ℝ) : ℂ) := by
        push_cast; ring_nf; simp only [Complex.I_sq]; ring
      rw [this, Complex.ofReal_re]
    rw [hre]
    have hb := hreg (I * (t : ℂ)) (by simp) (by simp; linarith)
    simp only [Complex.I_mul_im, Complex.ofReal_re] at hb
    have hpe := pow_mul_exp_neg_le 1 (half_pos hc_pos) ht0.le
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul] at hpe
    have hsplit : Real.exp (-π * ‖ξ‖ ^ 2 * t) =
        Real.exp (-(π * ‖ξ‖ ^ 2 / 2) * t) * Real.exp (-(π * ‖ξ‖ ^ 2 / 2) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1t : 1 + t ≤ 2 * t := by linarith
    calc ‖ghatReg3_24 (I * (t : ℂ))‖ * Real.exp (-π * ‖ξ‖ ^ 2 * t)
        ≤ (CR * (2 * t)) * (Real.exp (-(π * ‖ξ‖ ^ 2 / 2) * t) *
            Real.exp (-(π * ‖ξ‖ ^ 2 / 2) * t)) := by
          rw [← hsplit]; gcongr; exact hb.trans (by gcongr)
      _ = 2 * CR * (t * Real.exp (-(π * ‖ξ‖ ^ 2 / 2) * t)) *
            Real.exp (-(π * ‖ξ‖ ^ 2 / 2) * t) := by ring
      _ ≤ 2 * CR * (π * ‖ξ‖ ^ 2 / 2)⁻¹ * Real.exp (-(π * ‖ξ‖ ^ 2 / 2) * t) := by gcongr
      _ = M * Real.exp (-(π * ‖ξ‖ ^ 2 / 2) * t) := rfl
  have htop_reg_lim : Filter.Tendsto (fun T : ℝ =>
      I * (∫ u in (0 : ℝ)..1,
        (ghatReg3_24 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖ξ‖ ^ 2 : ℂ)) -
          ghatReg3_24 ((u : ℂ) - 1 + (T : ℂ) * I)) *
          cexp (π * I * (‖ξ‖ ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))))
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let M : ℝ := 4 * CR * (π * ‖ξ‖ ^ 2 / 2)⁻¹
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_const_mul_exp_neg_atTop (C := M) (half_pos hc_pos))
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with T hT
    have hT0 : 0 < T := zero_lt_one.trans hT
    rw [norm_mul, Complex.norm_I, one_mul]
    have hbound : ‖∫ u in (0 : ℝ)..1,
        (ghatReg3_24 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖ξ‖ ^ 2 : ℂ)) -
          ghatReg3_24 ((u : ℂ) - 1 + (T : ℂ) * I)) *
          cexp (π * I * (‖ξ‖ ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))‖ ≤
        (M * Real.exp (-(π * ‖ξ‖ ^ 2 / 2) * T)) * |(1 : ℝ) - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
      rw [Set.uIoc_of_le zero_le_one] at hu
      rw [norm_mul, Complex.norm_exp]
      have hre : (π * I * (‖ξ‖ ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I)).re = -π * ‖ξ‖ ^ 2 * T := by
        have : π * I * (‖ξ‖ ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I) =
            ((π * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (-(T : ℂ) + (u : ℂ) * I) := by
          push_cast; ring_nf; simp only [Complex.I_sq]; ring
        rw [this, Complex.re_ofReal_mul, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
          Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im]
        ring
      rw [hre]
      have hE : ‖cexp (-π * I * (‖ξ‖ ^ 2 : ℂ))‖ = 1 := by
        rw [show -π * I * (‖ξ‖ ^ 2 : ℂ) = ((-(π * ‖ξ‖ ^ 2) : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      have hb1 := hreg ((u : ℂ) + (T : ℂ) * I)
        (by simp [abs_of_pos hu.1, hu.2]) (by simp; linarith)
      have hb2 := hreg ((u : ℂ) - 1 + (T : ℂ) * I)
        (by simp [abs_of_nonpos (show u - 1 ≤ 0 by linarith [hu.2])]; linarith [hu.1])
        (by simp; linarith)
      simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.one_im,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_zero, mul_one,
        add_zero, sub_zero, zero_add] at hb1 hb2
      have htri := norm_sub_le
        (ghatReg3_24 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖ξ‖ ^ 2 : ℂ)))
        (ghatReg3_24 ((u : ℂ) - 1 + (T : ℂ) * I))
      rw [norm_mul, hE, mul_one] at htri
      have hpe := pow_mul_exp_neg_le 1 (half_pos hc_pos) hT0.le
      simp only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul] at hpe
      have hsplit : Real.exp (-π * ‖ξ‖ ^ 2 * T) =
          Real.exp (-(π * ‖ξ‖ ^ 2 / 2) * T) * Real.exp (-(π * ‖ξ‖ ^ 2 / 2) * T) := by
        rw [← Real.exp_add]; congr 1; ring
      calc ‖ghatReg3_24 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖ξ‖ ^ 2 : ℂ)) -
              ghatReg3_24 ((u : ℂ) - 1 + (T : ℂ) * I)‖ * Real.exp (-π * ‖ξ‖ ^ 2 * T)
          ≤ (4 * CR * T) * (Real.exp (-(π * ‖ξ‖ ^ 2 / 2) * T) *
              Real.exp (-(π * ‖ξ‖ ^ 2 / 2) * T)) := by
            rw [← hsplit]
            have hle : ‖ghatReg3_24 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖ξ‖ ^ 2 : ℂ)) -
                ghatReg3_24 ((u : ℂ) - 1 + (T : ℂ) * I)‖ ≤ 4 * CR * T := by nlinarith
            gcongr
        _ = 4 * CR * (T * Real.exp (-(π * ‖ξ‖ ^ 2 / 2) * T)) *
              Real.exp (-(π * ‖ξ‖ ^ 2 / 2) * T) := by ring
        _ ≤ 4 * CR * (π * ‖ξ‖ ^ 2 / 2)⁻¹ * Real.exp (-(π * ‖ξ‖ ^ 2 / 2) * T) := by gcongr
        _ = M * Real.exp (-(π * ‖ξ‖ ^ 2 / 2) * T) := rfl
    simpa using hbound
  have hIoc_reg_lim : Filter.Tendsto (fun T : ℝ =>
      ∫ t in Set.Ioc (1 : ℝ) T,
        ghatReg3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ)))
      Filter.atTop (nhds (∫ t in Set.Ioi (1 : ℝ),
        ghatReg3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ)))) := by
    have h := tendsto_intervalIntegral_Ioi_right (1 : ℝ) hint_reg
    refine h.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with T hT
    exact intervalIntegral.integral_of_le hT.le
  have hRHS :=
    ((((tendsto_const_nhds (x := ∫ t in Set.Ioc (0 : ℝ) 1,
          ghatKernel3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ)))).add
        hIoc_reg_lim).add
        (tendsto_const_nhds (x := I * ghatAntideriv ‖ξ‖ I))).const_mul
      (4 * ((Real.sin (π * ‖ξ‖ ^ 2 / 2) : ℝ) : ℂ) ^ 2)).add htop_reg_lim
  have hEv : (fun T : ℝ =>
      ((π / 113218560 : ℝ) : ℂ) *
        (I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
                aKernel1_24 (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (‖ξ‖ ^ 2 : ℂ))) +
              (∫ α in Set.Ioc (0 : ℝ) (π / 2),
                aKernel2_24 (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (‖ξ‖ ^ 2 : ℂ))) -
              2 * (∫ t in Set.Ioc (0 : ℝ) 1,
                (aKernel3_24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))) +
              2 * (∫ t in (1 : ℝ)..T,
                (aKernel4_24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))))) +
      ((1 / (262080 * π) : ℝ) : ℂ) *
        (I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
                psiTC24 (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (‖ξ‖ ^ 2 : ℂ))) +
              (∫ α in Set.Ioc (0 : ℝ) (π / 2),
                psiTC24 (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (‖ξ‖ ^ 2 : ℂ))) -
              2 * (∫ t in Set.Ioc (0 : ℝ) 1,
                (psiSC24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))) +
              2 * (∫ t in (1 : ℝ)..T,
                (psiIC24 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ)))))) =ᶠ[
      Filter.atTop]
      (fun T : ℝ =>
        4 * ((Real.sin (π * ‖ξ‖ ^ 2 / 2) : ℝ) : ℂ) ^ 2 *
          ((∫ t in Set.Ioc (0 : ℝ) 1,
              ghatKernel3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))) +
           (∫ t in Set.Ioc (1 : ℝ) T,
              ghatReg3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))) +
           I * ghatAntideriv ‖ξ‖ I) +
        I * (∫ u in (0 : ℝ)..1,
          (ghatReg3_24 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖ξ‖ ^ 2 : ℂ)) -
            ghatReg3_24 ((u : ℂ) - 1 + (T : ℂ) * I)) *
            cexp (π * I * (‖ξ‖ ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I)))) := by
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with T hT
    have hT0 : 0 < T := zero_lt_one.trans hT
    rw [ghat_contour_at_T ‖ξ‖ hT]
    have hi_Ioc1T : IntegrableOn (fun t : ℝ =>
        ghatKernel3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ)))
        (Set.Ioc 1 T) volume :=
      ((hghat_diff.continuousOn.comp hIt.continuousOn
        (fun t ht => by simpa [upperHalfPlaneSet] using lt_of_lt_of_le zero_lt_one ht.1)).mul
        (Complex.continuous_exp.comp
          ((continuous_const.mul hIt).mul
            continuous_const)).continuousOn).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hi_reg1T : IntegrableOn (fun t : ℝ =>
        ghatReg3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ)))
        (Set.Ioc 1 T) volume :=
      ((hreg_cont.comp hIt.continuousOn
        (fun t ht => by simpa [upperHalfPlaneSet] using lt_of_lt_of_le zero_lt_one ht.1)).mul
        (Complex.continuous_exp.comp
          ((continuous_const.mul hIt).mul
            continuous_const)).continuousOn).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hi_sing1T : IntegrableOn (fun t : ℝ =>
        ghatSing24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ)))
        (Set.Ioc 1 T) volume :=
      ((hsing_cont.comp hIt).mul (Complex.continuous_exp.comp
        ((continuous_const.mul hIt).mul
          continuous_const))).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hsplit_vert :
        (∫ t in Set.Ioc (0 : ℝ) T,
          ghatKernel3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))) =
        (∫ t in Set.Ioc (0 : ℝ) 1,
          ghatKernel3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))) +
        (∫ t in Set.Ioc (1 : ℝ) T,
          ghatReg3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))) +
        (∫ t in Set.Ioc (1 : ℝ) T,
          ghatSing24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))) := by
      rw [← Set.Ioc_union_Ioc_eq_Ioc zero_le_one hT.le,
        setIntegral_union
          (Set.disjoint_left.mpr fun t (ht1 : t ∈ Set.Ioc (0 : ℝ) 1) (ht2 : t ∈ Set.Ioc 1 T) =>
            not_lt_of_ge ht1.2 ht2.1)
          measurableSet_Ioc hint_Ioc hi_Ioc1T,
        add_assoc]
      congr 1
      rw [← integral_add hi_reg1T hi_sing1T]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
      unfold ghatReg3_24; ring
    have hi_topR : IntervalIntegrable (fun u : ℝ =>
        (ghatReg3_24 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖ξ‖ ^ 2 : ℂ)) -
          ghatReg3_24 ((u : ℂ) - 1 + (T : ℂ) * I)) *
          cexp (π * I * (‖ξ‖ ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      exact (((hreg_cont.comp
        (Complex.continuous_ofReal.add continuous_const).continuousOn
        (fun u _ => by simpa [upperHalfPlaneSet] using hT0)).mul continuousOn_const).sub
        (hreg_cont.comp
          ((Complex.continuous_ofReal.sub continuous_const).add continuous_const).continuousOn
          (fun u _ => by simpa [upperHalfPlaneSet] using hT0))).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.add continuous_const))).continuousOn
    have hi_topS : IntervalIntegrable (fun u : ℝ =>
        (ghatSing24 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖ξ‖ ^ 2 : ℂ)) -
          ghatSing24 ((u : ℂ) - 1 + (T : ℂ) * I)) *
          cexp (π * I * (‖ξ‖ ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))) volume 0 1 :=
      (((hsing_cont.comp (Complex.continuous_ofReal.add continuous_const)).mul continuous_const
        |>.sub (hsing_cont.comp
          ((Complex.continuous_ofReal.sub continuous_const).add continuous_const))).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul
            (Complex.continuous_ofReal.add continuous_const)))).intervalIntegrable 0 1
    have hsplit_top :
        (∫ u in (0 : ℝ)..1,
          (ghatKernel3_24 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖ξ‖ ^ 2 : ℂ)) -
            ghatKernel3_24 ((u : ℂ) - 1 + (T : ℂ) * I)) *
            cexp (π * I * (‖ξ‖ ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))) =
        (∫ u in (0 : ℝ)..1,
          (ghatReg3_24 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖ξ‖ ^ 2 : ℂ)) -
            ghatReg3_24 ((u : ℂ) - 1 + (T : ℂ) * I)) *
            cexp (π * I * (‖ξ‖ ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))) +
        (∫ u in (0 : ℝ)..1,
          (ghatSing24 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖ξ‖ ^ 2 : ℂ)) -
            ghatSing24 ((u : ℂ) - 1 + (T : ℂ) * I)) *
            cexp (π * I * (‖ξ‖ ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))) := by
      rw [← intervalIntegral.integral_add hi_topR hi_topS]
      refine intervalIntegral.integral_congr fun u _ => ?_
      unfold ghatReg3_24; ring
    have hcancel := ghatSing24_contour_cancel hr_ne hT
    rw [hsplit_vert, hsplit_top]
    linear_combination hcancel
  have hC_eq := tendsto_nhds_unique (ghat_LHS_tendsto ξ) (hRHS.congr' hEv.symm)
  rw [add_zero] at hC_eq
  rw [fourier_magicFunction24]
  have hre_eq := congrArg Complex.re hC_eq
  have hfac_re : (4 * ((Real.sin (π * ‖ξ‖ ^ 2 / 2) : ℝ) : ℂ) ^ 2 *
      ((∫ t in Set.Ioc (0 : ℝ) 1,
          ghatKernel3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))) +
       (∫ t in Set.Ioi (1 : ℝ),
          ghatReg3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))) +
       I * ghatAntideriv ‖ξ‖ I)).re =
      4 * Real.sin (π * ‖ξ‖ ^ 2 / 2) ^ 2 *
        ((∫ t in Set.Ioc (0 : ℝ) 1,
            ghatKernel3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))).re +
         (∫ t in Set.Ioi (1 : ℝ),
            ghatReg3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))).re +
         (I * ghatAntideriv ‖ξ‖ I).re) := by
    have : (4 * ((Real.sin (π * ‖ξ‖ ^ 2 / 2) : ℝ) : ℂ) ^ 2) =
        ((4 * Real.sin (π * ‖ξ‖ ^ 2 / 2) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul, Complex.add_re, Complex.add_re]
  rw [hfac_re] at hre_eq
  rw [hre_eq]
  have hterm1 : 0 ≤ (∫ t in Set.Ioc (0 : ℝ) 1,
      ghatKernel3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))).re := by
    have hcomm := Complex.reCLM.integral_comp_comm hint_Ioc
    simp only [Complex.reCLM_apply] at hcomm
    rw [← hcomm]
    refine setIntegral_nonneg measurableSet_Ioc fun t ht => ?_
    rw [ghatKernel3_24_imPt_re ‖ξ‖ t ht.1]
    exact mul_nonneg (B24_imPt_nonneg t ht.1) (Real.exp_pos _).le
  have hterm2 : 0 ≤ (∫ t in Set.Ioi (1 : ℝ),
      ghatReg3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))).re := by
    have hcomm := Complex.reCLM.integral_comp_comm hint_reg
    simp only [Complex.reCLM_apply] at hcomm
    rw [← hcomm]
    refine setIntegral_nonneg measurableSet_Ioi fun t (ht : 1 < t) => ?_
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hexp : cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ)) =
        ((Real.exp (-π * ‖ξ‖ ^ 2 * t) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring_nf; simp only [Complex.I_sq]; ring
    have hre_reg : (ghatReg3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))).re =
        (B24 t ht0 - (1 / 156) * (t - 10 / (3 * π)) * Real.exp (2 * π * t)) *
          Real.exp (-π * ‖ξ‖ ^ 2 * t) := by
      have h1 : ghatReg3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ)) =
          ghatKernel3_24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ)) -
          ghatSing24 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ)) := by
        unfold ghatReg3_24; ring
      rw [h1, Complex.sub_re, ghatKernel3_24_imPt_re ‖ξ‖ t ht0, ghatSing24_imPt_eq t, hexp,
        ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    rw [hre_reg]
    exact mul_nonneg (B24_sub_sing_imPt_nonneg ht.le) (Real.exp_pos _).le
  have hterm3 : 0 ≤ (I * ghatAntideriv ‖ξ‖ I).re := ghatAntideriv_I_nonneg hx2
  exact mul_nonneg (by positivity) (by linarith)

/-- Nonnegativity `ĝ₂₄(ξ) ≥ 0` of the Fourier transform of the dimension-24 magic function
everywhere on `ℝ²⁴`. -/
theorem fourier_magicFunction24_re_nonneg (ξ : E24) :
    0 ≤ (𝓕 (fun x : E24 => (magicFunction24 x : ℂ)) ξ).re := by
  by_cases hξ0 : ξ = 0
  · rw [hξ0, fourier_magicFunction24_zero]; simp
  · rcases lt_trichotomy ‖ξ‖ (Real.sqrt 2) with hlt | heq | hgt
    · exact fourier_magicFunction24_re_nonneg_of_lt_sqrt_two hξ0 hlt
    · have hcont : Continuous (fun s : ℝ =>
          (π / 113218560) * a24 (s • ξ) + (1 / (262080 * π)) * b24 (s • ξ)) :=
        (continuous_const.mul (a24.continuous.comp (continuous_id.smul continuous_const))).add
          (continuous_const.mul (b24.continuous.comp (continuous_id.smul continuous_const)))
      have hlim : Filter.Tendsto (fun s : ℝ =>
          (π / 113218560) * a24 (s • ξ) + (1 / (262080 * π)) * b24 (s • ξ))
          (nhdsWithin 1 (Set.Ioi 1))
          (nhds ((π / 113218560) * a24 ξ + (1 / (262080 * π)) * b24 ξ)) := by
        simpa [one_smul] using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
      rw [fourier_magicFunction24, Complex.ofReal_re]
      refine ge_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
      have hgt' : Real.sqrt 2 < ‖s • ξ‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith), heq]
        have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        nlinarith
      have hnn := fourier_magicFunction24_re_nonneg_of_sqrt_two_lt hgt'
      rwa [fourier_magicFunction24, Complex.ofReal_re] at hnn
    · exact fourier_magicFunction24_re_nonneg_of_sqrt_two_lt hgt

/-- Cohn–Kumar–Miller–Radchenko–Viazovska (2017): existence of a radial real Schwartz function
`f` on `ℝ²⁴` satisfying the Cohn–Elkies criteria for radius `r = 2` (Leech lattice sphere packing
optimality). -/
theorem exists_cohnElkiesFunction_dimTwentyFour :
    ∃ f : SchwartzMap (EuclideanSpace ℝ (Fin 24)) ℝ,
      (∀ x y, ‖x‖ = ‖y‖ → f x = f y) ∧ f 0 = 1 ∧ 𝓕 (fun x => (f x : ℂ)) 0 = 1 ∧
        (∀ x, (2 : ℝ) ≤ ‖x‖ → f x ≤ 0) ∧
        ∀ ξ, (𝓕 (fun x => (f x : ℂ)) ξ).im = 0 ∧ 0 ≤ (𝓕 (fun x => (f x : ℂ)) ξ).re :=
  ⟨magicFunction24, magicFunction24_radial, magicFunction24_zero, fourier_magicFunction24_zero,
    fun _ hx => magicFunction24_nonpos_of_two_le hx,
    fun ξ => ⟨fourier_magicFunction24_im_eq_zero ξ, fourier_magicFunction24_re_nonneg ξ⟩⟩

end

end MathlibExt.Analysis.Fourier.ViazovskaDimTwentyFour
