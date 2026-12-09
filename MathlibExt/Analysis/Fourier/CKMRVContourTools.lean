/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import MathlibExt.Analysis.Fourier.RadialSchwartzInterpPrelim

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Dimension-general contour, modular-geometry, and cocycle tools for CKMRV interpolation

This module provides the shared dimension-general infrastructure used in the `d = 8` and `d = 24`
Cohn–Kumar–Miller–Radchenko–Viazovska radial Fourier interpolation proofs:

1. **Quantitative Schwartz Gaussian contour integrals on `ℝⁿ`:**
   Constructs `f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)` from a parametric Gaussian contour integral
   `x ↦ ∫ t in s, h t * cexp (π * I * γ t * ‖x‖^2)` together with radiality, differentiation under
   the integral sign, explicit `8m`-dimensional Gaussian Fourier transform, and an explicit
   quantitative seminorm bound whose constant depends only on `(n, p, q, lam)`.
2. **`SL(2, ℤ)` pole-separation geometry on `ℍ`:**
   Elementary bounds proving that the imaginary axis hits `SL(2, ℤ) • (i t)` only for `±I, ±S`,
   that `Im(γ • (i s)) > 1/2` forces `Re(γ • (i s)) ∈ ℤ`, and that both the straight vertical
   contour (for `Re τ ∉ ℤ`) and the bent contour (for `|Re τ| ≤ 2/25`) stay uniformly bounded away
   from the entire `SL(2, ℤ)` orbit of `τ` whenever `Im τ ≥ 7/10`.
3. **Decoupled `3 × 3` representations `M_+`, `M_-`, convex-disk global analytic continuation,
   and polynomial growth:**
   Defines the exact `3 × 3` representations `rhoPos` (`≅ Sym²(ℂ²)`) and `rhoNeg` (block
   upper-triangular over the `6`-element group `S₃ = PSL₂(ℤ) / Γ(2)`), proves the convex-disk
   holomorphic extension theorem for weight-`k` affine `3 × 3` cocycles from `Im τ > 7/10` to all
   of `ℍ`, derives polynomial `(Im τ)⁻¹` bounds via Euclidean reduction, and extracts polynomial
   Fourier-coefficient growth via Cauchy contour shifting.
-/

@[expose] public section

open Complex Real Filter Topology MeasureTheory Matrix
open UpperHalfPlane hiding I
open scoped Real Topology MatrixGroups Manifold UpperHalfPlane FourierTransform SchwartzMap ContDiff

noncomputable section

namespace MathlibExt.Analysis.Fourier.CKMRVContourTools

open MathlibExt.Analysis.Fourier.RadialSchwartzInterpPrelim

/-! ### Section 1: Quantitative Schwartz Gaussian contour integrals on `ℝⁿ` -/

section SchwartzGaussianIntegral

/-- `i`-th real derivative of `u ↦ cexp (c * u)`. -/
lemma iteratedDeriv_cexp_const_mul (c : ℂ) (i : ℕ) (r : ℝ) :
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

/-- Polynomial-times-Gaussian bound on `r ≥ 0`. -/
lemma poly_mul_exp_neg_quad_le (m : ℕ) {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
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

/-- Polynomial-times-exponential bound on `r ≥ 0`. -/
lemma poly_mul_exp_neg_lin_le (m : ℕ) {lam r : ℝ} (hlam : 0 < lam) (hr : 0 ≤ r) :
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

/-- Uniform iterated-derivative bound for complex Gaussians `y ↦ cexp (π i z ‖y‖^2)` on `ℝⁿ`. -/
lemma norm_iteratedFDeriv_gaussian_le (n m : ℕ) :
    ∃ (d : ℕ) (K : ℝ), 0 < K ∧ ∀ (z : ℂ), 0 < z.im → ∀ (x : EuclideanSpace ℝ (Fin n)),
      ‖iteratedFDeriv ℝ m (fun y : EuclideanSpace ℝ (Fin n) =>
          cexp (π * I * z * ((‖y‖ ^ 2 : ℝ) : ℂ))) x‖ ≤
        K * (1 + π * ‖z‖) ^ m * (1 + ‖x‖) ^ (d * m) * Real.exp (-π * z.im * ‖x‖ ^ 2) := by
  let E := EuclideanSpace ℝ (Fin n)
  let q : E → ℝ := fun y => ‖y‖ ^ 2
  have hq : q.HasTemperateGrowth := Function.hasTemperateGrowth_norm_sq E
  obtain ⟨d, C, hC, hq_bound⟩ := hq.norm_iteratedFDeriv_le_uniform m
  refine ⟨d, m.factorial * (1 + C) ^ m, by positivity, fun z hz x => ?_⟩
  let g : ℝ → ℂ := fun u => cexp (π * I * z * (u : ℂ))
  have hg_smooth : ContDiff ℝ ∞ g :=
    Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hcomp : (fun y : E => cexp (π * I * z * ((‖y‖ ^ 2 : ℝ) : ℂ))) = g ∘ q := by
    ext y; simp [g, q]
  rw [hcomp]
  have hderiv : ‖iteratedFDeriv ℝ m (g ∘ q) x‖ ≤
      m.factorial * ((1 + π * ‖z‖) ^ m * Real.exp (-π * z.im * ‖x‖ ^ 2)) *
        ((1 + C) * (1 + ‖x‖) ^ d) ^ m := by
    apply norm_iteratedFDeriv_comp_le hg_smooth hq.1 (mod_cast le_top) x
    · intro i him
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_cexp_const_mul,
        norm_mul, norm_pow, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_exp]
      have hre : (π * I * z * (q x : ℂ)).re = -π * z.im * ‖x‖ ^ 2 := by
        have : (π * I * z * (q x : ℂ)) = ((π * ‖x‖ ^ 2 : ℝ) : ℂ) * (I * z) := by
          simp only [q]; push_cast; ring
        rw [this, Complex.re_ofReal_mul, Complex.I_mul_re]; ring
      rw [hre]
      have hp : (π * ‖z‖) ^ i ≤ (1 + π * ‖z‖) ^ m := by
        have hnn : 0 ≤ π * ‖z‖ := mul_nonneg Real.pi_pos.le (norm_nonneg z)
        calc (π * ‖z‖) ^ i ≤ (1 + π * ‖z‖) ^ i := pow_le_pow_left₀ hnn (by linarith) i
          _ ≤ (1 + π * ‖z‖) ^ m := pow_le_pow_right₀ (by linarith) him
      exact mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
    · intro i hi him
      calc ‖iteratedFDeriv ℝ i q x‖ ≤ C * (1 + ‖x‖) ^ d := hq_bound i him x
        _ ≤ (1 + C) * (1 + ‖x‖) ^ d := by gcongr; linarith
        _ ≤ ((1 + C) * (1 + ‖x‖) ^ d) ^ i :=
            le_self_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith)
              (one_le_pow₀ (by linarith [norm_nonneg x]))) (by omega)
  calc ‖iteratedFDeriv ℝ m (g ∘ q) x‖
      ≤ m.factorial * ((1 + π * ‖z‖) ^ m * Real.exp (-π * z.im * ‖x‖ ^ 2)) *
          ((1 + C) * (1 + ‖x‖) ^ d) ^ m := hderiv
    _ = (m.factorial * (1 + C) ^ m) * (1 + π * ‖z‖) ^ m * (1 + ‖x‖) ^ (d * m) *
          Real.exp (-π * z.im * ‖x‖ ^ 2) := by
        rw [mul_pow, ← pow_mul]; ring

/-- Continuity in the parameter `z : ℂ` of the `m`-th Fréchet derivative of the complex Gaussian
on `ℝⁿ`. -/
lemma continuous_iteratedFDeriv_gaussian (n m : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun z : ℂ =>
      iteratedFDeriv ℝ m (fun y : EuclideanSpace ℝ (Fin n) =>
        cexp (π * I * z * ((‖y‖ ^ 2 : ℝ) : ℂ))) x) := by
  let E := EuclideanSpace ℝ (Fin n)
  let F : ℂ × E → ℂ := fun p => cexp (π * I * p.1 * ((‖p.2‖ ^ 2 : ℝ) : ℂ))
  have hq : ContDiff ℝ ∞ (fun y : E => ((‖y‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Function.hasTemperateGrowth_norm_sq E).1
  have hF : ContDiff ℝ ∞ F := by
    have h1 : ContDiff ℝ ∞ (fun p : ℂ × E => π * I * p.1) :=
      contDiff_const.mul contDiff_fst
    have h2 : ContDiff ℝ ∞ (fun p : ℂ × E => ((‖p.2‖ ^ 2 : ℝ) : ℂ)) :=
      hq.comp contDiff_snd
    exact Complex.contDiff_exp.comp (h1.mul h2)
  have heq : ∀ z : ℂ,
      iteratedFDeriv ℝ m (fun y : E => cexp (π * I * z * ((‖y‖ ^ 2 : ℝ) : ℂ))) x =
        (iteratedFDeriv ℝ m F (z, x)).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inr ℝ ℂ E) := by
    intro z
    have hcomp : (fun y : E => cexp (π * I * z * ((‖y‖ ^ 2 : ℝ) : ℂ))) =
        F ∘ (fun y : E => (z, y)) := rfl
    rw [hcomp]
    have hshift := (ContinuousLinearMap.inr ℝ ℂ E).iteratedFDeriv_comp_right
      (f := fun p : ℂ × E => F ((z, 0) + p)) (hF.comp (contDiff_const.add contDiff_id)) x (i := m)
    have hfun : (F ∘ fun y : E => (z, y)) =
        (fun p : ℂ × E => F ((z, 0) + p)) ∘ ContinuousLinearMap.inr ℝ ℂ E := by
      ext y; simp
    rw [hfun, hshift (mod_cast le_top)]
    have hadd := iteratedFDeriv_comp_add_left (𝕜 := ℝ) m (f := F) (z, (0 : E))
      (ContinuousLinearMap.inr ℝ ℂ E x)
    simp only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] at hadd ⊢
    rw [hadd]
  rw [show (fun z : ℂ =>
      iteratedFDeriv ℝ m (fun y : EuclideanSpace ℝ (Fin n) =>
        cexp (π * I * z * ((‖y‖ ^ 2 : ℝ) : ℂ))) x) =
      fun z : ℂ => (iteratedFDeriv ℝ m F (z, x)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ ℂ E) from funext heq]
  have hcontF : Continuous (fun z : ℂ => iteratedFDeriv ℝ m F (z, x)) :=
    (hF.continuous_iteratedFDeriv (mod_cast le_top)).comp (continuous_id.prodMk continuous_const)
  exact (ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _ : Fin m => ContinuousLinearMap.inr ℝ ℂ E)).continuous.comp hcontF

/-- Quantitative seminorm constant for parametric Gaussian contour integrals on `ℝⁿ`,
depending only on `(n, p, q, lam)` and independent of the contour `(s, h, γ, w)`. -/
def schwartzGaussianConst (n p q : ℕ) (lam : ℝ) : ℝ :=
  let d := (norm_iteratedFDeriv_gaussian_le n q).choose
  let K := (norm_iteratedFDeriv_gaussian_le n q).choose_spec.choose
  K * ((2 : ℝ) ^ (p + d * q) * (1 + ((p + d * q).factorial : ℝ) * lam⁻¹ ^ (p + d * q)))

lemma schwartzGaussianConst_pos (n p q : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    0 < schwartzGaussianConst n p q lam := by
  unfold schwartzGaussianConst
  have hK := (norm_iteratedFDeriv_gaussian_le n q).choose_spec.choose_spec.1
  positivity

/-- **Quantitative Schwartz-class constructor for parametric Gaussian contour integrals on `ℝⁿ`:**
constructs `f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)` representing
`x ↦ ∫ t in s, h t * cexp (π i γ(t) ‖x‖^2)`, together with radiality, explicit differentiation
under the integral sign, and the quantitative seminorm estimate
`SchwartzMap.seminorm ℝ p q f ≤ schwartzGaussianConst n p q lam *`
`∫ t in s, w t * (1 + π ‖γ t‖)^q`. -/
theorem exists_schwartzMap_gaussianIntegral_quant (n : ℕ)
    {s : Set ℝ} (hs : MeasurableSet s)
    {h γ : ℝ → ℂ}
    (hh_meas : AEStronglyMeasurable h (volume.restrict s))
    (hγ_meas : AEStronglyMeasurable γ (volume.restrict s))
    (hγ_im : ∀ t ∈ s, 0 < (γ t).im)
    (h_unif : ∀ p q : ℕ,
      IntegrableOn (fun t => ‖h t‖ * (1 + π * ‖γ t‖) ^ p * (1 + ((γ t).im)⁻¹ ^ q)) s volume)
    {lam : ℝ} {w : ℝ → ℝ} (hlam : 0 < lam)
    (hw_int : ∀ q : ℕ, IntegrableOn (fun t => w t * (1 + π * ‖γ t‖) ^ q) s volume)
    (hw_le : ∀ t ∈ s, ∀ r : ℝ, 0 ≤ r →
      ‖h t‖ * Real.exp (-π * (γ t).im * r ^ 2) ≤ w t * Real.exp (-lam * r)) :
    ∃ f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      (∀ x, f x = ∫ t in s, h t * cexp (π * I * γ t * ((‖x‖ ^ 2 : ℝ) : ℂ))) ∧
      Radial f ∧
      (∀ q x, iteratedFDeriv ℝ q f x =
        ∫ t in s, h t • iteratedFDeriv ℝ q
          (fun y : EuclideanSpace ℝ (Fin n) => cexp (π * I * γ t * ((‖y‖ ^ 2 : ℝ) : ℂ))) x) ∧
      (∀ p q, SchwartzMap.seminorm ℝ p q f ≤
        schwartzGaussianConst n p q lam * ∫ t in s, w t * (1 + π * ‖γ t‖) ^ q) := by
  let E := EuclideanSpace ℝ (Fin n)
  let F : E → ℂ := fun x => ∫ t in s, h t * cexp (π * I * γ t * ((‖x‖ ^ 2 : ℝ) : ℂ))
  let pTerm : E → ℝ → FormalMultilinearSeries ℝ E ℂ := fun x t i =>
    h t • iteratedFDeriv ℝ i (fun y : E => cexp (π * I * γ t * ((‖y‖ ^ 2 : ℝ) : ℂ))) x
  let d : ℕ → ℕ := fun i => (norm_iteratedFDeriv_gaussian_le n i).choose
  let K : ℕ → ℝ := fun i => (norm_iteratedFDeriv_gaussian_le n i).choose_spec.choose
  have hK : ∀ i, 0 < K i := fun i =>
    (norm_iteratedFDeriv_gaussian_le n i).choose_spec.choose_spec.1
  have hpb : ∀ i t, t ∈ s → ∀ x : E,
      ‖pTerm x t i‖ ≤ K i * ‖h t‖ * (1 + π * ‖γ t‖) ^ i * (1 + ‖x‖) ^ (d i * i) *
        Real.exp (-π * (γ t).im * ‖x‖ ^ 2) := by
    intro i t ht x
    simp only [pTerm, norm_smul]
    have h1 := (norm_iteratedFDeriv_gaussian_le n i).choose_spec.choose_spec.2 (γ t) (hγ_im t ht) x
    calc ‖h t‖ * ‖iteratedFDeriv ℝ i (fun y : E => cexp (π * I * γ t * ((‖y‖ ^ 2 : ℝ) : ℂ))) x‖
        ≤ ‖h t‖ * (K i * (1 + π * ‖γ t‖) ^ i * (1 + ‖x‖) ^ (d i * i) *
            Real.exp (-π * (γ t).im * ‖x‖ ^ 2)) := by gcongr
      _ = K i * ‖h t‖ * (1 + π * ‖γ t‖) ^ i * (1 + ‖x‖) ^ (d i * i) *
            Real.exp (-π * (γ t).im * ‖x‖ ^ 2) := by ring
  let bound : ℕ → ℝ → ℝ := fun i t =>
    K i * ((2 : ℝ) ^ (d i * i) * (1 + ((d i * i).factorial : ℝ) * π⁻¹ ^ (d i * i))) *
      (‖h t‖ * (1 + π * ‖γ t‖) ^ i * (1 + ((γ t).im)⁻¹ ^ (d i * i)))
  have hq_cd : ContDiff ℝ ∞ (fun y : E => ((‖y‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Function.hasTemperateGrowth_norm_sq E).1
  have hFT : HasFTaylorSeriesUpToOn ∞ F (fun x i => ∫ t in s, pTerm x t i) Set.univ := by
    apply hasFTaylorSeriesUpToOn_integral_of_le_bound isOpen_univ (bound := bound)
    · intro x _ i _
      exact hh_meas.smul
        ((continuous_iteratedFDeriv_gaussian n i x).comp_aestronglyMeasurable hγ_meas)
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
      calc ‖pTerm x t i‖
          ≤ K i * ‖h t‖ * (1 + π * ‖γ t‖) ^ i *
              ((1 + ‖x‖) ^ (d i * i) * Real.exp (-(π * (γ t).im) * ‖x‖ ^ 2)) := by
            simpa [neg_mul, mul_assoc] using h1
        _ ≤ K i * ‖h t‖ * (1 + π * ‖γ t‖) ^ i *
              ((2 : ℝ) ^ (d i * i) *
                (1 + ((d i * i).factorial : ℝ) * (π * (γ t).im)⁻¹ ^ (d i * i))) := by gcongr
        _ ≤ K i * ‖h t‖ * (1 + π * ‖γ t‖) ^ i *
              ((2 : ℝ) ^ (d i * i) *
                ((1 + ((d i * i).factorial : ℝ) * π⁻¹ ^ (d i * i)) *
                  (1 + ((γ t).im)⁻¹ ^ (d i * i)))) := by gcongr
        _ = bound i t := by simp only [bound]; ring
    · intro i _
      exact (h_unif i (d i * i)).const_mul _
    · filter_upwards [ae_restrict_mem hs] with t _
      have hsm : ContDiff ℝ ∞
          (fun y : E => h t * cexp (π * I * γ t * ((‖y‖ ^ 2 : ℝ) : ℂ))) :=
        contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_const.mul hq_cd))
      have hft := (hsm.contDiffOn (s := Set.univ)).ftaylorSeriesWithin uniqueDiffOn_univ
      refine hft.congr_series (fun i _ x _ => ?_)
      simp only [pTerm, ftaylorSeriesWithin, iteratedFDerivWithin_univ]
      have hsmul : (fun y : E => h t * cexp (π * I * γ t * ((‖y‖ ^ 2 : ℝ) : ℂ))) =
          h t • (fun y : E => cexp (π * I * γ t * ((‖y‖ ^ 2 : ℝ) : ℂ))) := rfl
      have hsm1 : ContDiffAt ℝ i
          (fun y : E => cexp (π * I * γ t * ((‖y‖ ^ 2 : ℝ) : ℂ))) x :=
        ((Complex.contDiff_exp.comp (contDiff_const.mul hq_cd)).of_le (mod_cast le_top)).contDiffAt
      rw [hsmul, iteratedFDeriv_const_smul_apply hsm1]
  have hsmooth : ContDiff ℝ ∞ F := contDiffOn_univ.mp hFT.contDiffOn
  have hderiv_eq : ∀ q x, iteratedFDeriv ℝ q F x = ∫ t in s, pTerm x t q := fun q x => by
    have h := hFT.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := q) (mod_cast le_top)
      uniqueDiffOn_univ (Set.mem_univ x)
    simpa [iteratedFDerivWithin_univ] using h.symm
  have hdecay_bound : ∀ p q x,
      ‖x‖ ^ p * ‖iteratedFDeriv ℝ q F x‖ ≤
        schwartzGaussianConst n p q lam * ∫ t in s, w t * (1 + π * ‖γ t‖) ^ q := by
    intro p q x
    rw [hderiv_eq q x]
    have hpt : ∀ t ∈ s,
        ‖x‖ ^ p * ‖pTerm x t q‖ ≤
          schwartzGaussianConst n p q lam * (w t * (1 + π * ‖γ t‖) ^ q) := by
      intro t ht
      have h1 := hpb q t ht x
      have h2 := hw_le t ht ‖x‖ (norm_nonneg x)
      have h3 := poly_mul_exp_neg_lin_le (p + d q * q) hlam (norm_nonneg x)
      have hxp : ‖x‖ ^ p ≤ (1 + ‖x‖) ^ p :=
        pow_le_pow_left₀ (norm_nonneg x) (by linarith) p
      have hKq : 0 ≤ K q := (hK q).le
      have hw_nn : 0 ≤ w t := by
        have h0 := hw_le t ht 0 le_rfl
        simp only [sq, mul_zero, Real.exp_zero, mul_one] at h0
        exact (norm_nonneg _).trans h0
      calc ‖x‖ ^ p * ‖pTerm x t q‖
          ≤ (1 + ‖x‖) ^ p * (K q * ‖h t‖ * (1 + π * ‖γ t‖) ^ q * (1 + ‖x‖) ^ (d q * q) *
              Real.exp (-π * (γ t).im * ‖x‖ ^ 2)) := by gcongr
        _ = K q * (1 + π * ‖γ t‖) ^ q * (1 + ‖x‖) ^ (p + d q * q) *
              (‖h t‖ * Real.exp (-π * (γ t).im * ‖x‖ ^ 2)) := by rw [pow_add]; ring
        _ ≤ K q * (1 + π * ‖γ t‖) ^ q * (1 + ‖x‖) ^ (p + d q * q) *
              (w t * Real.exp (-lam * ‖x‖)) := by gcongr
        _ = K q * ((1 + ‖x‖) ^ (p + d q * q) * Real.exp (-lam * ‖x‖)) *
              (w t * (1 + π * ‖γ t‖) ^ q) := by ring
        _ ≤ K q * ((2 : ℝ) ^ (p + d q * q) *
              (1 + ((p + d q * q).factorial : ℝ) * lam⁻¹ ^ (p + d q * q))) *
              (w t * (1 + π * ‖γ t‖) ^ q) := by gcongr
        _ = schwartzGaussianConst n p q lam * (w t * (1 + π * ‖γ t‖) ^ q) := rfl
    have hint_norm : IntegrableOn (fun t => ‖pTerm x t q‖) s volume := by
      refine Integrable.mono'
        ((h_unif q (d q * q)).const_mul
          (K q * ((2 : ℝ) ^ (d q * q) * (1 + ((d q * q).factorial : ℝ) * π⁻¹ ^ (d q * q)))))
        (hh_meas.smul
          ((continuous_iteratedFDeriv_gaussian n q x).comp_aestronglyMeasurable hγ_meas)).norm ?_
      filter_upwards [ae_restrict_mem hs] with t ht
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      have h1 := hpb q t ht x
      have h2 := poly_mul_exp_neg_quad_le (d q * q)
        (mul_pos Real.pi_pos (hγ_im t ht)) (norm_nonneg x)
      have h3 : (1 + ((d q * q).factorial : ℝ) * (π * (γ t).im)⁻¹ ^ (d q * q)) ≤
          (1 + ((d q * q).factorial : ℝ) * π⁻¹ ^ (d q * q)) *
            (1 + ((γ t).im)⁻¹ ^ (d q * q)) := by
        rw [mul_inv, mul_pow]
        have hpos1 : 0 ≤ ((d q * q).factorial : ℝ) * π⁻¹ ^ (d q * q) := by positivity
        have hpos2 : 0 ≤ ((γ t).im)⁻¹ ^ (d q * q) :=
          pow_nonneg (inv_nonneg.mpr (hγ_im t ht).le) _
        nlinarith
      have hpref : 0 ≤ K q * ‖h t‖ * (1 + π * ‖γ t‖) ^ q := by
        have hKq := (hK q).le
        have hpi := Real.pi_pos.le
        positivity
      calc ‖pTerm x t q‖
          ≤ K q * ‖h t‖ * (1 + π * ‖γ t‖) ^ q *
              ((1 + ‖x‖) ^ (d q * q) * Real.exp (-(π * (γ t).im) * ‖x‖ ^ 2)) := by
            simpa [neg_mul, mul_assoc] using h1
        _ ≤ K q * ‖h t‖ * (1 + π * ‖γ t‖) ^ q *
              ((2 : ℝ) ^ (d q * q) *
                (1 + ((d q * q).factorial : ℝ) * (π * (γ t).im)⁻¹ ^ (d q * q))) := by gcongr
        _ ≤ K q * ‖h t‖ * (1 + π * ‖γ t‖) ^ q *
              ((2 : ℝ) ^ (d q * q) *
                ((1 + ((d q * q).factorial : ℝ) * π⁻¹ ^ (d q * q)) *
                  (1 + ((γ t).im)⁻¹ ^ (d q * q)))) := by gcongr
        _ = (K q * ((2 : ℝ) ^ (d q * q) *
              (1 + ((d q * q).factorial : ℝ) * π⁻¹ ^ (d q * q)))) *
              (‖h t‖ * (1 + π * ‖γ t‖) ^ q * (1 + ((γ t).im)⁻¹ ^ (d q * q))) := by ring
    calc ‖x‖ ^ p * ‖∫ t in s, pTerm x t q‖
        ≤ ‖x‖ ^ p * ∫ t in s, ‖pTerm x t q‖ := by gcongr; exact norm_integral_le_integral_norm _
      _ = ∫ t in s, ‖x‖ ^ p * ‖pTerm x t q‖ := (integral_const_mul _ _).symm
      _ ≤ ∫ t in s, schwartzGaussianConst n p q lam * (w t * (1 + π * ‖γ t‖) ^ q) :=
          setIntegral_mono_on (hint_norm.const_mul _) ((hw_int q).const_mul _) hs hpt
      _ = schwartzGaussianConst n p q lam * ∫ t in s, w t * (1 + π * ‖γ t‖) ^ q :=
          integral_const_mul _ _
  let f : 𝓢(E, ℂ) := ⟨F, hsmooth, fun p q =>
    ⟨schwartzGaussianConst n p q lam * ∫ t in s, w t * (1 + π * ‖γ t‖) ^ q,
      hdecay_bound p q⟩⟩
  refine ⟨f, fun _ => rfl, fun x y hxy => by change F x = F y; simp only [F, hxy], hderiv_eq,
    fun p q => ?_⟩
  refine SchwartzMap.seminorm_le_bound ℝ p q f ?_ (hdecay_bound p q)
  have hC : 0 ≤ schwartzGaussianConst n p q lam := (schwartzGaussianConst_pos n p q hlam).le
  have hint_nn : 0 ≤ ∫ t in s, w t * (1 + π * ‖γ t‖) ^ q := by
    refine setIntegral_nonneg hs fun t ht => ?_
    have hw_nn : 0 ≤ w t := by
      have h0 := hw_le t ht 0 le_rfl
      simp only [sq, mul_zero, Real.exp_zero, mul_one] at h0
      exact (norm_nonneg _).trans h0
    have hpi := Real.pi_pos.le
    positivity
  exact mul_nonneg hC hint_nn

/-- Fourier transform of a complex Gaussian in dimension `8 * m`:
`𝓕 (x ↦ cexp (π i z ‖x‖^2)) ξ = (z ^ (4 * m))⁻¹ * cexp (π i (-1 / z) ‖ξ‖^2)`. -/
theorem fourier_gaussian_eight_mul (m : ℕ) {z : ℂ} (hz : 0 < z.im)
    (ξ : EuclideanSpace ℝ (Fin (8 * m))) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin (8 * m)) =>
        cexp (π * I * z * ((‖x‖ ^ 2 : ℝ) : ℂ))) ξ =
      (z ^ (4 * m))⁻¹ * cexp (π * I * (-1 / z) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) := by
  let E := EuclideanSpace ℝ (Fin (8 * m))
  have hb : 0 < (-((π : ℂ) * I * z)).re := by
    have : (-((π : ℂ) * I * z)).re = π * z.im := by
      rw [show -((π : ℂ) * I * z) = ((π : ℝ) : ℂ) * (-I * z) by ring,
        Complex.re_ofReal_mul]
      simp
    rw [this]
    exact mul_pos Real.pi_pos hz
  have h := fourier_gaussian_innerProductSpace (V := E) hb ξ
  have hfin : Module.finrank ℝ E = 8 * m := by simp [E]
  rw [hfin] at h
  have hfn : (fun v : E => cexp (-(-((π : ℂ) * I * z)) * (‖v‖ : ℂ) ^ 2)) =
      fun x : E => cexp (π * I * z * ((‖x‖ ^ 2 : ℝ) : ℂ)) := by
    ext x; simp only [Complex.ofReal_pow]; congr 1; ring
  rw [hfn] at h
  rw [h]
  have hzne : z ≠ 0 := by intro h0; simp [h0] at hz
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hbase : (π : ℂ) / (-((π : ℂ) * I * z)) = I * z⁻¹ := by
    field_simp
    ring_nf
    simp [Complex.I_sq]
  have hcpow : ((π : ℂ) / (-((π : ℂ) * I * z))) ^ (((8 * m : ℕ) : ℂ) / 2) = (z ^ (4 * m))⁻¹ := by
    rw [hbase]
    have hexp : (((8 * m : ℕ) : ℂ) / 2) = ((4 * m : ℕ) : ℂ) := by
      push_cast; ring
    rw [hexp, Complex.cpow_natCast, mul_pow, inv_pow]
    have hI4 : (I : ℂ) ^ (4 * m) = 1 := by
      rw [pow_mul]
      have : (I : ℂ) ^ 4 = 1 := by norm_num [pow_succ]
      rw [this, one_pow]
    rw [hI4, one_mul]
  rw [hcpow]
  congr 1
  congr 1
  simp only [Complex.ofReal_pow]
  field_simp
  ring_nf
  simp [Complex.I_sq]

end SchwartzGaussianIntegral

/-! ### Section 2: `SL(2, ℤ)` pole-separation geometry on `ℍ` -/

section ModularGeometry

/-- Purely imaginary point `i t ∈ ℍ` for `t > 0`. -/
def imPt (t : ℝ) (ht : 0 < t) : ℍ :=
  ⟨I * t, by simpa using ht⟩

@[simp] lemma coe_imPt (t : ℝ) (ht : 0 < t) : (imPt t ht : ℂ) = I * t := rfl
@[simp] lemma imPt_re (t : ℝ) (ht : 0 < t) : (imPt t ht).re = 0 := by simp [imPt]
@[simp] lemma imPt_im (t : ℝ) (ht : 0 < t) : (imPt t ht).im = t := by simp [imPt]

private lemma one_le_int_sq_real {n : ℤ} (hn : n ≠ 0) : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
  have h : (1 : ℤ) ≤ n ^ 2 := by nlinarith [Int.one_le_abs hn, sq_abs n]
  exact_mod_cast h

/-- Explicit real and imaginary parts of `γ • τ` for `γ : SL(2, ℤ)`. -/
lemma sl2z_re_im_eq (γ : SL(2, ℤ)) (τ : ℍ) :
    let a : ℝ := (γ 0 0 : ℤ); let b : ℝ := (γ 0 1 : ℤ)
    let c : ℝ := (γ 1 0 : ℤ); let d : ℝ := (γ 1 1 : ℤ)
    let D : ℝ := (c * τ.re + d) ^ 2 + (c * τ.im) ^ 2
    0 < D ∧
    (γ • τ).re = ((a * τ.re + b) * (c * τ.re + d) + a * c * τ.im ^ 2) / D ∧
    (γ • τ).im = τ.im / D := by
  intro a b c d D
  have hdenom_coe : UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) (τ : ℂ) =
      ((c * τ.re + d : ℝ) : ℂ) + ((c * τ.im : ℝ) : ℂ) * I := by
    rw [ModularGroup.denom_apply]
    apply Complex.ext <;> simp [c, d]
  have hnormSq : Complex.normSq (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) (τ : ℂ)) = D := by
    rw [hdenom_coe, Complex.normSq_apply]
    simp [D]; ring
  have hDpos : 0 < D := by
    rw [← hnormSq]
    exact Complex.normSq_pos.mpr (UpperHalfPlane.denom_ne_zero _ τ)
  refine ⟨hDpos, ?_, ?_⟩
  · have hraw : ((γ • τ : ℍ) : ℂ) =
        (((γ 0 0 : ℤ) : ℂ) * (τ : ℂ) + (γ 0 1 : ℤ)) /
          UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) (τ : ℂ) := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply, ModularGroup.denom_apply]; simp
    have hsmul : ((γ • τ : ℍ) : ℂ) =
        (((a * τ.re + b : ℝ) : ℂ) + ((a * τ.im : ℝ) : ℂ) * I) /
          (((c * τ.re + d : ℝ) : ℂ) + ((c * τ.im : ℝ) : ℂ) * I) := by
      rw [hraw, hdenom_coe]
      congr 1
      apply Complex.ext <;> simp [a, b]
    have hre := congrArg Complex.re hsmul
    rw [Complex.div_re] at hre
    have hns : Complex.normSq (((c * τ.re + d : ℝ) : ℂ) + ((c * τ.im : ℝ) : ℂ) * I) = D := by
      rw [← hdenom_coe, hnormSq]
    rw [hns] at hre
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add] at hre
    change ((γ • τ : ℍ) : ℂ).re = _
    rw [hre]; ring
  · rw [ModularGroup.im_smul_eq_div_normSq, hnormSq]

/-- Imaginary-part bound for the `SL(2, ℤ)` orbit: `(γ • τ).im ≤ max τ.im (1 / τ.im)`. -/
theorem sl2z_im_le_max (γ : SL(2, ℤ)) (τ : ℍ) :
    (γ • τ).im ≤ max τ.im (1 / τ.im) := by
  obtain ⟨hDpos, _, him⟩ := sl2z_re_im_eq γ τ
  rw [him]
  by_cases hc : γ 1 0 = 0
  · have hdet := γ.2
    rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
    have hd2 : ((γ 1 1 : ℤ) : ℝ) ^ 2 = 1 := by
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
    have hD1 : ((γ 1 0 : ℤ) * τ.re + (γ 1 1 : ℤ)) ^ 2 + ((γ 1 0 : ℤ) * τ.im) ^ 2 = 1 := by
      simp [hc, hd2]
    rw [hD1, div_one]
    exact le_max_left _ _
  · have hc2 : (1 : ℝ) ≤ ((γ 1 0 : ℤ) : ℝ) ^ 2 := one_le_int_sq_real hc
    have hDge : τ.im ^ 2 ≤ ((γ 1 0 : ℤ) * τ.re + (γ 1 1 : ℤ)) ^ 2 + ((γ 1 0 : ℤ) * τ.im) ^ 2 := by
      have hsq : 0 ≤ ((γ 1 0 : ℤ) * τ.re + (γ 1 1 : ℤ)) ^ 2 := sq_nonneg _
      have htim : 0 < τ.im ^ 2 := sq_pos_of_pos τ.im_pos
      nlinarith
    have hle : τ.im / (((γ 1 0 : ℤ) * τ.re + (γ 1 1 : ℤ)) ^ 2 + ((γ 1 0 : ℤ) * τ.im) ^ 2) ≤
        1 / τ.im := by
      rw [div_le_div_iff₀ hDpos τ.im_pos]
      nlinarith
    exact hle.trans (le_max_right _ _)

/-- **Three-line Imaginary-Axis Theorem:** for `t > 0` and `γ ∈ SL(2, ℤ)`,
`(γ • (i t)).re = 0` iff `γ ∈ {±1, ±S}`. -/
theorem sl2z_im_axis_re_eq_zero_iff (γ : SL(2, ℤ)) {t : ℝ} (ht : 0 < t) :
    (γ • imPt t ht).re = 0 ↔
      γ = 1 ∨ γ = -1 ∨ γ = ModularGroup.S ∨ γ = -ModularGroup.S := by
  constructor
  · intro hre
    obtain ⟨hDpos, hre_eq, _⟩ := sl2z_re_im_eq γ (imPt t ht)
    simp only [imPt_re, mul_zero, zero_add, imPt_im] at hre_eq hDpos
    rw [hre_eq, div_eq_zero_iff] at hre
    have hnum : ((γ 0 1 : ℤ) : ℝ) * (γ 1 1 : ℤ) + (γ 0 0 : ℤ) * (γ 1 0 : ℤ) * t ^ 2 = 0 :=
      hre.resolve_right hDpos.ne'
    have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      have hd := γ.2; rw [Matrix.det_fin_two] at hd; exact hd
    have hdetR : ((γ 0 0 : ℤ) : ℝ) * (γ 1 1 : ℤ) - (γ 0 1 : ℤ) * (γ 1 0 : ℤ) = 1 := by
      exact_mod_cast hdet
    have hprod : (((γ 0 0 : ℤ) : ℝ) ^ 2 * t ^ 2 + (γ 0 1 : ℤ) ^ 2) *
        (((γ 1 0 : ℤ) : ℝ) ^ 2 * t ^ 2 + (γ 1 1 : ℤ) ^ 2) = t ^ 2 := by
      have hid : (((γ 0 0 : ℤ) : ℝ) ^ 2 * t ^ 2 + (γ 0 1 : ℤ) ^ 2) *
          (((γ 1 0 : ℤ) : ℝ) ^ 2 * t ^ 2 + (γ 1 1 : ℤ) ^ 2) =
          (((γ 0 0 : ℤ) : ℝ) * (γ 1 1 : ℤ) - (γ 0 1 : ℤ) * (γ 1 0 : ℤ)) ^ 2 * t ^ 2 +
          (((γ 0 1 : ℤ) : ℝ) * (γ 1 1 : ℤ) + (γ 0 0 : ℤ) * (γ 1 0 : ℤ) * t ^ 2) ^ 2 := by ring
      rw [hid, hdetR, hnum]; ring
    have hzero : γ 0 0 * γ 1 0 = 0 := by
      by_contra hne
      have ha0 : γ 0 0 ≠ 0 := left_ne_zero_of_mul hne
      have hc0 : γ 1 0 ≠ 0 := right_ne_zero_of_mul hne
      have hbd0 : γ 0 1 * γ 1 1 ≠ 0 := by
        intro hbd
        have hbdR : ((γ 0 1 : ℤ) : ℝ) * (γ 1 1 : ℤ) = 0 := by exact_mod_cast hbd
        have hacR : ((γ 0 0 : ℤ) : ℝ) * (γ 1 0 : ℤ) ≠ 0 := by exact_mod_cast hne
        have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht.ne'
        rw [hbdR, zero_add] at hnum
        exact mul_ne_zero hacR ht2 hnum
      have hb0 : γ 0 1 ≠ 0 := left_ne_zero_of_mul hbd0
      have hd0 : γ 1 1 ≠ 0 := right_ne_zero_of_mul hbd0
      have ha2 : (1 : ℝ) ≤ ((γ 0 0 : ℤ) : ℝ) ^ 2 := one_le_int_sq_real ha0
      have hb2 : (1 : ℝ) ≤ ((γ 0 1 : ℤ) : ℝ) ^ 2 := one_le_int_sq_real hb0
      have hc2 : (1 : ℝ) ≤ ((γ 1 0 : ℤ) : ℝ) ^ 2 := one_le_int_sq_real hc0
      have hd2 : (1 : ℝ) ≤ ((γ 1 1 : ℤ) : ℝ) ^ 2 := one_le_int_sq_real hd0
      have h1 : t ^ 2 + 1 ≤ ((γ 0 0 : ℤ) : ℝ) ^ 2 * t ^ 2 + (γ 0 1 : ℤ) ^ 2 := by
        nlinarith [sq_pos_of_pos ht]
      have h2 : t ^ 2 + 1 ≤ ((γ 1 0 : ℤ) : ℝ) ^ 2 * t ^ 2 + (γ 1 1 : ℤ) ^ 2 := by
        nlinarith [sq_pos_of_pos ht]
      nlinarith [sq_pos_of_pos ht]
    rcases mul_eq_zero.mp hzero with ha | hc
    · have hbd : γ 0 1 * γ 1 1 = 0 := by
        have haR : ((γ 0 0 : ℤ) : ℝ) = 0 := by exact_mod_cast ha
        rw [haR, zero_mul, zero_mul, add_zero] at hnum
        exact_mod_cast hnum
      rw [ha, zero_mul, zero_sub] at hdet
      have hbc : γ 0 1 * γ 1 0 = -1 := by linarith
      have hbne : γ 0 1 ≠ 0 := by intro hb; rw [hb, zero_mul] at hbc; omega
      have hd : γ 1 1 = 0 := (mul_eq_zero.mp hbd).resolve_left hbne
      have hbc_cases : (γ 0 1 = -1 ∧ γ 1 0 = 1) ∨ (γ 0 1 = 1 ∧ γ 1 0 = -1) := by
        have : γ 0 1 * (-γ 1 0) = 1 := by linarith
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp this with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h1, by omega⟩
        · exact Or.inl ⟨h1, by omega⟩
      rcases hbc_cases with ⟨hb, hc'⟩ | ⟨hb, hc'⟩
      · right; right; left
        ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.S, ha, hb, hc', hd]
      · right; right; right
        ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.S, ha, hb, hc', hd]
    · have hbd : γ 0 1 * γ 1 1 = 0 := by
        have hcR : ((γ 1 0 : ℤ) : ℝ) = 0 := by exact_mod_cast hc
        rw [hcR, mul_zero, zero_mul, add_zero] at hnum
        exact_mod_cast hnum
      rw [hc, mul_zero, sub_zero] at hdet
      have hdne : γ 1 1 ≠ 0 := by intro hd; rw [hd, mul_zero] at hdet; omega
      have hb : γ 0 1 = 0 := (mul_eq_zero.mp hbd).resolve_right hdne
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨ha', hd'⟩ | ⟨ha', hd'⟩
      · left
        ext i j; fin_cases i <;> fin_cases j <;> simp [ha', hb, hc, hd']
      · right; left
        ext i j; fin_cases i <;> fin_cases j <;> simp [ha', hb, hc, hd']
  · rintro (rfl | rfl | rfl | rfl)
    · simp
    · rw [ModularGroup.SL_neg_smul]; simp
    · rw [UpperHalfPlane.modular_S_smul]
      change ((-(imPt t ht : ℂ))⁻¹).re = 0
      simp [imPt, inv_neg, Complex.inv_re]
    · rw [ModularGroup.SL_neg_smul, UpperHalfPlane.modular_S_smul]
      change ((-(imPt t ht : ℂ))⁻¹).re = 0
      simp [imPt, inv_neg, Complex.inv_re]

/-- **Two-line `Im > 1/2` Strip Theorem:** if `γ ∈ SL(2, ℤ)` and `s > 0` satisfy
`(γ • (i s)).im > 1/2`, then `(γ • (i s)).re ∈ ℤ`. -/
theorem sl2z_im_gt_half_re_int (γ : SL(2, ℤ)) {s : ℝ} (hs : 0 < s)
    (him : 1 / 2 < (γ • imPt s hs).im) :
    ∃ m : ℤ, (γ • imPt s hs).re = m := by
  obtain ⟨hDpos, hre, him_eq⟩ := sl2z_re_im_eq γ (imPt s hs)
  simp only [imPt_re, mul_zero, zero_add, imPt_im] at hre him_eq hDpos
  rw [him_eq] at him
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have hd := γ.2; rw [Matrix.det_fin_two] at hd; exact hd
  have hcd_zero : γ 1 0 * γ 1 1 = 0 := by
    by_contra hne
    have hc2 : (1 : ℝ) ≤ ((γ 1 0 : ℤ) : ℝ) ^ 2 := one_le_int_sq_real (left_ne_zero_of_mul hne)
    have hd2 : (1 : ℝ) ≤ ((γ 1 1 : ℤ) : ℝ) ^ 2 := one_le_int_sq_real (right_ne_zero_of_mul hne)
    have hDge : 2 * s ≤ ((γ 1 1 : ℤ) : ℝ) ^ 2 + ((γ 1 0 : ℤ) * s) ^ 2 := by
      nlinarith [sq_nonneg (s - 1), sq_pos_of_pos hs]
    have hlt : 2 * s > ((γ 1 1 : ℤ) : ℝ) ^ 2 + ((γ 1 0 : ℤ) * s) ^ 2 := by
      rw [lt_div_iff₀ hDpos] at him; linarith
    linarith
  rcases mul_eq_zero.mp hcd_zero with hc | hd
  · rw [hc, mul_zero, sub_zero] at hdet
    have hd2 : γ 1 1 * γ 1 1 = 1 := by
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
    refine ⟨γ 0 1 * γ 1 1, ?_⟩
    rw [hre]
    have hcR : ((γ 1 0 : ℤ) : ℝ) = 0 := by exact_mod_cast hc
    have hd2R : ((γ 1 1 : ℤ) : ℝ) ^ 2 = 1 := by rw [sq]; exact_mod_cast hd2
    simp [hcR, hd2R]
  · rw [hd, mul_zero, zero_sub] at hdet
    have hc2 : γ 1 0 * γ 1 0 = 1 := by
      have : γ 0 1 * (-γ 1 0) = 1 := by linarith
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp this with ⟨_, h⟩ | ⟨_, h⟩
      · have h' : γ 1 0 = -1 := by omega
        simp [h']
      · have h' : γ 1 0 = 1 := by omega
        simp [h']
    refine ⟨γ 0 0 * γ 1 0, ?_⟩
    rw [hre]
    have hdR : ((γ 1 1 : ℤ) : ℝ) = 0 := by exact_mod_cast hd
    have hc2R : ((γ 1 0 : ℤ) : ℝ) ^ 2 = 1 := by rw [sq]; exact_mod_cast hc2
    have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs.ne'
    simp only [hdR, mul_zero, zero_add, zero_pow two_ne_zero]
    rw [mul_pow, hc2R, one_mul]
    push_cast
    field_simp

/-- Corollary: if `τ.im > 1/2` and `τ.re ∉ ℤ`, then NO `SL(2, ℤ)` image of `τ` has integer real
part. -/
theorem sl2z_re_ne_int_of_im_gt_half {τ : ℍ} (him : 1 / 2 < τ.im)
    (hre : ∀ m : ℤ, τ.re ≠ m) (γ : SL(2, ℤ)) (m : ℤ) :
    (γ • τ).re ≠ m := by
  intro hm
  let g : SL(2, ℤ) := ModularGroup.T ^ (-m) * γ
  have hgre : (g • τ).re = 0 := by
    rw [mul_smul, UpperHalfPlane.modular_T_zpow_smul]
    change (((-m : ℤ) : ℝ) + (γ • τ : ℍ).re) = 0
    rw [hm]; push_cast; ring
  have hgim : 0 < (g • τ).im := (g • τ).im_pos
  have hgeq : g • τ = imPt (g • τ).im hgim := by
    apply UpperHalfPlane.ext
    apply Complex.ext
    · simpa [UpperHalfPlane.coe_re] using hgre
    · simp [UpperHalfPlane.coe_im]
  have hτeq : τ = g⁻¹ • imPt (g • τ).im hgim := by
    rw [← hgeq, inv_smul_smul]
  rw [hτeq] at him
  obtain ⟨k, hk⟩ := sl2z_im_gt_half_re_int g⁻¹ hgim him
  rw [← hτeq] at hk
  exact hre k hk

/-- Quantitative separation on the bent contour pieces: if `7/10 ≤ τ.im` and `|τ.re| ≤ 2/25`,
then every `SL(2, ℤ)` image `w = γ • τ` with `w.im ≥ 3/5` satisfies `dist(w.re, ℤ) ≤ 17/100`. -/
theorem sl2z_re_dist_int_of_im_ge {τ : ℍ} (him : 7 / 10 ≤ τ.im) (hre : |τ.re| ≤ 2 / 25)
    (γ : SL(2, ℤ)) (hw : 3 / 5 ≤ (γ • τ).im) :
    ∃ m : ℤ, |(γ • τ).re - m| ≤ 17 / 100 := by
  obtain ⟨hDpos, hre_eq, him_eq⟩ := sl2z_re_im_eq γ τ
  rw [him_eq] at hw
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have hd := γ.2; rw [Matrix.det_fin_two] at hd; exact hd
  have hdetR : ((γ 0 0 : ℤ) : ℝ) * (γ 1 1 : ℤ) - (γ 0 1 : ℤ) * (γ 1 0 : ℤ) = 1 := by
    exact_mod_cast hdet
  by_cases hc0 : γ 1 0 = 0
  · rw [hc0, mul_zero, sub_zero] at hdet
    have hd_cases : (γ 0 0 = 1 ∧ γ 1 1 = 1) ∨ (γ 0 0 = -1 ∧ γ 1 1 = -1) :=
      Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet
    refine ⟨γ 0 1 * γ 1 1, ?_⟩
    rw [hre_eq]
    have hcR : ((γ 1 0 : ℤ) : ℝ) = 0 := by exact_mod_cast hc0
    rcases hd_cases with ⟨ha, hd⟩ | ⟨ha, hd⟩
    · have hval : (((((γ 0 0 : ℤ) : ℝ) * τ.re + (γ 0 1 : ℤ)) *
          (((γ 1 0 : ℤ) : ℝ) * τ.re + (γ 1 1 : ℤ)) +
          ((γ 0 0 : ℤ) : ℝ) * (γ 1 0 : ℤ) * τ.im ^ 2) /
          ((((γ 1 0 : ℤ) : ℝ) * τ.re + (γ 1 1 : ℤ)) ^ 2 +
          (((γ 1 0 : ℤ) : ℝ) * τ.im) ^ 2) - ((γ 0 1 * γ 1 1 : ℤ) : ℝ)) = τ.re := by
        simp [ha, hd, hcR]
      rw [hval]; linarith
    · have hval : (((((γ 0 0 : ℤ) : ℝ) * τ.re + (γ 0 1 : ℤ)) *
          (((γ 1 0 : ℤ) : ℝ) * τ.re + (γ 1 1 : ℤ)) +
          ((γ 0 0 : ℤ) : ℝ) * (γ 1 0 : ℤ) * τ.im ^ 2) /
          ((((γ 1 0 : ℤ) : ℝ) * τ.re + (γ 1 1 : ℤ)) ^ 2 +
          (((γ 1 0 : ℤ) : ℝ) * τ.im) ^ 2) - ((γ 0 1 * γ 1 1 : ℤ) : ℝ)) = τ.re := by
        simp [ha, hd, hcR]
      rw [hval]; linarith
  · have hc_abs : |(γ 1 0 : ℤ)| = 1 := by
      by_contra hne1
      have hc2 : (2 : ℤ) ≤ |γ 1 0| := by
        have h1 : 1 ≤ |γ 1 0| := Int.one_le_abs hc0
        omega
      have hc2_int : (4 : ℤ) ≤ (γ 1 0) ^ 2 := by nlinarith [sq_abs (γ 1 0)]
      have hc2R : (4 : ℝ) ≤ ((γ 1 0 : ℤ) : ℝ) ^ 2 := by exact_mod_cast hc2_int
      have hDge : 4 * τ.im ^ 2 ≤
          ((γ 1 0 : ℤ) * τ.re + (γ 1 1 : ℤ)) ^ 2 + ((γ 1 0 : ℤ) * τ.im) ^ 2 := by
        nlinarith [sq_nonneg ((γ 1 0 : ℤ) * τ.re + (γ 1 1 : ℤ)), sq_pos_of_pos τ.im_pos]
      have hlt : 3 / 5 * (4 * τ.im ^ 2) ≤ τ.im := by
        rw [le_div_iff₀ hDpos] at hw; nlinarith
      nlinarith
    have hc2_int : (γ 1 0) ^ 2 = 1 := by nlinarith [sq_abs (γ 1 0), hc_abs]
    have hc2 : ((γ 1 0 : ℤ) : ℝ) ^ 2 = 1 := by exact_mod_cast hc2_int
    have hc_absR : |((γ 1 0 : ℤ) : ℝ)| = 1 := by
      rw [← Int.cast_abs, hc_abs, Int.cast_one]
    have hd0 : γ 1 1 = 0 := by
      by_contra hdne
      have hd1 : (1 : ℝ) ≤ |((γ 1 1 : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hdne
      have hcx_le : |((γ 1 0 : ℤ) : ℝ) * τ.re| ≤ 2 / 25 := by
        rw [abs_mul, hc_absR, one_mul]; exact hre
      have hlin : (23 / 25 : ℝ) ≤ |((γ 1 0 : ℤ) : ℝ) * τ.re + (γ 1 1 : ℤ)| := by
        have htri := abs_sub_abs_le_abs_sub ((γ 1 1 : ℤ) : ℝ) (-(((γ 1 0 : ℤ) : ℝ) * τ.re))
        rw [abs_neg, sub_neg_eq_add, add_comm] at htri
        linarith
      have hsq : (23 / 25 : ℝ) ^ 2 ≤ (((γ 1 0 : ℤ) : ℝ) * τ.re + (γ 1 1 : ℤ)) ^ 2 := by
        nlinarith [sq_abs (((γ 1 0 : ℤ) : ℝ) * τ.re + (γ 1 1 : ℤ))]
      have hDge : (23 / 25 : ℝ) ^ 2 + τ.im ^ 2 ≤
          ((γ 1 0 : ℤ) * τ.re + (γ 1 1 : ℤ)) ^ 2 + ((γ 1 0 : ℤ) * τ.im) ^ 2 := by
        rw [mul_pow, hc2, one_mul]; linarith
      rw [le_div_iff₀ hDpos] at hw
      nlinarith [sq_nonneg (τ.im - 23 / 25)]
    refine ⟨γ 0 0 * γ 1 0, ?_⟩
    rw [hre_eq]
    have hdR : ((γ 1 1 : ℤ) : ℝ) = 0 := by exact_mod_cast hd0
    have hbcR : ((γ 0 1 : ℤ) : ℝ) * (γ 1 0 : ℤ) = -1 := by
      rw [hdR, mul_zero, zero_sub] at hdetR; linarith
    have hD_eq : ((γ 1 0 : ℤ) * τ.re + (γ 1 1 : ℤ)) ^ 2 + ((γ 1 0 : ℤ) * τ.im) ^ 2 =
        τ.re ^ 2 + τ.im ^ 2 := by
      rw [hdR, add_zero, mul_pow, mul_pow, hc2, one_mul, one_mul]
    rw [hD_eq]
    have hnorm : (49 / 100 : ℝ) ≤ τ.re ^ 2 + τ.im ^ 2 := by nlinarith [sq_nonneg τ.re]
    have hdiff : (((γ 0 0 : ℤ) * τ.re + (γ 0 1 : ℤ)) * ((γ 1 0 : ℤ) * τ.re + (γ 1 1 : ℤ)) +
        (γ 0 0 : ℤ) * (γ 1 0 : ℤ) * τ.im ^ 2) / (τ.re ^ 2 + τ.im ^ 2) -
        ((γ 0 0 * γ 1 0 : ℤ) : ℝ) = -τ.re / (τ.re ^ 2 + τ.im ^ 2) := by
      rw [hdR, add_zero]; push_cast
      have hpos : τ.re ^ 2 + τ.im ^ 2 ≠ 0 := by linarith
      field_simp
      linear_combination τ.re * hbcR
    rw [hdiff, abs_div, abs_neg, abs_of_pos (by linarith : 0 < τ.re ^ 2 + τ.im ^ 2)]
    rw [div_le_iff₀ (by linarith : 0 < τ.re ^ 2 + τ.im ^ 2)]
    nlinarith

end ModularGeometry

/-! ### Section 3: Decoupled `3 × 3` representations `M_+`, `M_-`, convex-disk continuation,
and polynomial growth -/

section CocycleExtension

/-- `S` generator matrix for the `σ`-sector (`σ = 1` or `σ = -1`). -/
def matS (σ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![-σ, 0, 0; 0, 0, 1; 0, 1, 0]

/-- `T` generator matrix for the `σ`-sector (`σ = 1` or `σ = -1`). -/
def matT (σ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, 0; -1, 2, 0; 2, 0, σ]

/-- `T⁻¹` matrix for the `σ`-sector (`σ = 1` or `σ = -1`). -/
def matTInv (σ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![2, -1, 0; 1, 0, 0; -4 * σ, 2 * σ, σ]

lemma matS_mul_matS {σ : ℂ} (hσ : σ ^ 2 = 1) : matS σ * matS σ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matS, Matrix.mul_apply, Fin.sum_univ_three]
  linear_combination hσ

lemma matT_mul_matTInv {σ : ℂ} (hσ : σ ^ 2 = 1) : matT σ * matTInv σ = 1 := by
  have hσ' : σ * σ = 1 := by linear_combination hσ
  ext i j; fin_cases i <;> fin_cases j
  · simp [matT, matTInv, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [matT, matTInv, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [matT, matTInv, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [matT, matTInv, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [matT, matTInv, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [matT, matTInv, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [matT, matTInv, Matrix.mul_apply, Fin.sum_univ_three]; linear_combination -4 * hσ
  · simp [matT, matTInv, Matrix.mul_apply, Fin.sum_univ_three]; linear_combination 2 * hσ
  · simpa [matT, matTInv, Matrix.mul_apply, Fin.sum_univ_three] using hσ'

lemma matTInv_mul_matT {σ : ℂ} (hσ : σ ^ 2 = 1) : matTInv σ * matT σ = 1 := by
  have hσ' : σ * σ = 1 := by linear_combination hσ
  ext i j; fin_cases i <;> fin_cases j
  · simp [matT, matTInv, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [matT, matTInv, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [matT, matTInv, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [matT, matTInv, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [matT, matTInv, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [matT, matTInv, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [matT, matTInv, Matrix.mul_apply, Fin.sum_univ_three]; ring
  · simp [matT, matTInv, Matrix.mul_apply, Fin.sum_univ_three]; ring
  · simpa [matT, matTInv, Matrix.mul_apply, Fin.sum_univ_three] using hσ'

/-- Explicit `Sym²(ℂ²)` formula for the `+1`-sector representation `ρ_+ : SL(2, ℤ) →* GL₃(ℂ)`. -/
def rhoPosMat (γ : SL(2, ℤ)) : Matrix (Fin 3) (Fin 3) ℂ :=
  let a : ℂ := (γ 0 0 : ℤ); let b : ℂ := (γ 0 1 : ℤ)
  let c : ℂ := (γ 1 0 : ℤ); let d : ℂ := (γ 1 1 : ℤ)
  let P : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 1, 1, 0; 0, -1, 1]
  let Pi : Matrix (Fin 3) (Fin 3) ℂ := !![-1, 1, 0; 1, 0, 0; 1, 0, 1]
  let M : Matrix (Fin 3) (Fin 3) ℂ :=
    !![d * d, 2 * c * d, c * c; b * d, a * d + b * c, a * c; b * b, 2 * a * b, a * a]
  P * M * Pi

lemma rhoPosMat_one : rhoPosMat 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rhoPosMat]

lemma rhoPosMat_mul (g h : SL(2, ℤ)) : rhoPosMat (g * h) = rhoPosMat g * rhoPosMat h := by
  ext i j
  have hgh00 : ((g * h) 0 0 : ℤ) = g 0 0 * h 0 0 + g 0 1 * h 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hgh01 : ((g * h) 0 1 : ℤ) = g 0 0 * h 0 1 + g 0 1 * h 1 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hgh10 : ((g * h) 1 0 : ℤ) = g 1 0 * h 0 0 + g 1 1 * h 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hgh11 : ((g * h) 1 1 : ℤ) = g 1 0 * h 0 1 + g 1 1 * h 1 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [rhoPosMat, Matrix.mul_apply, Fin.sum_univ_three, hgh00, hgh01, hgh10, hgh11] <;> ring

lemma rhoPosMat_S : rhoPosMat ModularGroup.S = matS 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rhoPosMat, matS, ModularGroup.S]

lemma rhoPosMat_T : rhoPosMat ModularGroup.T = matT 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rhoPosMat, matT, ModularGroup.T]
  norm_num

/-- Entrywise quadratic bound for `rhoPosMat γ`: every entry has norm at most
`6 * (a² + b² + c² + d²)`. -/
lemma norm_rhoPosMat_entry_le (γ : SL(2, ℤ)) (i j : Fin 3) :
    ‖rhoPosMat γ i j‖ ≤
      6 * (((γ 0 0 : ℤ) : ℝ) ^ 2 + ((γ 0 1 : ℤ) : ℝ) ^ 2 +
        ((γ 1 0 : ℤ) : ℝ) ^ 2 + ((γ 1 1 : ℤ) : ℝ) ^ 2) := by
  set a : ℝ := ((γ 0 0 : ℤ) : ℝ); set b : ℝ := ((γ 0 1 : ℤ) : ℝ)
  set c : ℝ := ((γ 1 0 : ℤ) : ℝ); set d : ℝ := ((γ 1 1 : ℤ) : ℝ)
  have hxy : ∀ x y : ℝ, |x * y| ≤ (x ^ 2 + y ^ 2) / 2 := fun x y => by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]
  have hcast : ∀ r : ℝ, ‖(r : ℂ)‖ = |r| := fun r => by rw [Complex.norm_real, Real.norm_eq_abs]
  have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
  have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
  have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
  have hd2 : 0 ≤ d ^ 2 := sq_nonneg d
  have hab : |a * b| ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by linarith [hxy a b]
  have hac : |a * c| ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by linarith [hxy a c]
  have had : |a * d| ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by linarith [hxy a d]
  have hbc : |b * c| ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by linarith [hxy b c]
  have hbd : |b * d| ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by linarith [hxy b d]
  have hcd : |c * d| ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by linarith [hxy c d]
  have hca : ((γ 0 0 : ℤ) : ℂ) = (a : ℂ) := by simp [a]
  have hcb : ((γ 0 1 : ℤ) : ℂ) = (b : ℂ) := by simp [b]
  have hcc : ((γ 1 0 : ℤ) : ℂ) = (c : ℂ) := by simp [c]
  have hcd' : ((γ 1 1 : ℤ) : ℂ) = (d : ℂ) := by simp [d]
  fin_cases i <;> fin_cases j
  · have hE : rhoPosMat γ 0 0 = ((-(b * d) + (a * d + b * c) + a * c : ℝ) : ℂ) := by
      simp [rhoPosMat, hca, hcb, hcc, hcd']; ring
    change ‖rhoPosMat γ 0 0‖ ≤ _
    rw [hE, hcast]
    calc |-(b * d) + (a * d + b * c) + a * c|
        ≤ |-(b * d)| + |a * d + b * c| + |a * c| := by
          linarith [abs_add_le (-(b * d) + (a * d + b * c)) (a * c),
            abs_add_le (-(b * d)) (a * d + b * c)]
      _ ≤ |b * d| + (|a * d| + |b * c|) + |a * c| := by
          rw [abs_neg]; linarith [abs_add_le (a * d) (b * c)]
      _ ≤ 6 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by linarith
  · have hE : rhoPosMat γ 0 1 = ((b * d : ℝ) : ℂ) := by
      simp [rhoPosMat, hca, hcb, hcc, hcd']
    change ‖rhoPosMat γ 0 1‖ ≤ _
    rw [hE, hcast]; linarith
  · have hE : rhoPosMat γ 0 2 = ((a * c : ℝ) : ℂ) := by
      simp [rhoPosMat, hca, hcb, hcc, hcd']
    change ‖rhoPosMat γ 0 2‖ ≤ _
    rw [hE, hcast]; linarith
  · have hE : rhoPosMat γ 1 0 =
        ((-(d * d + b * d) + (2 * c * d + (a * d + b * c)) + (c * c + a * c) : ℝ) : ℂ) := by
      simp [rhoPosMat, hca, hcb, hcc, hcd']; ring
    change ‖rhoPosMat γ 1 0‖ ≤ _
    rw [hE, hcast]
    calc |-(d * d + b * d) + (2 * c * d + (a * d + b * c)) + (c * c + a * c)|
        ≤ |d * d| + |b * d| + 2 * |c * d| + |a * d| + |b * c| + |c * c| + |a * c| := by
          have h1' := abs_add_le (-(d * d + b * d) + (2 * c * d + (a * d + b * c))) (c * c + a * c)
          have h2' := abs_add_le (-(d * d + b * d)) (2 * c * d + (a * d + b * c))
          have h3' := abs_add_le (d * d) (b * d)
          have h4' := abs_add_le (2 * c * d) (a * d + b * c)
          have h5' := abs_add_le (a * d) (b * c)
          have h6' := abs_add_le (c * c) (a * c)
          rw [abs_neg] at h2'
          have h2cd : |2 * c * d| = 2 * |c * d| := by
            rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
      _ = d ^ 2 + |b * d| + 2 * |c * d| + |a * d| + |b * c| + c ^ 2 + |a * c| := by
          rw [← sq, abs_of_nonneg hd2, ← sq, abs_of_nonneg hc2]
      _ ≤ 6 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
          linarith [hxy b d, hxy c d, hxy a d, hxy b c, hxy a c]
  · have hE : rhoPosMat γ 1 1 = ((d * d + b * d : ℝ) : ℂ) := by
      simp [rhoPosMat, hca, hcb, hcc, hcd']
    change ‖rhoPosMat γ 1 1‖ ≤ _
    rw [hE, hcast]
    calc |d * d + b * d| ≤ |d * d| + |b * d| := abs_add_le _ _
      _ = d ^ 2 + |b * d| := by rw [← sq, abs_of_nonneg hd2]
      _ ≤ 6 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by linarith
  · have hE : rhoPosMat γ 1 2 = ((c * c + a * c : ℝ) : ℂ) := by
      simp [rhoPosMat, hca, hcb, hcc, hcd']
    change ‖rhoPosMat γ 1 2‖ ≤ _
    rw [hE, hcast]
    calc |c * c + a * c| ≤ |c * c| + |a * c| := abs_add_le _ _
      _ = c ^ 2 + |a * c| := by rw [← sq, abs_of_nonneg hc2]
      _ ≤ 6 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by linarith
  · have hE : rhoPosMat γ 2 0 =
        ((-(-(b * d) + b * b) + (-(a * d + b * c) + 2 * a * b) + (-(a * c) + a * a) : ℝ) : ℂ) := by
      simp [rhoPosMat, hca, hcb, hcc, hcd']; ring
    change ‖rhoPosMat γ 2 0‖ ≤ _
    rw [hE, hcast]
    calc |-(-(b * d) + b * b) + (-(a * d + b * c) + 2 * a * b) + (-(a * c) + a * a)|
        ≤ |b * d| + |b * b| + |a * d| + |b * c| + 2 * |a * b| + |a * c| + |a * a| := by
          have h1' := abs_add_le
            (-(-(b * d) + b * b) + (-(a * d + b * c) + 2 * a * b)) (-(a * c) + a * a)
          have h2' := abs_add_le (-(-(b * d) + b * b)) (-(a * d + b * c) + 2 * a * b)
          have h3' := abs_add_le (-(b * d)) (b * b)
          have h4' := abs_add_le (-(a * d + b * c)) (2 * a * b)
          have h5' := abs_add_le (a * d) (b * c)
          have h6' := abs_add_le (-(a * c)) (a * a)
          rw [abs_neg] at h2' h3' h4' h6'
          have h2ab : |2 * a * b| = 2 * |a * b| := by
            rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
      _ = |b * d| + b ^ 2 + |a * d| + |b * c| + 2 * |a * b| + |a * c| + a ^ 2 := by
          rw [← sq, abs_of_nonneg hb2, ← sq, abs_of_nonneg ha2]
      _ ≤ 6 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
          linarith [hxy b d, hxy a d, hxy b c, hxy a b, hxy a c]
  · have hE : rhoPosMat γ 2 1 = ((-(b * d) + b * b : ℝ) : ℂ) := by
      simp [rhoPosMat, hca, hcb, hcc, hcd']
    change ‖rhoPosMat γ 2 1‖ ≤ _
    rw [hE, hcast]
    calc |-(b * d) + b * b| ≤ |b * d| + |b * b| := by
          have := abs_add_le (-(b * d)) (b * b); rwa [abs_neg] at this
      _ = |b * d| + b ^ 2 := by rw [← sq, abs_of_nonneg hb2]
      _ ≤ 6 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by linarith
  · have hE : rhoPosMat γ 2 2 = ((-(a * c) + a * a : ℝ) : ℂ) := by
      simp [rhoPosMat, hca, hcb, hcc, hcd']
    change ‖rhoPosMat γ 2 2‖ ≤ _
    rw [hE, hcast]
    calc |-(a * c) + a * a| ≤ |a * c| + |a * a| := by
          have := abs_add_le (-(a * c)) (a * a); rwa [abs_neg] at this
      _ = |a * c| + a ^ 2 := by rw [← sq, abs_of_nonneg ha2]
      _ ≤ 6 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by linarith

/-- Basis-change matrix `Q` block-triangularizing `M_-`. -/
def matQNeg : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 1, 1, 0; 1, 0, 1]

/-- Inverse of `matQNeg`. -/
def matQNegInv : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; -1, 1, 0; -1, 0, 1]

lemma matQNeg_mul_inv : matQNeg * matQNegInv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matQNeg, matQNegInv, Matrix.mul_apply, Fin.sum_univ_three]

lemma matQNegInv_mul : matQNegInv * matQNeg = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matQNeg, matQNegInv, Matrix.mul_apply, Fin.sum_univ_three]

/-- Predicate characterizing the `6`-element finite group `G₆ ⊂ GL₂(ℂ)` generated by
`![![1, 0], ![-1, -1]]` and `![![0, 1], ![1, 0]]`, appearing as the lower-right `2 × 2` block of
`matQNegInv * M * matQNeg` in the `-1` sector. -/
def IsG6Block (M : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  M 0 0 = 1 ∧ M 1 0 = 0 ∧ M 2 0 = 0 ∧
  ( (M 1 1 = 1 ∧ M 1 2 = 0 ∧ M 2 1 = 0 ∧ M 2 2 = 1) ∨
    (M 1 1 = 0 ∧ M 1 2 = 1 ∧ M 2 1 = 1 ∧ M 2 2 = 0) ∨
    (M 1 1 = 1 ∧ M 1 2 = 0 ∧ M 2 1 = -1 ∧ M 2 2 = -1) ∨
    (M 1 1 = -1 ∧ M 1 2 = -1 ∧ M 2 1 = 1 ∧ M 2 2 = 0) ∨
    (M 1 1 = 0 ∧ M 1 2 = 1 ∧ M 2 1 = -1 ∧ M 2 2 = -1) ∨
    (M 1 1 = -1 ∧ M 1 2 = -1 ∧ M 2 1 = 0 ∧ M 2 2 = 1) )

lemma isG6Block_one : IsG6Block (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  refine ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Left multiplication by `Q⁻¹ S_- Q` preserves `IsG6Block` and preserves `‖M 0 1‖ + ‖M 0 2‖`. -/
lemma isG6Block_S_mul {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : IsG6Block M) :
    let N := (matQNegInv * matS (-1) * matQNeg) * M
    IsG6Block N ∧ ‖N 0 1‖ + ‖N 0 2‖ = ‖M 0 1‖ + ‖M 0 2‖ := by
  let B : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 0, 1; 0, 1, 0]
  have hS : matQNegInv * matS (-1) * matQNeg = B := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, matQNegInv, matS, matQNeg, Matrix.mul_apply, Fin.sum_univ_three]
  dsimp only
  rw [hS]
  rcases hM with ⟨h00, h10, h20, hcases⟩
  have hB0 : ∀ j, (B * M) 0 j = M 0 j := fun j => by
    simp [B, Matrix.mul_apply, Fin.sum_univ_three]
  have hB1 : ∀ j, (B * M) 1 j = M 2 j := fun j => by
    simp [B, Matrix.mul_apply, Fin.sum_univ_three]
  have hB2 : ∀ j, (B * M) 2 j = M 1 j := fun j => by
    simp [B, Matrix.mul_apply, Fin.sum_univ_three]
  constructor
  · refine ⟨by rw [hB0, h00], by rw [hB1, h20], by rw [hB2, h10], ?_⟩
    rcases hcases with ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩
    · exact Or.inr (Or.inl ⟨by rw [hB1, c], by rw [hB1, d], by rw [hB2, a], by rw [hB2, b]⟩)
    · exact Or.inl ⟨by rw [hB1, c], by rw [hB1, d], by rw [hB2, a], by rw [hB2, b]⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by rw [hB1, c], by rw [hB1, d], by rw [hB2, a], by rw [hB2, b]⟩)))
    · exact Or.inr (Or.inr (Or.inl
        ⟨by rw [hB1, c], by rw [hB1, d], by rw [hB2, a], by rw [hB2, b]⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨by rw [hB1, c], by rw [hB1, d], by rw [hB2, a], by rw [hB2, b]⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by rw [hB1, c], by rw [hB1, d], by rw [hB2, a], by rw [hB2, b]⟩))))
  · rw [hB0, hB0]

/-- Left multiplication by `Q⁻¹ T_- Q` preserves `IsG6Block` and adds at most `2` to
`‖M 0 1‖ + ‖M 0 2‖`. -/
lemma isG6Block_T_mul {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : IsG6Block M) :
    let N := (matQNegInv * matT (-1) * matQNeg) * M
    IsG6Block N ∧ ‖N 0 1‖ + ‖N 0 2‖ ≤ ‖M 0 1‖ + ‖M 0 2‖ + 2 := by
  let B : Matrix (Fin 3) (Fin 3) ℂ := !![1, 1, 0; 0, 1, 0; 0, -1, -1]
  have hT : matQNegInv * matT (-1) * matQNeg = B := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, matQNegInv, matT, matQNeg, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  dsimp only
  rw [hT]
  rcases hM with ⟨h00, h10, h20, hcases⟩
  have hB0 : ∀ j, (B * M) 0 j = M 0 j + M 1 j := fun j => by
    simp [B, Matrix.mul_apply, Fin.sum_univ_three]
  have hB1 : ∀ j, (B * M) 1 j = M 1 j := fun j => by
    simp [B, Matrix.mul_apply, Fin.sum_univ_three]
  have hB2 : ∀ j, (B * M) 2 j = -M 1 j - M 2 j := fun j => by
    simp [B, Matrix.mul_apply, Fin.sum_univ_three]; ring
  have hrow1 : ‖M 1 1‖ + ‖M 1 2‖ ≤ 2 := by
    rcases hcases with ⟨a,b,_,_⟩ | ⟨a,b,_,_⟩ | ⟨a,b,_,_⟩ | ⟨a,b,_,_⟩ | ⟨a,b,_,_⟩ | ⟨a,b,_,_⟩ <;>
      simp [a, b] <;> norm_num
  constructor
  · refine ⟨by rw [hB0, h00, h10, add_zero], by rw [hB1, h10],
        by rw [hB2, h10, h20]; ring, ?_⟩
    rcases hcases with ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩
    · exact Or.inr (Or.inr (Or.inl
        ⟨by rw [hB1, a], by rw [hB1, b], by rw [hB2, a, c]; ring, by rw [hB2, b, d]; ring⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by rw [hB1, a], by rw [hB1, b], by rw [hB2, a, c]; ring, by rw [hB2, b, d]; ring⟩))))
    · exact Or.inl
        ⟨by rw [hB1, a], by rw [hB1, b], by rw [hB2, a, c]; ring, by rw [hB2, b, d]; ring⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨by rw [hB1, a], by rw [hB1, b], by rw [hB2, a, c]; ring, by rw [hB2, b, d]; ring⟩))))
    · exact Or.inr (Or.inl
        ⟨by rw [hB1, a], by rw [hB1, b], by rw [hB2, a, c]; ring, by rw [hB2, b, d]; ring⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by rw [hB1, a], by rw [hB1, b], by rw [hB2, a, c]; ring, by rw [hB2, b, d]; ring⟩)))
  · rw [hB0, hB0]
    linarith [norm_add_le (M 0 1) (M 1 1), norm_add_le (M 0 2) (M 1 2)]

/-- Left multiplication by `Q⁻¹ T_-⁻¹ Q` preserves `IsG6Block` and adds at most `2` to
`‖M 0 1‖ + ‖M 0 2‖`. -/
lemma isG6Block_TInv_mul {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : IsG6Block M) :
    let N := (matQNegInv * matTInv (-1) * matQNeg) * M
    IsG6Block N ∧ ‖N 0 1‖ + ‖N 0 2‖ ≤ ‖M 0 1‖ + ‖M 0 2‖ + 2 := by
  let B : Matrix (Fin 3) (Fin 3) ℂ := !![1, -1, 0; 0, 1, 0; 0, -1, -1]
  have hTi : matQNegInv * matTInv (-1) * matQNeg = B := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, matQNegInv, matTInv, matQNeg, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  dsimp only
  rw [hTi]
  rcases hM with ⟨h00, h10, h20, hcases⟩
  have hB0 : ∀ j, (B * M) 0 j = M 0 j - M 1 j := fun j => by
    simp [B, Matrix.mul_apply, Fin.sum_univ_three]; ring
  have hB1 : ∀ j, (B * M) 1 j = M 1 j := fun j => by
    simp [B, Matrix.mul_apply, Fin.sum_univ_three]
  have hB2 : ∀ j, (B * M) 2 j = -M 1 j - M 2 j := fun j => by
    simp [B, Matrix.mul_apply, Fin.sum_univ_three]; ring
  have hrow1 : ‖M 1 1‖ + ‖M 1 2‖ ≤ 2 := by
    rcases hcases with ⟨a,b,_,_⟩ | ⟨a,b,_,_⟩ | ⟨a,b,_,_⟩ | ⟨a,b,_,_⟩ | ⟨a,b,_,_⟩ | ⟨a,b,_,_⟩ <;>
      simp [a, b] <;> norm_num
  constructor
  · refine ⟨by rw [hB0, h00, h10, sub_zero], by rw [hB1, h10],
        by rw [hB2, h10, h20]; ring, ?_⟩
    rcases hcases with ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩
    · exact Or.inr (Or.inr (Or.inl
        ⟨by rw [hB1, a], by rw [hB1, b], by rw [hB2, a, c]; ring, by rw [hB2, b, d]; ring⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by rw [hB1, a], by rw [hB1, b], by rw [hB2, a, c]; ring, by rw [hB2, b, d]; ring⟩))))
    · exact Or.inl
        ⟨by rw [hB1, a], by rw [hB1, b], by rw [hB2, a, c]; ring, by rw [hB2, b, d]; ring⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨by rw [hB1, a], by rw [hB1, b], by rw [hB2, a, c]; ring, by rw [hB2, b, d]; ring⟩))))
    · exact Or.inr (Or.inl
        ⟨by rw [hB1, a], by rw [hB1, b], by rw [hB2, a, c]; ring, by rw [hB2, b, d]; ring⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by rw [hB1, a], by rw [hB1, b], by rw [hB2, a, c]; ring, by rw [hB2, b, d]; ring⟩)))
  · rw [hB0, hB0]
    linarith [norm_sub_le (M 0 1) (M 1 1), norm_sub_le (M 0 2) (M 1 2)]

/-- Entry bound for `matQNeg * M * matQNegInv` when `IsG6Block M`. -/
lemma norm_conj_of_isG6Block {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : IsG6Block M)
    (i j : Fin 3) :
    ‖(matQNeg * M * matQNegInv) i j‖ ≤ 3 * (1 + ‖M 0 1‖ + ‖M 0 2‖) := by
  rcases hM with ⟨h00, h10, h20, hcases⟩
  have h11 : ‖M 1 1‖ ≤ 1 := by
    rcases hcases with ⟨a,_,_,_⟩ | ⟨a,_,_,_⟩ | ⟨a,_,_,_⟩ | ⟨a,_,_,_⟩ | ⟨a,_,_,_⟩ | ⟨a,_,_,_⟩ <;>
      simp [a]
  have h12 : ‖M 1 2‖ ≤ 1 := by
    rcases hcases with ⟨_,b,_,_⟩ | ⟨_,b,_,_⟩ | ⟨_,b,_,_⟩ | ⟨_,b,_,_⟩ | ⟨_,b,_,_⟩ | ⟨_,b,_,_⟩ <;>
      simp [b]
  have h21 : ‖M 2 1‖ ≤ 1 := by
    rcases hcases with ⟨_,_,c,_⟩ | ⟨_,_,c,_⟩ | ⟨_,_,c,_⟩ | ⟨_,_,c,_⟩ | ⟨_,_,c,_⟩ | ⟨_,_,c,_⟩ <;>
      simp [c]
  have h22 : ‖M 2 2‖ ≤ 1 := by
    rcases hcases with ⟨_,_,_,d⟩ | ⟨_,_,_,d⟩ | ⟨_,_,_,d⟩ | ⟨_,_,_,d⟩ | ⟨_,_,_,d⟩ | ⟨_,_,_,d⟩ <;>
      simp [d]
  have hnn1 : 0 ≤ ‖M 0 1‖ := norm_nonneg _
  have hnn2 : 0 ≤ ‖M 0 2‖ := norm_nonneg _
  have hQM0 : ∀ k, (matQNeg * M) 0 k = M 0 k := fun k => by
    simp [matQNeg, Matrix.mul_apply, Fin.sum_univ_three]
  have hQM1 : ∀ k, (matQNeg * M) 1 k = M 0 k + M 1 k := fun k => by
    simp [matQNeg, Matrix.mul_apply, Fin.sum_univ_three]
  have hQM2 : ∀ k, (matQNeg * M) 2 k = M 0 k + M 2 k := fun k => by
    simp [matQNeg, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j
  · have hE : (matQNeg * M * matQNegInv) 0 0 = 1 + -(M 0 1) + -(M 0 2) := by
      simp [matQNegInv, Matrix.mul_apply, Fin.sum_univ_three, hQM0, h00]
    change ‖(matQNeg * M * matQNegInv) 0 0‖ ≤ _
    rw [hE]
    calc ‖1 + -(M 0 1) + -(M 0 2)‖ ≤ ‖(1 : ℂ)‖ + ‖-(M 0 1)‖ + ‖-(M 0 2)‖ := by
          linarith [norm_add_le (1 + -(M 0 1)) (-(M 0 2)), norm_add_le (1 : ℂ) (-(M 0 1))]
      _ = 1 + ‖M 0 1‖ + ‖M 0 2‖ := by simp
      _ ≤ 3 * (1 + ‖M 0 1‖ + ‖M 0 2‖) := by linarith
  · have hE : (matQNeg * M * matQNegInv) 0 1 = M 0 1 := by
      simp [matQNegInv, Matrix.mul_apply, Fin.sum_univ_three, hQM0]
    change ‖(matQNeg * M * matQNegInv) 0 1‖ ≤ _
    rw [hE]; linarith
  · have hE : (matQNeg * M * matQNegInv) 0 2 = M 0 2 := by
      simp [matQNegInv, Matrix.mul_apply, Fin.sum_univ_three, hQM0]
    change ‖(matQNeg * M * matQNegInv) 0 2‖ ≤ _
    rw [hE]; linarith
  · have hE : (matQNeg * M * matQNegInv) 1 0 = 1 + -(M 0 1 + M 1 1) + -(M 0 2 + M 1 2) := by
      simp [matQNegInv, Matrix.mul_apply, Fin.sum_univ_three, hQM1, h00, h10]
    change ‖(matQNeg * M * matQNegInv) 1 0‖ ≤ _
    rw [hE]
    calc ‖1 + -(M 0 1 + M 1 1) + -(M 0 2 + M 1 2)‖
        ≤ ‖(1 : ℂ)‖ + ‖-(M 0 1 + M 1 1)‖ + ‖-(M 0 2 + M 1 2)‖ := by
          linarith [norm_add_le (1 + -(M 0 1 + M 1 1)) (-(M 0 2 + M 1 2)),
            norm_add_le (1 : ℂ) (-(M 0 1 + M 1 1))]
      _ ≤ 1 + (‖M 0 1‖ + ‖M 1 1‖) + (‖M 0 2‖ + ‖M 1 2‖) := by
          rw [norm_one, norm_neg, norm_neg]
          linarith [norm_add_le (M 0 1) (M 1 1), norm_add_le (M 0 2) (M 1 2)]
      _ ≤ 3 * (1 + ‖M 0 1‖ + ‖M 0 2‖) := by linarith
  · have hE : (matQNeg * M * matQNegInv) 1 1 = M 0 1 + M 1 1 := by
      simp [matQNegInv, Matrix.mul_apply, Fin.sum_univ_three, hQM1]
    change ‖(matQNeg * M * matQNegInv) 1 1‖ ≤ _
    rw [hE]; linarith [norm_add_le (M 0 1) (M 1 1)]
  · have hE : (matQNeg * M * matQNegInv) 1 2 = M 0 2 + M 1 2 := by
      simp [matQNegInv, Matrix.mul_apply, Fin.sum_univ_three, hQM1]
    change ‖(matQNeg * M * matQNegInv) 1 2‖ ≤ _
    rw [hE]; linarith [norm_add_le (M 0 2) (M 1 2)]
  · have hE : (matQNeg * M * matQNegInv) 2 0 = 1 + -(M 0 1 + M 2 1) + -(M 0 2 + M 2 2) := by
      simp [matQNegInv, Matrix.mul_apply, Fin.sum_univ_three, hQM2, h00, h20]
    change ‖(matQNeg * M * matQNegInv) 2 0‖ ≤ _
    rw [hE]
    calc ‖1 + -(M 0 1 + M 2 1) + -(M 0 2 + M 2 2)‖
        ≤ ‖(1 : ℂ)‖ + ‖-(M 0 1 + M 2 1)‖ + ‖-(M 0 2 + M 2 2)‖ := by
          linarith [norm_add_le (1 + -(M 0 1 + M 2 1)) (-(M 0 2 + M 2 2)),
            norm_add_le (1 : ℂ) (-(M 0 1 + M 2 1))]
      _ ≤ 1 + (‖M 0 1‖ + ‖M 2 1‖) + (‖M 0 2‖ + ‖M 2 2‖) := by
          rw [norm_one, norm_neg, norm_neg]
          linarith [norm_add_le (M 0 1) (M 2 1), norm_add_le (M 0 2) (M 2 2)]
      _ ≤ 3 * (1 + ‖M 0 1‖ + ‖M 0 2‖) := by linarith
  · have hE : (matQNeg * M * matQNegInv) 2 1 = M 0 1 + M 2 1 := by
      simp [matQNegInv, Matrix.mul_apply, Fin.sum_univ_three, hQM2]
    change ‖(matQNeg * M * matQNegInv) 2 1‖ ≤ _
    rw [hE]; linarith [norm_add_le (M 0 1) (M 2 1)]
  · have hE : (matQNeg * M * matQNegInv) 2 2 = M 0 2 + M 2 2 := by
      simp [matQNegInv, Matrix.mul_apply, Fin.sum_univ_three, hQM2]
    change ‖(matQNeg * M * matQNegInv) 2 2‖ ≤ _
    rw [hE]; linarith [norm_add_le (M 0 2) (M 2 2)]

/-- `T`-cocycle inhomogeneity vector at `τ : ℍ` built from `E : ℍ → ℂ` of weight `k`, sign `σ`. -/
def cocycleTVec (k : ℕ) (σ : ℂ) (E : ℍ → ℂ) (τ : ℍ) : Fin 3 → ℂ :=
  ![0, 0, -2 * σ * E τ + ((τ : ℂ) ^ k)⁻¹ * E ((-1 : ℝ) +ᵥ (ModularGroup.S • τ))]

/-- `S`-cocycle inhomogeneity vector at `τ : ℍ` built from `E : ℍ → ℂ`. -/
def cocycleSVec (E : ℍ → ℂ) (τ : ℍ) : Fin 3 → ℂ :=
  ![E τ, 0, 0]

/-- Nonnegative-shift helper for `transportT`. -/
def transportTNat (k : ℕ) (σ : ℂ) (E : ℍ → ℂ) : ℕ → ℍ → (Fin 3 → ℂ) → (Fin 3 → ℂ)
  | 0, _, v => v
  | n + 1, τ, v =>
      matT σ *ᵥ transportTNat k σ E n ((-1 : ℝ) +ᵥ τ) v + cocycleTVec k σ E ((-1 : ℝ) +ᵥ τ)

/-- Negative-shift helper for `transportT` (`Int.negSucc n` represents `-(n + 1)`). -/
def transportTNeg (k : ℕ) (σ : ℂ) (E : ℍ → ℂ) : ℕ → ℍ → (Fin 3 → ℂ) → (Fin 3 → ℂ)
  | 0, τ, v => matTInv σ *ᵥ (v - cocycleTVec k σ E τ)
  | n + 1, τ, v =>
      matTInv σ *ᵥ (transportTNeg k σ E n ((1 : ℝ) +ᵥ τ) v - cocycleTVec k σ E τ)

/-- Iterated `T^m` affine cocycle transport of a vector `v : Fin 3 → ℂ` from `(-m : ℝ) +ᵥ τ` to `τ`.
When `U` satisfies `U(z + 1) = matT σ *ᵥ U z + cocycleTVec k σ E z`, we have
`U τ = transportT k σ E m τ (U ((-m : ℝ) +ᵥ τ))`. -/
def transportT (k : ℕ) (σ : ℂ) (E : ℍ → ℂ) : ℤ → ℍ → (Fin 3 → ℂ) → (Fin 3 → ℂ)
  | Int.ofNat n => transportTNat k σ E n
  | Int.negSucc n => transportTNeg k σ E n

lemma transportT_eq_of_cocycle {k : ℕ} {σ : ℂ} (hσ : σ ^ 2 = 1) {E : ℍ → ℂ}
    {U : ℍ → Fin 3 → ℂ} {h : ℝ}
    (hT : ∀ τ : ℍ, h < τ.im → U ((1 : ℝ) +ᵥ τ) = matT σ *ᵥ U τ + cocycleTVec k σ E τ) :
    ∀ (m : ℤ) (τ : ℍ), h < τ.im →
      transportT k σ E m τ (U ((-m : ℝ) +ᵥ τ)) = U τ := by
  intro m
  cases m with
  | ofNat n =>
    induction n with
    | zero =>
      intro τ _
      change U ((-(0 : ℤ) : ℝ) +ᵥ τ) = U τ
      simp
    | succ n ih =>
      intro τ hτ
      have hτ1 : h < ((-1 : ℝ) +ᵥ τ).im := by simpa [UpperHalfPlane.vadd_im] using hτ
      have hv : (-(Int.ofNat (n + 1) : ℤ) : ℝ) +ᵥ τ =
          (-(Int.ofNat n : ℤ) : ℝ) +ᵥ ((-1 : ℝ) +ᵥ τ) := by
        rw [vadd_vadd]; congr 1
        simp only [Int.ofNat_eq_natCast]; push_cast; ring
      change matT σ *ᵥ transportT k σ E (Int.ofNat n) ((-1 : ℝ) +ᵥ τ)
        (U ((-(Int.ofNat (n + 1) : ℤ) : ℝ) +ᵥ τ)) + cocycleTVec k σ E ((-1 : ℝ) +ᵥ τ) = U τ
      rw [hv, ih ((-1 : ℝ) +ᵥ τ) hτ1]
      have hstep := hT ((-1 : ℝ) +ᵥ τ) hτ1
      rw [vadd_vadd, add_neg_cancel, zero_vadd] at hstep
      exact hstep.symm
  | negSucc n =>
    induction n with
    | zero =>
      intro τ hτ
      change matTInv σ *ᵥ (U ((-(Int.negSucc 0 : ℤ) : ℝ) +ᵥ τ) - cocycleTVec k σ E τ) = U τ
      have hcast : (-(Int.negSucc 0 : ℤ) : ℝ) = (1 : ℝ) := by norm_num
      rw [hcast, hT τ hτ, add_sub_cancel_right, Matrix.mulVec_mulVec, matTInv_mul_matT hσ,
        Matrix.one_mulVec]
    | succ n ih =>
      intro τ hτ
      have hτ1 : h < ((1 : ℝ) +ᵥ τ).im := by simpa [UpperHalfPlane.vadd_im] using hτ
      have hv : (-(Int.negSucc (n + 1) : ℤ) : ℝ) +ᵥ τ =
          (-(Int.negSucc n : ℤ) : ℝ) +ᵥ ((1 : ℝ) +ᵥ τ) := by
        rw [vadd_vadd]; congr 1; push_cast; ring
      change matTInv σ *ᵥ (transportT k σ E (Int.negSucc n) ((1 : ℝ) +ᵥ τ)
        (U ((-(Int.negSucc (n + 1) : ℤ) : ℝ) +ᵥ τ)) - cocycleTVec k σ E τ) = U τ
      rw [hv, ih ((1 : ℝ) +ᵥ τ) hτ1, hT τ hτ, add_sub_cancel_right, Matrix.mulVec_mulVec,
        matTInv_mul_matT hσ, Matrix.one_mulVec]

lemma differentiableOn_cocycleTVec {k : ℕ} {σ : ℂ} {E : ℍ → ℂ}
    (hE : DifferentiableOn ℂ (E ∘ UpperHalfPlane.ofComplex) upperHalfPlaneSet) (i : Fin 3) :
    DifferentiableOn ℂ (fun w : ℂ => cocycleTVec k σ E (UpperHalfPlane.ofComplex w) i)
      upperHalfPlaneSet := by
  fin_cases i
  · exact differentiableOn_const 0
  · exact differentiableOn_const 0
  · have hE2 : DifferentiableOn ℂ (fun w : ℂ => -2 * σ * E (UpperHalfPlane.ofComplex w))
        upperHalfPlaneSet := (differentiableOn_const _).mul hE
    have hpow : DifferentiableOn ℂ (fun w : ℂ => (w ^ k)⁻¹) upperHalfPlaneSet := by
      intro w hw
      have hw0 : w ≠ 0 := fun h => by simp [upperHalfPlaneSet, h] at hw
      exact ((differentiableAt_id.pow k).inv (pow_ne_zero k hw0)).differentiableWithinAt
    have hmap : Set.MapsTo (fun w : ℂ => (-1 : ℂ) - w⁻¹) upperHalfPlaneSet upperHalfPlaneSet := by
      intro w hw
      change 0 < ((-1 : ℂ) - w⁻¹).im
      have : ((-1 : ℂ) - w⁻¹).im = w.im / Complex.normSq w := by
        simp [Complex.inv_im]; ring
      rw [this]
      exact div_pos hw (Complex.normSq_pos.mpr fun h => by simp [h] at hw)
    have hmap_diff : DifferentiableOn ℂ (fun w : ℂ => (-1 : ℂ) - w⁻¹) upperHalfPlaneSet := by
      intro w hw
      have hw0 : w ≠ 0 := fun h => by simp [upperHalfPlaneSet, h] at hw
      exact ((differentiableAt_const _).sub (differentiableAt_id.inv hw0)).differentiableWithinAt
    have hcomp : DifferentiableOn ℂ (fun w : ℂ => E (UpperHalfPlane.ofComplex ((-1 : ℂ) - w⁻¹)))
        upperHalfPlaneSet := hE.comp hmap_diff hmap
    refine (hE2.add (hpow.mul hcomp)).congr fun w hw => ?_
    have hof : (UpperHalfPlane.ofComplex w : ℂ) = w := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
    have hof2 : (UpperHalfPlane.ofComplex ((-1 : ℂ) - w⁻¹) : ℂ) = -1 - w⁻¹ := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hmap hw)]
    have harg : (-1 : ℝ) +ᵥ (ModularGroup.S • UpperHalfPlane.ofComplex w) =
        UpperHalfPlane.ofComplex ((-1 : ℂ) - w⁻¹) := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.coe_vadd, UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, hof, hof2]
      simp [inv_neg, sub_eq_add_neg]
    change -2 * σ * E (UpperHalfPlane.ofComplex w) +
      ((UpperHalfPlane.ofComplex w : ℂ) ^ k)⁻¹ *
        E ((-1 : ℝ) +ᵥ (ModularGroup.S • UpperHalfPlane.ofComplex w)) = _
    rw [hof, harg]; rfl

lemma differentiableOn_transportT {k : ℕ} {σ : ℂ} {E : ℍ → ℂ}
    (hE : DifferentiableOn ℂ (E ∘ UpperHalfPlane.ofComplex) upperHalfPlaneSet)
    {s : Set ℂ} (hs : s ⊆ upperHalfPlaneSet) :
    ∀ (m : ℤ) {V : ℍ → Fin 3 → ℂ},
      (∀ i : Fin 3, DifferentiableOn ℂ (fun w : ℂ => V (UpperHalfPlane.ofComplex w) i)
        ((fun w : ℂ => w - (m : ℂ)) '' s)) →
      ∀ i : Fin 3, DifferentiableOn ℂ
        (fun w : ℂ => transportT k σ E m (UpperHalfPlane.ofComplex w)
          (V ((-m : ℝ) +ᵥ UpperHalfPlane.ofComplex w)) i) s := by
  intro m
  have hshift_eq : ∀ (r : ℝ) (w : ℂ), 0 < w.im →
      (r : ℝ) +ᵥ UpperHalfPlane.ofComplex w = UpperHalfPlane.ofComplex (w + (r : ℂ)) := by
    intro r w hw
    apply UpperHalfPlane.ext
    have hw' : 0 < (w + (r : ℂ)).im := by simpa using hw
    simp only [UpperHalfPlane.coe_vadd, UpperHalfPlane.ofComplex_apply_of_im_pos hw,
      UpperHalfPlane.ofComplex_apply_of_im_pos hw', UpperHalfPlane.coe_mk]
    ring
  cases m with
  | ofNat n =>
    induction n generalizing s with
    | zero =>
      intro V hV i
      have hs0 : (fun w : ℂ => w - ((Int.ofNat 0 : ℤ) : ℂ)) '' s = s := by simp
      rw [hs0] at hV
      refine (hV i).congr fun w hw => ?_
      change V ((-(0 : ℤ) : ℝ) +ᵥ UpperHalfPlane.ofComplex w) i = _
      simp
    | succ n ih =>
      intro V hV i
      let s1 : Set ℂ := (fun w : ℂ => w - 1) '' s
      have hs1 : s1 ⊆ upperHalfPlaneSet := by
        rintro _ ⟨w, hw, rfl⟩
        change 0 < (w - 1).im
        simpa using hs hw
      have hV1 : ∀ j : Fin 3, DifferentiableOn ℂ (fun w : ℂ => V (UpperHalfPlane.ofComplex w) j)
          ((fun w : ℂ => w - ((Int.ofNat n : ℤ) : ℂ)) '' s1) := by
        intro j
        have hEq : (fun w : ℂ => w - ((Int.ofNat n : ℤ) : ℂ)) '' s1 =
            (fun w : ℂ => w - ((Int.ofNat (n + 1) : ℤ) : ℂ)) '' s := by
          ext z; constructor
          · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
            refine ⟨w, hw, ?_⟩
            simp only [Int.ofNat_eq_natCast]; push_cast; ring
          · rintro ⟨w, hw, rfl⟩
            refine ⟨w - 1, ⟨w, hw, rfl⟩, ?_⟩
            simp only [Int.ofNat_eq_natCast]; push_cast; ring
        rw [hEq]; exact hV j
      have hrec := ih hs1 hV1
      have hcomp : ∀ j : Fin 3, DifferentiableOn ℂ
          (fun w : ℂ => transportT k σ E (Int.ofNat n) (UpperHalfPlane.ofComplex (w - 1))
            (V ((-(Int.ofNat n : ℤ) : ℝ) +ᵥ UpperHalfPlane.ofComplex (w - 1))) j) s := fun j =>
        (hrec j).comp (differentiableOn_id.sub (differentiableOn_const 1))
          (fun w hw => ⟨w, hw, rfl⟩)
      have hET : DifferentiableOn ℂ
          (fun w : ℂ => cocycleTVec k σ E (UpperHalfPlane.ofComplex (w - 1)) i) s :=
        (differentiableOn_cocycleTVec hE i).comp
          (differentiableOn_id.sub (differentiableOn_const 1))
          (fun w hw => hs1 ⟨w, hw, rfl⟩)
      have hlin : DifferentiableOn ℂ
          (fun w : ℂ => ∑ j : Fin 3, matT σ i j *
            transportT k σ E (Int.ofNat n) (UpperHalfPlane.ofComplex (w - 1))
              (V ((-(Int.ofNat n : ℤ) : ℝ) +ᵥ UpperHalfPlane.ofComplex (w - 1))) j) s :=
        DifferentiableOn.fun_sum fun j _ => (differentiableOn_const _).mul (hcomp j)
      refine (hlin.add hET).congr fun w hw => ?_
      have hwim : 0 < w.im := hs hw
      have h1 : (-1 : ℝ) +ᵥ UpperHalfPlane.ofComplex w = UpperHalfPlane.ofComplex (w - 1) := by
        simpa [sub_eq_add_neg] using hshift_eq (-1) w hwim
      have h2 : (-(Int.ofNat (n + 1) : ℤ) : ℝ) +ᵥ UpperHalfPlane.ofComplex w =
          (-(Int.ofNat n : ℤ) : ℝ) +ᵥ UpperHalfPlane.ofComplex (w - 1) := by
        rw [← h1, vadd_vadd]; congr 1
        simp only [Int.ofNat_eq_natCast]; push_cast; ring
      change (matT σ *ᵥ transportT k σ E (Int.ofNat n) ((-1 : ℝ) +ᵥ UpperHalfPlane.ofComplex w)
        (V ((-(Int.ofNat (n + 1) : ℤ) : ℝ) +ᵥ UpperHalfPlane.ofComplex w)) +
          cocycleTVec k σ E ((-1 : ℝ) +ᵥ UpperHalfPlane.ofComplex w)) i = _
      rw [h1, h2]
      rfl
  | negSucc n =>
    induction n generalizing s with
    | zero =>
      intro V hV i
      have hV' : ∀ j : Fin 3, DifferentiableOn ℂ
          (fun w : ℂ => V (UpperHalfPlane.ofComplex (w + 1)) j) s := fun j =>
        (hV j).comp (differentiableOn_id.add (differentiableOn_const 1))
          (fun w hw => ⟨w, hw, by norm_num⟩)
      have hET : ∀ j : Fin 3, DifferentiableOn ℂ
          (fun w : ℂ => cocycleTVec k σ E (UpperHalfPlane.ofComplex w) j) s := fun j =>
        (differentiableOn_cocycleTVec hE j).mono hs
      have hlin : DifferentiableOn ℂ
          (fun w : ℂ => ∑ j : Fin 3, matTInv σ i j *
            (V (UpperHalfPlane.ofComplex (w + 1)) j -
              cocycleTVec k σ E (UpperHalfPlane.ofComplex w) j)) s :=
        DifferentiableOn.fun_sum fun j _ => (differentiableOn_const _).mul ((hV' j).sub (hET j))
      refine hlin.congr fun w hw => ?_
      have hwim : 0 < w.im := hs hw
      have h1 : (-(Int.negSucc 0 : ℤ) : ℝ) +ᵥ UpperHalfPlane.ofComplex w =
          UpperHalfPlane.ofComplex (w + 1) := by
        have hcast : (-(Int.negSucc 0 : ℤ) : ℝ) = 1 := by norm_num
        rw [hcast]; simpa using hshift_eq 1 w hwim
      change (matTInv σ *ᵥ (V ((-(Int.negSucc 0 : ℤ) : ℝ) +ᵥ UpperHalfPlane.ofComplex w) -
        cocycleTVec k σ E (UpperHalfPlane.ofComplex w))) i = _
      rw [h1]
      rfl
    | succ n ih =>
      intro V hV i
      let s1 : Set ℂ := (fun w : ℂ => w + 1) '' s
      have hs1 : s1 ⊆ upperHalfPlaneSet := by
        rintro _ ⟨w, hw, rfl⟩
        change 0 < (w + 1).im
        simpa using hs hw
      have hV1 : ∀ j : Fin 3, DifferentiableOn ℂ (fun w : ℂ => V (UpperHalfPlane.ofComplex w) j)
          ((fun w : ℂ => w - ((Int.negSucc n : ℤ) : ℂ)) '' s1) := by
        intro j
        have hEq : (fun w : ℂ => w - ((Int.negSucc n : ℤ) : ℂ)) '' s1 =
            (fun w : ℂ => w - ((Int.negSucc (n + 1) : ℤ) : ℂ)) '' s := by
          ext z; constructor
          · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
            exact ⟨w, hw, by push_cast; ring⟩
          · rintro ⟨w, hw, rfl⟩
            exact ⟨w + 1, ⟨w, hw, rfl⟩, by push_cast; ring⟩
        rw [hEq]; exact hV j
      have hrec := ih hs1 hV1
      have hcomp : ∀ j : Fin 3, DifferentiableOn ℂ
          (fun w : ℂ => transportT k σ E (Int.negSucc n) (UpperHalfPlane.ofComplex (w + 1))
            (V ((-(Int.negSucc n : ℤ) : ℝ) +ᵥ UpperHalfPlane.ofComplex (w + 1))) j) s := fun j =>
        (hrec j).comp (differentiableOn_id.add (differentiableOn_const 1))
          (fun w hw => ⟨w, hw, rfl⟩)
      have hET : ∀ j : Fin 3, DifferentiableOn ℂ
          (fun w : ℂ => cocycleTVec k σ E (UpperHalfPlane.ofComplex w) j) s := fun j =>
        (differentiableOn_cocycleTVec hE j).mono hs
      have hlin : DifferentiableOn ℂ
          (fun w : ℂ => ∑ j : Fin 3, matTInv σ i j *
            (transportT k σ E (Int.negSucc n) (UpperHalfPlane.ofComplex (w + 1))
              (V ((-(Int.negSucc n : ℤ) : ℝ) +ᵥ UpperHalfPlane.ofComplex (w + 1))) j -
              cocycleTVec k σ E (UpperHalfPlane.ofComplex w) j)) s :=
        DifferentiableOn.fun_sum fun j _ => (differentiableOn_const _).mul ((hcomp j).sub (hET j))
      refine hlin.congr fun w hw => ?_
      have hwim : 0 < w.im := hs hw
      have h1 : (1 : ℝ) +ᵥ UpperHalfPlane.ofComplex w = UpperHalfPlane.ofComplex (w + 1) := by
        simpa using hshift_eq 1 w hwim
      have h2 : (-(Int.negSucc (n + 1) : ℤ) : ℝ) +ᵥ UpperHalfPlane.ofComplex w =
          (-(Int.negSucc n : ℤ) : ℝ) +ᵥ UpperHalfPlane.ofComplex (w + 1) := by
        rw [← h1, vadd_vadd]; congr 1; push_cast; ring
      change (matTInv σ *ᵥ (transportT k σ E (Int.negSucc n) ((1 : ℝ) +ᵥ UpperHalfPlane.ofComplex w)
        (V ((-(Int.negSucc (n + 1) : ℤ) : ℝ) +ᵥ UpperHalfPlane.ofComplex w)) -
          cocycleTVec k σ E (UpperHalfPlane.ofComplex w))) i = _
      rw [h1, h2]
      rfl

/-- **One-step convex-disk extension lemma:** extends a holomorphic `3`-vector `U` satisfying the
weight-`k` `S`- and `T`-cocycles from `{Im τ > h}` (`0 < h ≤ 7/10`) to `{Im τ > (3/4) * h}`,
preserving holomorphy and both cocycles. -/
theorem extend_cocycle_one_step {k : ℕ} {σ : ℂ} (hσ : σ ^ 2 = 1)
    {E : ℍ → ℂ} (hE : DifferentiableOn ℂ (E ∘ UpperHalfPlane.ofComplex) upperHalfPlaneSet)
    {h : ℝ} (hh0 : 0 < h) (hh7 : h ≤ 7 / 10)
    {U : ℍ → Fin 3 → ℂ}
    (hU_diff : ∀ i : Fin 3, DifferentiableOn ℂ
      (fun w : ℂ => U (UpperHalfPlane.ofComplex w) i) {w : ℂ | h < w.im})
    (hU_S : ∀ τ : ℍ, h < τ.im → h < (ModularGroup.S • τ).im →
      ((τ : ℂ) ^ k)⁻¹ • U (ModularGroup.S • τ) = matS σ *ᵥ U τ + cocycleSVec E τ)
    (hU_T : ∀ τ : ℍ, h < τ.im →
      U ((1 : ℝ) +ᵥ τ) = matT σ *ᵥ U τ + cocycleTVec k σ E τ) :
    ∃ U' : ℍ → Fin 3 → ℂ,
      (∀ τ : ℍ, h < τ.im → U' τ = U τ) ∧
      (∀ i : Fin 3, DifferentiableOn ℂ
        (fun w : ℂ => U' (UpperHalfPlane.ofComplex w) i) {w : ℂ | (3 / 4) * h < w.im}) ∧
      (∀ τ : ℍ, (3 / 4) * h < τ.im → (3 / 4) * h < (ModularGroup.S • τ).im →
        ((τ : ℂ) ^ k)⁻¹ • U' (ModularGroup.S • τ) = matS σ *ᵥ U' τ + cocycleSVec E τ) ∧
      (∀ τ : ℍ, (3 / 4) * h < τ.im →
        U' ((1 : ℝ) +ᵥ τ) = matT σ *ᵥ U' τ + cocycleTVec k σ E τ) := by
  classical
  let R : ℝ := 1 / (2 * h)
  have hR_gt : h < R := by
    simp only [R]
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hR_pos : 0 < R := lt_trans hh0 hR_gt
  let Ω : Set ℂ := {w : ℂ | h < w.im}
  let Ω' : Set ℂ := {w : ℂ | (3 / 4) * h < w.im}
  let D : ℤ → Set ℂ := fun m => Metric.ball ((m : ℂ) + I * R) R
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_im
  have hΩ'_open : IsOpen Ω' := isOpen_lt continuous_const Complex.continuous_im
  have hΩ_sub : Ω ⊆ upperHalfPlaneSet := fun w hw => lt_trans hh0 hw
  have hΩ'_sub : Ω' ⊆ upperHalfPlaneSet :=
    fun w hw => lt_trans (show (0 : ℝ) < (3 / 4) * h by positivity) hw
  have hD_mem_iff : ∀ (m : ℤ) (w : ℂ), w ∈ D m ↔
      0 < w.im ∧ h < w.im / Complex.normSq (w - (m : ℂ)) := by
    intro m w
    rw [Metric.mem_ball, Complex.dist_eq]
    have hns : Complex.normSq (w - ((m : ℂ) + I * R)) =
        Complex.normSq (w - (m : ℂ)) - 2 * R * w.im + R ^ 2 := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
        Complex.add_im, Complex.intCast_re, Complex.intCast_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    constructor
    · intro hlt
      have hsq : Complex.normSq (w - ((m : ℂ) + I * R)) < R ^ 2 := by
        rw [← Complex.sq_norm]; nlinarith [norm_nonneg (w - ((m : ℂ) + I * R))]
      rw [hns] at hsq
      have h2R : Complex.normSq (w - (m : ℂ)) < 2 * R * w.im := by linarith
      have hwim : 0 < w.im := by
        by_contra hle; push Not at hle
        have := Complex.normSq_nonneg (w - (m : ℂ))
        nlinarith
      have hns_pos : 0 < Complex.normSq (w - (m : ℂ)) :=
        Complex.normSq_pos.mpr fun h0 => by
          have : (w - (m : ℂ)).im = 0 := by rw [h0]; simp
          simp at this; linarith
      refine ⟨hwim, ?_⟩
      rw [lt_div_iff₀ hns_pos]
      have h2Rh : 2 * R * h = 1 := by simp only [R]; field_simp
      nlinarith
    · rintro ⟨hwim, hlt⟩
      have hns_pos : 0 < Complex.normSq (w - (m : ℂ)) :=
        Complex.normSq_pos.mpr fun h0 => by
          have : (w - (m : ℂ)).im = 0 := by rw [h0]; simp
          simp at this; linarith
      rw [lt_div_iff₀ hns_pos] at hlt
      have h2Rh : 2 * R * h = 1 := by simp only [R]; field_simp
      have hsq : Complex.normSq (w - ((m : ℂ) + I * R)) < R ^ 2 := by
        rw [hns]; nlinarith
      rw [← Complex.sq_norm] at hsq
      nlinarith [norm_nonneg (w - ((m : ℂ) + I * R))]
  have hD_sub : ∀ m : ℤ, D m ⊆ upperHalfPlaneSet := fun m w hw => (hD_mem_iff m w).mp hw |>.1
  -- Define V on D 0 via the S-cocycle, and W m on D m via T^m-transport.
  let V : ℍ → Fin 3 → ℂ := fun τ =>
    matS σ *ᵥ (((τ : ℂ) ^ k)⁻¹ • U (ModularGroup.S • τ) - cocycleSVec E τ)
  let W : ℤ → ℍ → Fin 3 → ℂ := fun m τ =>
    transportT k σ E m τ (V ((-m : ℝ) +ᵥ τ))
  have hV_eq_U : ∀ τ : ℍ, h < τ.im → h < (ModularGroup.S • τ).im → V τ = U τ := by
    intro τ h1 h2
    simp only [V]
    rw [hU_S τ h1 h2, add_sub_cancel_right, Matrix.mulVec_mulVec, matS_mul_matS hσ,
      Matrix.one_mulVec]
  have hV_diff : ∀ i : Fin 3, DifferentiableOn ℂ
      (fun w : ℂ => V (UpperHalfPlane.ofComplex w) i) (D 0) := by
    intro i
    have hmap : Set.MapsTo (fun w : ℂ => -w⁻¹) (D 0) Ω := by
      intro w hw
      obtain ⟨hwim, hlt⟩ := (hD_mem_iff 0 w).mp hw
      change h < (-w⁻¹).im
      have : (-w⁻¹).im = w.im / Complex.normSq w := by simp [Complex.inv_im]; ring
      rw [this]; simpa using hlt
    have hmap_diff : DifferentiableOn ℂ (fun w : ℂ => -w⁻¹) (D 0) := by
      intro w hw
      have hw0 : w ≠ 0 := fun h0 => by
        have := (hD_sub 0 hw); simp [upperHalfPlaneSet, h0] at this
      exact (differentiableAt_id.inv hw0).neg.differentiableWithinAt
    have hpow : DifferentiableOn ℂ (fun w : ℂ => (w ^ k)⁻¹) (D 0) := by
      intro w hw
      have hw0 : w ≠ 0 := fun h0 => by
        have := (hD_sub 0 hw); simp [upperHalfPlaneSet, h0] at this
      exact ((differentiableAt_id.pow k).inv (pow_ne_zero k hw0)).differentiableWithinAt
    have hUcomp : ∀ j : Fin 3, DifferentiableOn ℂ
        (fun w : ℂ => U (UpperHalfPlane.ofComplex (-w⁻¹)) j) (D 0) := fun j =>
      (hU_diff j).comp hmap_diff hmap
    have hES : ∀ j : Fin 3, DifferentiableOn ℂ
        (fun w : ℂ => cocycleSVec E (UpperHalfPlane.ofComplex w) j) (D 0) := fun j => by
      fin_cases j
      · exact hE.mono (hD_sub 0)
      · exact differentiableOn_const 0
      · exact differentiableOn_const 0
    have hlin : DifferentiableOn ℂ
        (fun w : ℂ => ∑ j : Fin 3, matS σ i j *
          ((w ^ k)⁻¹ * U (UpperHalfPlane.ofComplex (-w⁻¹)) j -
            cocycleSVec E (UpperHalfPlane.ofComplex w) j)) (D 0) :=
      DifferentiableOn.fun_sum fun j _ =>
        (differentiableOn_const _).mul ((hpow.mul (hUcomp j)).sub (hES j))
    refine hlin.congr fun w hw => ?_
    have hwim : 0 < w.im := hD_sub 0 hw
    have hof : (UpperHalfPlane.ofComplex w : ℂ) = w := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos hwim]
    have hSw : ModularGroup.S • UpperHalfPlane.ofComplex w = UpperHalfPlane.ofComplex (-w⁻¹) := by
      apply UpperHalfPlane.ext
      simp only [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk,
        UpperHalfPlane.ofComplex_apply_of_im_pos (hΩ_sub (hmap hw)), hof, inv_neg]
    simp only [V, Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hof, hSw]
  have hW_diff : ∀ (m : ℤ) (i : Fin 3), DifferentiableOn ℂ
      (fun w : ℂ => W m (UpperHalfPlane.ofComplex w) i) (D m) := by
    intro m i
    have himg : (fun w : ℂ => w - (m : ℂ)) '' D m = D 0 := by
      ext z; constructor
      · rintro ⟨w, hw, rfl⟩
        rw [hD_mem_iff] at hw ⊢
        simpa using hw
      · intro hz
        refine ⟨z + (m : ℂ), ?_, by ring⟩
        rw [hD_mem_iff] at hz ⊢
        simpa using hz
    refine differentiableOn_transportT hE (hD_sub m) m (fun j => ?_) i
    rw [himg]; exact hV_diff j
  -- Show W m agrees with U on D m ∩ Ω!
  have hW_eq_U : ∀ (m : ℤ) (w : ℂ), w ∈ D m → w ∈ Ω →
      W m (UpperHalfPlane.ofComplex w) = U (UpperHalfPlane.ofComplex w) := by
    intro m w hwm hwΩ
    have hwΩ' : h < w.im := hwΩ
    have hwim : h < (UpperHalfPlane.ofComplex w).im := by
      simpa [UpperHalfPlane.ofComplex_apply_of_im_pos (hΩ_sub hwΩ)] using hwΩ'
    have hshift_im : h < ((-m : ℝ) +ᵥ UpperHalfPlane.ofComplex w).im := by
      simpa [UpperHalfPlane.vadd_im] using hwim
    have hS_im : h < (ModularGroup.S • ((-m : ℝ) +ᵥ UpperHalfPlane.ofComplex w)).im := by
      obtain ⟨_, hlt⟩ := (hD_mem_iff m w).mp hwm
      have hcoe : (((-m : ℝ) +ᵥ UpperHalfPlane.ofComplex w : ℍ) : ℂ) = w - (m : ℂ) := by
        simp only [UpperHalfPlane.coe_vadd, UpperHalfPlane.ofComplex_apply_of_im_pos (hΩ_sub hwΩ)]
        push_cast; ring
      rw [UpperHalfPlane.modular_S_smul]
      change h < ((-(((-m : ℝ) +ᵥ UpperHalfPlane.ofComplex w : ℍ) : ℂ))⁻¹).im
      rw [hcoe, inv_neg]
      simpa [Complex.inv_im, neg_div] using hlt
    simp only [W]
    rw [hV_eq_U _ hshift_im hS_im]
    exact transportT_eq_of_cocycle hσ hU_T m _ hwim
  -- Show W m agrees with W m' on D m ∩ D m' via convexity + identity theorem!
  have hW_agree : ∀ (m m' : ℤ) (w : ℂ), w ∈ D m → w ∈ D m' →
      W m (UpperHalfPlane.ofComplex w) = W m' (UpperHalfPlane.ofComplex w) := by
    intro m m' w hwm hwm'
    have hconv : Convex ℝ (D m ∩ D m') := (convex_ball _ _).inter (convex_ball _ _)
    have hopen : IsOpen (D m ∩ D m') := Metric.isOpen_ball.inter Metric.isOpen_ball
    -- Midpoint between the two ball centers lies in D m ∩ D m' ∩ Ω!
    let mid : ℂ := (((m : ℝ) + (m' : ℝ)) / 2 : ℝ) + I * R
    have hdist_centers : |(m : ℝ) - (m' : ℝ)| < 2 * R := by
      have h1 : ‖w - ((m : ℂ) + I * R)‖ < R := by
        simpa [D, Metric.mem_ball, Complex.dist_eq] using hwm
      have h2 : ‖w - ((m' : ℂ) + I * R)‖ < R := by
        simpa [D, Metric.mem_ball, Complex.dist_eq] using hwm'
      have hdiff : ((m : ℂ) + I * R) - ((m' : ℂ) + I * R) = (((m : ℝ) - (m' : ℝ) : ℝ) : ℂ) := by
        push_cast; ring
      have htri : ‖((m : ℂ) + I * R) - ((m' : ℂ) + I * R)‖ < 2 * R := by
        calc ‖((m : ℂ) + I * R) - ((m' : ℂ) + I * R)‖
            = ‖(w - ((m' : ℂ) + I * R)) - (w - ((m : ℂ) + I * R))‖ := by congr 1; ring
          _ ≤ ‖w - ((m' : ℂ) + I * R)‖ + ‖w - ((m : ℂ) + I * R)‖ := norm_sub_le _ _
          _ < 2 * R := by linarith
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs] at htri
      exact htri
    have hmid_m : mid ∈ D m := by
      rw [Metric.mem_ball, Complex.dist_eq]
      have hsub : mid - ((m : ℂ) + I * R) = ((((m' : ℝ) - (m : ℝ)) / 2 : ℝ) : ℂ) := by
        simp only [mid]; push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_div,
        show |(2 : ℝ)| = 2 by norm_num, abs_sub_comm]
      linarith
    have hmid_m' : mid ∈ D m' := by
      rw [Metric.mem_ball, Complex.dist_eq]
      have hsub : mid - ((m' : ℂ) + I * R) = ((((m : ℝ) - (m' : ℝ)) / 2 : ℝ) : ℂ) := by
        simp only [mid]; push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_div, show |(2 : ℝ)| = 2 by norm_num]
      linarith
    have hmid_Ω : mid ∈ Ω := by
      change h < mid.im
      simpa [mid] using hR_gt
    ext i
    have hf : AnalyticOnNhd ℂ (fun z => W m (UpperHalfPlane.ofComplex z) i) (D m ∩ D m') :=
      ((hW_diff m i).mono Set.inter_subset_left).analyticOnNhd hopen
    have hg : AnalyticOnNhd ℂ (fun z => W m' (UpperHalfPlane.ofComplex z) i) (D m ∩ D m') :=
      ((hW_diff m' i).mono Set.inter_subset_right).analyticOnNhd hopen
    have hev : (fun z => W m (UpperHalfPlane.ofComplex z) i) =ᶠ[𝓝 mid]
        (fun z => W m' (UpperHalfPlane.ofComplex z) i) := by
      filter_upwards [(hopen.inter hΩ_open).mem_nhds ⟨⟨hmid_m, hmid_m'⟩, hmid_Ω⟩] with z hz
      rw [hW_eq_U m z hz.1.1 hz.2, hW_eq_U m' z hz.1.2 hz.2]
    exact hf.eqOn_of_preconnected_of_eventuallyEq hg hconv.isPreconnected ⟨hmid_m, hmid_m'⟩ hev
      ⟨hwm, hwm'⟩
  -- Covering property: Ω' ⊆ Ω ∪ ⋃ m, D m
  have hcover : ∀ w ∈ Ω', w ∈ Ω ∨ ∃ m : ℤ, w ∈ D m := by
    intro w hw
    by_cases hgt : h < w.im
    · exact Or.inl hgt
    · right
      push Not at hgt
      let m : ℤ := round w.re
      refine ⟨m, (hD_mem_iff m w).mpr ⟨hΩ'_sub hw, ?_⟩⟩
      have hre_le : |w.re - (m : ℝ)| ≤ 1 / 2 := abs_sub_round w.re
      have hns_le : Complex.normSq (w - (m : ℂ)) < 3 / 4 := by
        have hns_eq : Complex.normSq (w - (m : ℂ)) = (w.re - (m : ℝ)) ^ 2 + w.im ^ 2 := by
          simp [Complex.normSq_apply]; ring
        rw [hns_eq]
        have hre2 : (w.re - (m : ℝ)) ^ 2 ≤ 1 / 4 := by
          have := sq_abs (w.re - (m : ℝ)); nlinarith [abs_nonneg (w.re - (m : ℝ))]
        have him2 : w.im ^ 2 ≤ 49 / 100 := by
          have hwpos : 0 < w.im := hΩ'_sub hw
          nlinarith
        linarith
      have hns_pos : 0 < Complex.normSq (w - (m : ℂ)) :=
        Complex.normSq_pos.mpr fun h0 => by
          have : (w - (m : ℂ)).im = 0 := by rw [h0]; simp
          have hwpos : 0 < w.im := hΩ'_sub hw
          simp at this; linarith
      rw [lt_div_iff₀ hns_pos]
      have hw' : (3 / 4) * h < w.im := hw
      nlinarith
  -- Glue into U' on ℍ (using classical choice over the open cover Ω ∪ ⋃ m, D m).
  let U' : ℍ → Fin 3 → ℂ := fun τ =>
    if h1 : h < τ.im then U τ
    else if h2 : ∃ m : ℤ, (τ : ℂ) ∈ D m then W h2.choose τ
    else 0
  have hU'_Ω : ∀ τ : ℍ, h < τ.im → U' τ = U τ := fun τ hτ => by simp [U', hτ]
  have hU'_D : ∀ (m : ℤ) (τ : ℍ), (τ : ℂ) ∈ D m → U' τ = W m τ := by
    intro m τ hτm
    have hof : UpperHalfPlane.ofComplex (τ : ℂ) = τ := UpperHalfPlane.ofComplex_apply τ
    by_cases h1 : h < τ.im
    · simp only [U', h1, ↓reduceDIte]
      have hEq := hW_eq_U m (τ : ℂ) hτm h1
      rw [hof] at hEq
      exact hEq.symm
    · have h2 : ∃ m' : ℤ, (τ : ℂ) ∈ D m' := ⟨m, hτm⟩
      simp only [U', h1, ↓reduceDIte, h2]
      have hEq := hW_agree h2.choose m (τ : ℂ) h2.choose_spec hτm
      rw [hof] at hEq
      exact hEq
  have hU'_diff : ∀ i : Fin 3, DifferentiableOn ℂ
      (fun w : ℂ => U' (UpperHalfPlane.ofComplex w) i) Ω' := by
    intro i w hw
    rcases hcover w hw with hwΩ | ⟨m, hwm⟩
    · have hEq : (fun z => U' (UpperHalfPlane.ofComplex z) i) =ᶠ[𝓝 w]
          (fun z => U (UpperHalfPlane.ofComplex z) i) := by
        filter_upwards [hΩ_open.mem_nhds hwΩ] with z hz
        have hz' : h < z.im := hz
        have hzim : h < (UpperHalfPlane.ofComplex z).im := by
          simpa [UpperHalfPlane.ofComplex_apply_of_im_pos (hΩ_sub hz)] using hz'
        rw [hU'_Ω _ hzim]
      have hd := (hU_diff i).differentiableAt (hΩ_open.mem_nhds hwΩ)
      exact (hd.congr_of_eventuallyEq hEq).differentiableWithinAt
    · have hEq : (fun z => U' (UpperHalfPlane.ofComplex z) i) =ᶠ[𝓝 w]
          (fun z => W m (UpperHalfPlane.ofComplex z) i) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hwm] with z hz
        have hzcoe : (UpperHalfPlane.ofComplex z : ℂ) ∈ D m := by
          rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hD_sub m hz)]
          exact hz
        rw [hU'_D m _ hzcoe]
      have hd := (hW_diff m i).differentiableAt (Metric.isOpen_ball.mem_nhds hwm)
      exact (hd.congr_of_eventuallyEq hEq).differentiableWithinAt
  -- Propagate S-cocycle to Ω' ∩ S(Ω') by identity theorem on convex open intersection!
  have hU'_S : ∀ τ : ℍ, (3 / 4) * h < τ.im → (3 / 4) * h < (ModularGroup.S • τ).im →
      ((τ : ℂ) ^ k)⁻¹ • U' (ModularGroup.S • τ) = matS σ *ᵥ U' τ + cocycleSVec E τ := by
    let R' : ℝ := 1 / (2 * ((3 / 4) * h))
    let SΩ' : Set ℂ := Metric.ball (I * R') R'
    have hSΩ'_iff : ∀ w : ℂ, w ∈ SΩ' ↔ 0 < w.im ∧ (3 / 4) * h < w.im / Complex.normSq w := by
      intro w
      rw [Metric.mem_ball, Complex.dist_eq]
      have hns : Complex.normSq (w - I * R') = Complex.normSq w - 2 * R' * w.im + R' ^ 2 := by
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
          Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      have hR'pos : 0 < R' := by positivity
      have h2R' : 2 * R' * ((3 / 4) * h) = 1 := by simp only [R']; field_simp
      constructor
      · intro hlt
        have hsq : Complex.normSq (w - I * R') < R' ^ 2 := by
          rw [← Complex.sq_norm]; nlinarith [norm_nonneg (w - I * R')]
        rw [hns] at hsq
        have hwim : 0 < w.im := by
          by_contra hle; push Not at hle
          nlinarith [Complex.normSq_nonneg w]
        have hns_pos : 0 < Complex.normSq w := Complex.normSq_pos.mpr fun h0 => by
          rw [h0] at hwim; simp at hwim
        refine ⟨hwim, ?_⟩
        rw [lt_div_iff₀ hns_pos]; nlinarith
      · rintro ⟨hwim, hlt⟩
        have hns_pos : 0 < Complex.normSq w := Complex.normSq_pos.mpr fun h0 => by
          rw [h0] at hwim; simp at hwim
        rw [lt_div_iff₀ hns_pos] at hlt
        have hsq : Complex.normSq (w - I * R') < R' ^ 2 := by rw [hns]; nlinarith
        rw [← Complex.sq_norm] at hsq
        nlinarith [norm_nonneg (w - I * R')]
    let Uset : Set ℂ := Ω' ∩ SΩ'
    have hUset_open : IsOpen Uset := hΩ'_open.inter Metric.isOpen_ball
    have hUset_conv : Convex ℝ Uset := (convex_halfSpace_im_gt _).inter (convex_ball _ _)
    have hI_mem : I ∈ Uset := by
      refine ⟨by change (3 / 4) * h < 1; linarith, (hSΩ'_iff I).mpr ⟨by simp, ?_⟩⟩
      simp; linarith
    have hI_Ω : I ∈ Ω ∩ D 0 := by
      refine ⟨by change h < 1; linarith, (hD_mem_iff 0 I).mpr ⟨by simp, ?_⟩⟩
      simp; linarith
    intro τ h1 h2
    have hτ_mem : (τ : ℂ) ∈ Uset := by
      refine ⟨h1, (hSΩ'_iff (τ : ℂ)).mpr ⟨τ.im_pos, ?_⟩⟩
      have hS := h2
      rw [UpperHalfPlane.modular_S_smul] at hS
      change (3 / 4) * h < ((-(τ : ℂ))⁻¹).im at hS
      rw [inv_neg] at hS
      simpa [Complex.inv_im, neg_div] using hS
    ext i
    have hmap : Set.MapsTo (fun w : ℂ => -w⁻¹) Uset Ω' := fun w hw => by
      have hmem := (hSΩ'_iff w).mp hw.2
      change (3 / 4) * h < (-w⁻¹).im
      have him : (-w⁻¹).im = w.im / Complex.normSq w := by simp [Complex.inv_im]; ring
      rw [him]; exact hmem.2
    have hmap_diff : DifferentiableOn ℂ (fun w : ℂ => -w⁻¹) Uset := fun w hw => by
      have hw0 : w ≠ 0 := fun h0 => by have := hΩ'_sub hw.1; simp [upperHalfPlaneSet, h0] at this
      exact (differentiableAt_id.inv hw0).neg.differentiableWithinAt
    have hpow : DifferentiableOn ℂ (fun w : ℂ => (w ^ k)⁻¹) Uset := fun w hw => by
      have hw0 : w ≠ 0 := fun h0 => by have := hΩ'_sub hw.1; simp [upperHalfPlaneSet, h0] at this
      exact ((differentiableAt_id.pow k).inv (pow_ne_zero k hw0)).differentiableWithinAt
    have hLHS_diff : DifferentiableOn ℂ
        (fun w : ℂ => (w ^ k)⁻¹ * U' (UpperHalfPlane.ofComplex (-w⁻¹)) i) Uset :=
      hpow.mul ((hU'_diff i).comp hmap_diff hmap)
    have hRHS_diff : DifferentiableOn ℂ
        (fun w : ℂ => (matS σ *ᵥ U' (UpperHalfPlane.ofComplex w) +
          cocycleSVec E (UpperHalfPlane.ofComplex w)) i) Uset := by
      have hES : DifferentiableOn ℂ
          (fun w : ℂ => cocycleSVec E (UpperHalfPlane.ofComplex w) i) Uset := by
        fin_cases i
        · exact hE.mono (fun w hw => hΩ'_sub hw.1)
        · exact differentiableOn_const 0
        · exact differentiableOn_const 0
      have hlin : DifferentiableOn ℂ
          (fun w : ℂ => ∑ j : Fin 3, matS σ i j * U' (UpperHalfPlane.ofComplex w) j) Uset :=
        DifferentiableOn.fun_sum fun j _ =>
          (differentiableOn_const _).mul ((hU'_diff j).mono Set.inter_subset_left)
      exact hlin.add hES
    have hev : (fun w : ℂ => (w ^ k)⁻¹ * U' (UpperHalfPlane.ofComplex (-w⁻¹)) i) =ᶠ[𝓝 I]
        (fun w : ℂ => (matS σ *ᵥ U' (UpperHalfPlane.ofComplex w) +
          cocycleSVec E (UpperHalfPlane.ofComplex w)) i) := by
      filter_upwards [(hΩ_open.inter Metric.isOpen_ball).mem_nhds hI_Ω] with w hw
      have hw1 : h < w.im := hw.1
      have hwim : h < (UpperHalfPlane.ofComplex w).im := by
        simpa [UpperHalfPlane.ofComplex_apply_of_im_pos (hΩ_sub hw.1)] using hw1
      have hSw_gt : h < (-w⁻¹).im := by
        have hmem := (hD_mem_iff 0 w).mp hw.2
        have him : (-w⁻¹).im = w.im / Complex.normSq w := by simp [Complex.inv_im]; ring
        rw [him]; simpa using hmem.2
      have hSw_pos : 0 < (-w⁻¹).im := lt_trans hh0 hSw_gt
      have hSw : ModularGroup.S • UpperHalfPlane.ofComplex w = UpperHalfPlane.ofComplex (-w⁻¹) := by
        apply UpperHalfPlane.ext
        simp only [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk,
          UpperHalfPlane.ofComplex_apply_of_im_pos hSw_pos,
          UpperHalfPlane.ofComplex_apply_of_im_pos (hΩ_sub hw.1), inv_neg]
      have hSwim : h < (ModularGroup.S • UpperHalfPlane.ofComplex w).im := by
        rw [hSw, UpperHalfPlane.ofComplex_apply_of_im_pos hSw_pos]
        exact hSw_gt
      have hEq := congrFun (hU_S (UpperHalfPlane.ofComplex w) hwim hSwim) i
      rw [hU'_Ω _ hwim, ← hSw, hU'_Ω _ hSwim]
      have hof : (UpperHalfPlane.ofComplex w : ℂ) = w := by
        rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hΩ_sub hw.1)]
      simpa [hof] using hEq
    have hres := (hLHS_diff.analyticOnNhd hUset_open).eqOn_of_preconnected_of_eventuallyEq
      (hRHS_diff.analyticOnNhd hUset_open) hUset_conv.isPreconnected hI_mem hev hτ_mem
    have hof : UpperHalfPlane.ofComplex (τ : ℂ) = τ := UpperHalfPlane.ofComplex_apply τ
    have hSτ : UpperHalfPlane.ofComplex (-(τ : ℂ)⁻¹) = ModularGroup.S • τ := by
      apply UpperHalfPlane.ext
      have hpos : 0 < (-(τ : ℂ)⁻¹).im := by
        have hmem := (hSΩ'_iff (τ : ℂ)).mp hτ_mem.2
        have him : (-(τ : ℂ)⁻¹).im = τ.im / Complex.normSq (τ : ℂ) := by
          simp [Complex.inv_im]; ring
        rw [him]; exact lt_trans (show (0 : ℝ) < (3 / 4) * h by positivity) hmem.2
      simp only [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk,
        UpperHalfPlane.ofComplex_apply_of_im_pos hpos, inv_neg]
    simpa [hof, hSτ] using hres
  -- Propagate T-cocycle to Ω' by identity theorem on convex open half-plane Ω'!
  have hU'_T : ∀ τ : ℍ, (3 / 4) * h < τ.im →
      U' ((1 : ℝ) +ᵥ τ) = matT σ *ᵥ U' τ + cocycleTVec k σ E τ := by
    intro τ hτ
    have hI_mem : I ∈ Ω' := by change (3 / 4) * h < 1; linarith
    have hI_Ω : I ∈ Ω := by change h < 1; linarith
    ext i
    have hLHS_diff : DifferentiableOn ℂ
        (fun w : ℂ => U' (UpperHalfPlane.ofComplex (w + 1)) i) Ω' :=
      (hU'_diff i).comp (differentiableOn_id.add (differentiableOn_const 1))
        (fun w hw => by
          have hw' : (3 / 4) * h < w.im := hw
          change (3 / 4) * h < (w + 1).im; simpa using hw')
    have hRHS_diff : DifferentiableOn ℂ
        (fun w : ℂ => (matT σ *ᵥ U' (UpperHalfPlane.ofComplex w) +
          cocycleTVec k σ E (UpperHalfPlane.ofComplex w)) i) Ω' :=
      (DifferentiableOn.fun_sum fun j _ => (differentiableOn_const _).mul (hU'_diff j)).add
        ((differentiableOn_cocycleTVec hE i).mono hΩ'_sub)
    have hev : (fun w : ℂ => U' (UpperHalfPlane.ofComplex (w + 1)) i) =ᶠ[𝓝 I]
        (fun w : ℂ => (matT σ *ᵥ U' (UpperHalfPlane.ofComplex w) +
          cocycleTVec k σ E (UpperHalfPlane.ofComplex w)) i) := by
      filter_upwards [hΩ_open.mem_nhds hI_Ω] with w hw
      have hw' : h < w.im := hw
      have hwim : h < (UpperHalfPlane.ofComplex w).im := by
        simpa [UpperHalfPlane.ofComplex_apply_of_im_pos (hΩ_sub hw)] using hw'
      have hw1 : UpperHalfPlane.ofComplex (w + 1) = (1 : ℝ) +ᵥ UpperHalfPlane.ofComplex w := by
        apply UpperHalfPlane.ext
        have hw1im : 0 < (w + 1).im := by simpa using hΩ_sub hw
        simp only [UpperHalfPlane.coe_vadd, UpperHalfPlane.ofComplex_apply_of_im_pos hw1im,
          UpperHalfPlane.ofComplex_apply_of_im_pos (hΩ_sub hw), UpperHalfPlane.coe_mk]
        push_cast; ring
      have hw1im : h < ((1 : ℝ) +ᵥ UpperHalfPlane.ofComplex w).im := by
        simpa [UpperHalfPlane.vadd_im] using hwim
      rw [hw1, hU'_Ω _ hw1im, hU'_Ω _ hwim]
      exact congrFun (hU_T (UpperHalfPlane.ofComplex w) hwim) i
    have hres := (hLHS_diff.analyticOnNhd hΩ'_open).eqOn_of_preconnected_of_eventuallyEq
      (hRHS_diff.analyticOnNhd hΩ'_open) (convex_halfSpace_im_gt _).isPreconnected hI_mem hev hτ
    have hof : UpperHalfPlane.ofComplex (τ : ℂ) = τ := UpperHalfPlane.ofComplex_apply τ
    have hof1 : UpperHalfPlane.ofComplex ((τ : ℂ) + 1) = (1 : ℝ) +ᵥ τ := by
      apply UpperHalfPlane.ext
      have h1pos : 0 < ((τ : ℂ) + 1).im := by simpa using τ.im_pos
      simp only [UpperHalfPlane.coe_vadd, UpperHalfPlane.ofComplex_apply_of_im_pos h1pos,
        UpperHalfPlane.coe_mk]
      push_cast; ring
    simpa [hof, hof1] using hres
  exact ⟨U', hU'_Ω, hU'_diff, hU'_S, hU'_T⟩

/-- **Global convex-disk holomorphic extension theorem:** any holomorphic `3`-vector `U₀` on
`{Im τ > 7/10}` satisfying the weight-`k` `S`- and `T`-cocycles extends to a global holomorphic
`U : ℍ → Fin 3 → ℂ` satisfying both cocycles everywhere on `ℍ`. -/
theorem global_cocycle_extension {k : ℕ} {σ : ℂ} (hσ : σ ^ 2 = 1)
    {E : ℍ → ℂ} (hE : DifferentiableOn ℂ (E ∘ UpperHalfPlane.ofComplex) upperHalfPlaneSet)
    {U₀ : ℍ → Fin 3 → ℂ}
    (hU₀_diff : ∀ i : Fin 3, DifferentiableOn ℂ
      (fun w : ℂ => U₀ (UpperHalfPlane.ofComplex w) i) {w : ℂ | (7 / 10 : ℝ) < w.im})
    (hU₀_S : ∀ τ : ℍ, (7 / 10 : ℝ) < τ.im → (7 / 10 : ℝ) < (ModularGroup.S • τ).im →
      ((τ : ℂ) ^ k)⁻¹ • U₀ (ModularGroup.S • τ) = matS σ *ᵥ U₀ τ + cocycleSVec E τ)
    (hU₀_T : ∀ τ : ℍ, (7 / 10 : ℝ) < τ.im →
      U₀ ((1 : ℝ) +ᵥ τ) = matT σ *ᵥ U₀ τ + cocycleTVec k σ E τ) :
    ∃ U : ℍ → Fin 3 → ℂ,
      (∀ τ : ℍ, (7 / 10 : ℝ) < τ.im → U τ = U₀ τ) ∧
      (∀ i : Fin 3, DifferentiableOn ℂ
        (fun w : ℂ => U (UpperHalfPlane.ofComplex w) i) upperHalfPlaneSet) ∧
      (∀ τ : ℍ, ((τ : ℂ) ^ k)⁻¹ • U (ModularGroup.S • τ) = matS σ *ᵥ U τ + cocycleSVec E τ) ∧
      (∀ τ : ℍ, U ((1 : ℝ) +ᵥ τ) = matT σ *ᵥ U τ + cocycleTVec k σ E τ) := by
  let hSeq : ℕ → ℝ := fun n => (7 / 10 : ℝ) * (3 / 4 : ℝ) ^ n
  have hh_pos : ∀ n, 0 < hSeq n := fun n => by positivity
  have hh_le : ∀ n, hSeq n ≤ 7 / 10 := fun n => by
    have hpow : (3 / 4 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    simp only [hSeq]; nlinarith
  have hh_step : ∀ n, (3 / 4 : ℝ) * hSeq n = hSeq (n + 1) := fun n => by
    simp only [hSeq, pow_succ]; ring
  let P : ℕ → (ℍ → Fin 3 → ℂ) → Prop := fun n U =>
    (∀ i : Fin 3, DifferentiableOn ℂ
      (fun w : ℂ => U (UpperHalfPlane.ofComplex w) i) {w : ℂ | hSeq n < w.im}) ∧
    (∀ τ : ℍ, hSeq n < τ.im → hSeq n < (ModularGroup.S • τ).im →
      ((τ : ℂ) ^ k)⁻¹ • U (ModularGroup.S • τ) = matS σ *ᵥ U τ + cocycleSVec E τ) ∧
    (∀ τ : ℍ, hSeq n < τ.im → U ((1 : ℝ) +ᵥ τ) = matT σ *ᵥ U τ + cocycleTVec k σ E τ)
  have hstep : ∀ n (U : ℍ → Fin 3 → ℂ), P n U →
      ∃ U' : ℍ → Fin 3 → ℂ, (∀ τ : ℍ, hSeq n < τ.im → U' τ = U τ) ∧ P (n + 1) U' := by
    intro n U ⟨h1, h2, h3⟩
    obtain ⟨U', hEq, hd, hS, hT⟩ := extend_cocycle_one_step hσ hE (hh_pos n) (hh_le n) h1 h2 h3
    rw [hh_step n] at hd hS hT
    exact ⟨U', hEq, hd, hS, hT⟩
  -- Recursively construct the compatible tower `tower : (n : ℕ) → {U // P n U}`
  let next : ∀ n, {U : ℍ → Fin 3 → ℂ // P n U} → {U : ℍ → Fin 3 → ℂ // P (n + 1) U} :=
    fun n x => ⟨(hstep n x.1 x.2).choose, (hstep n x.1 x.2).choose_spec.2⟩
  let tower : (n : ℕ) → {U : ℍ → Fin 3 → ℂ // P n U} :=
    Nat.rec ⟨U₀, by simpa [P, hSeq] using ⟨hU₀_diff, hU₀_S, hU₀_T⟩⟩ next
  have hstep_eq : ∀ n (τ : ℍ), hSeq n < τ.im → (tower (n + 1)).1 τ = (tower n).1 τ := by
    intro n τ hτ
    exact (hstep n (tower n).1 (tower n).2).choose_spec.1 τ hτ
  have hmono_eq : ∀ {m n : ℕ}, m ≤ n → ∀ τ : ℍ, hSeq m < τ.im → (tower n).1 τ = (tower m).1 τ := by
    intro m n hmn
    induction hmn with
    | refl => intro _ _; rfl
    | @step k hmk ih =>
      intro τ hτ
      have hle : hSeq k ≤ hSeq m := by
        simp only [hSeq]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hmk) (by norm_num)
      rw [hstep_eq k τ (lt_of_le_of_lt hle hτ), ih τ hτ]
  have hex_n : ∀ y : ℝ, 0 < y → ∃ n : ℕ, hSeq n < y := by
    intro y hy
    have htend : Tendsto hSeq atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
        (by norm_num : (3 / 4 : ℝ) < 1)).const_mul (7 / 10 : ℝ)
      simpa [hSeq] using this
    exact (htend.eventually (gt_mem_nhds hy)).exists
  let U : ℍ → Fin 3 → ℂ := fun τ => (tower (hex_n τ.im τ.im_pos).choose).1 τ
  have hU_eq : ∀ (n : ℕ) (τ : ℍ), hSeq n < τ.im → U τ = (tower n).1 τ := by
    intro n τ hτ
    set m := (hex_n τ.im τ.im_pos).choose
    have hm : hSeq m < τ.im := (hex_n τ.im τ.im_pos).choose_spec
    rcases le_total n m with hnm | hmn
    · exact hmono_eq hnm τ hτ
    · exact (hmono_eq hmn τ hm).symm
  refine ⟨U, fun τ hτ => by
    have h0 : hSeq 0 < τ.im := by simpa [hSeq] using hτ
    simpa [tower] using hU_eq 0 τ h0, ?_, ?_, ?_⟩
  · intro i w hw
    obtain ⟨n, hn⟩ := hex_n w.im hw
    have hopen : IsOpen {z : ℂ | hSeq n < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have hEq : (fun z => U (UpperHalfPlane.ofComplex z) i) =ᶠ[𝓝 w]
        (fun z => (tower n).1 (UpperHalfPlane.ofComplex z) i) := by
      filter_upwards [hopen.mem_nhds hn] with z hz
      have hzim : hSeq n < (UpperHalfPlane.ofComplex z).im := by
        simpa [UpperHalfPlane.ofComplex_apply_of_im_pos (lt_trans (hh_pos n) hz)] using hz
      rw [hU_eq n _ hzim]
    have hd := ((tower n).2.1 i).differentiableAt (hopen.mem_nhds hn)
    exact (hd.congr_of_eventuallyEq hEq).differentiableWithinAt
  · intro τ
    obtain ⟨n, hn⟩ := hex_n (min τ.im (ModularGroup.S • τ).im)
      (lt_min τ.im_pos (ModularGroup.S • τ).im_pos)
    have h1 : hSeq n < τ.im := lt_of_lt_of_le hn (min_le_left _ _)
    have h2 : hSeq n < (ModularGroup.S • τ).im := lt_of_lt_of_le hn (min_le_right _ _)
    rw [hU_eq n _ h1, hU_eq n _ h2]
    exact (tower n).2.2.1 τ h1 h2
  · intro τ
    obtain ⟨n, hn⟩ := hex_n τ.im τ.im_pos
    have h1 : hSeq n < ((1 : ℝ) +ᵥ τ).im := by simpa [UpperHalfPlane.vadd_im] using hn
    rw [hU_eq n _ hn, hU_eq n _ h1]
    exact (tower n).2.2.2 τ hn

/-- Matrix-vector infinity norm helper for `Fin 3 → ℂ`:
`‖v i‖ ≤ B` for all `i` implies `‖(M *ᵥ v) i‖ ≤ 3 * M_max * B`. -/
lemma norm_mulVec_fin3_le {M : Matrix (Fin 3) (Fin 3) ℂ} {v : Fin 3 → ℂ} {BM Bv : ℝ}
    (hBM : ∀ i j, ‖M i j‖ ≤ BM) (hBv : ∀ j, ‖v j‖ ≤ Bv) (i : Fin 3) :
    ‖(M *ᵥ v) i‖ ≤ 3 * BM * Bv := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hBM0 : 0 ≤ BM := le_trans (norm_nonneg _) (hBM i 0)
  have h0 : ‖M i 0 * v 0‖ ≤ BM * Bv := by
    rw [norm_mul]; exact mul_le_mul (hBM i 0) (hBv 0) (norm_nonneg _) hBM0
  have h1 : ‖M i 1 * v 1‖ ≤ BM * Bv := by
    rw [norm_mul]; exact mul_le_mul (hBM i 1) (hBv 1) (norm_nonneg _) hBM0
  have h2 : ‖M i 2 * v 2‖ ≤ BM * Bv := by
    rw [norm_mul]; exact mul_le_mul (hBM i 2) (hBv 2) (norm_nonneg _) hBM0
  linarith [norm_add_le (M i 0 * v 0 + M i 1 * v 1) (M i 2 * v 2),
    norm_add_le (M i 0 * v 0) (M i 1 * v 1)]

/-- Polynomial bound for `cocycleTVec` when `E` satisfies a polynomial bound on `ℍ`. -/
lemma norm_cocycleTVec_le {k dE : ℕ} {σ : ℂ} (hσ : ‖σ‖ = 1) {E : ℍ → ℂ} {ME : ℝ} (hME : 0 ≤ ME)
    (hE : ∀ τ : ℍ, ‖E τ‖ ≤ ME * (1 + ‖(τ : ℂ)‖) ^ dE * (1 + τ.im⁻¹) ^ dE)
    (τ : ℍ) (i : Fin 3) :
    ‖cocycleTVec k σ E τ i‖ ≤
      3 * ME * (1 + ‖(τ : ℂ)‖) ^ (3 * dE) * (1 + τ.im⁻¹) ^ (k + 2 * dE) := by
  have hτim : 0 < τ.im := τ.im_pos
  have hτnorm : τ.im ≤ ‖(τ : ℂ)‖ := by
    simpa [UpperHalfPlane.coe_im, abs_of_pos hτim] using Complex.abs_im_le_norm (τ : ℂ)
  have h1norm : 1 ≤ 1 + ‖(τ : ℂ)‖ := by linarith [norm_nonneg (τ : ℂ)]
  have h1inv : 1 ≤ 1 + τ.im⁻¹ := by linarith [inv_pos.mpr hτim]
  fin_cases i
  · change ‖(0 : ℂ)‖ ≤ _; rw [norm_zero]; positivity
  · change ‖(0 : ℂ)‖ ≤ _; rw [norm_zero]; positivity
  · let w : ℍ := (-1 : ℝ) +ᵥ (ModularGroup.S • τ)
    change ‖-2 * σ * E τ + ((τ : ℂ) ^ k)⁻¹ * E w‖ ≤ _
    have h1 : ‖-2 * σ * E τ‖ ≤
        2 * ME * (1 + ‖(τ : ℂ)‖) ^ (3 * dE) * (1 + τ.im⁻¹) ^ (k + 2 * dE) := by
      rw [norm_mul, norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num, hσ, mul_one]
      have hpow1 : (1 + ‖(τ : ℂ)‖) ^ dE ≤ (1 + ‖(τ : ℂ)‖) ^ (3 * dE) :=
        pow_le_pow_right₀ h1norm (by omega)
      have hpow2 : (1 + τ.im⁻¹) ^ dE ≤ (1 + τ.im⁻¹) ^ (k + 2 * dE) :=
        pow_le_pow_right₀ h1inv (by omega)
      have hle := hE τ
      have hprod : (1 + ‖(τ : ℂ)‖) ^ dE * (1 + τ.im⁻¹) ^ dE ≤
          (1 + ‖(τ : ℂ)‖) ^ (3 * dE) * (1 + τ.im⁻¹) ^ (k + 2 * dE) :=
        mul_le_mul hpow1 hpow2 (by positivity) (by positivity)
      nlinarith
    have hwnorm : 1 + ‖(w : ℂ)‖ ≤ (1 + ‖(τ : ℂ)‖) * (1 + τ.im⁻¹) := by
      have hwcoe : (w : ℂ) = -1 - (τ : ℂ)⁻¹ := by
        rw [UpperHalfPlane.coe_vadd, UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk]
        simp [inv_neg, sub_eq_add_neg]
      rw [hwcoe]
      have hinv_le : ‖(τ : ℂ)⁻¹‖ ≤ τ.im⁻¹ := by
        rw [norm_inv]; exact inv_anti₀ hτim hτnorm
      have htri : ‖(-1 : ℂ) - (τ : ℂ)⁻¹‖ ≤ 1 + τ.im⁻¹ := by
        calc ‖(-1 : ℂ) - (τ : ℂ)⁻¹‖ ≤ ‖(-1 : ℂ)‖ + ‖(τ : ℂ)⁻¹‖ := norm_sub_le _ _
          _ ≤ 1 + τ.im⁻¹ := by rw [norm_neg, norm_one]; linarith
      have h1prod : 1 ≤ ‖(τ : ℂ)‖ * τ.im⁻¹ := by
        rw [← mul_inv_cancel₀ hτim.ne']
        exact mul_le_mul_of_nonneg_right hτnorm (inv_pos.mpr hτim).le
      nlinarith [norm_nonneg (τ : ℂ), inv_pos.mpr hτim]
    have hwim_inv : 1 + w.im⁻¹ ≤ (1 + ‖(τ : ℂ)‖) ^ 2 * (1 + τ.im⁻¹) := by
      have hwim : w.im = τ.im / Complex.normSq (τ : ℂ) := by
        rw [show w.im = (ModularGroup.S • τ).im from UpperHalfPlane.vadd_im (-1) _,
          UpperHalfPlane.modular_S_smul]
        change ((-(τ : ℂ))⁻¹).im = _
        rw [inv_neg]
        simp [Complex.inv_im]; ring
      rw [hwim, inv_div, Complex.normSq_eq_norm_sq, div_eq_mul_inv]
      have hsq : ‖(τ : ℂ)‖ ^ 2 ≤ (1 + ‖(τ : ℂ)‖) ^ 2 := by nlinarith [norm_nonneg (τ : ℂ)]
      have h1 : 1 ≤ (1 + ‖(τ : ℂ)‖) ^ 2 := one_le_pow₀ h1norm
      nlinarith [inv_pos.mpr hτim]
    have h2 : ‖((τ : ℂ) ^ k)⁻¹ * E w‖ ≤
        ME * (1 + ‖(τ : ℂ)‖) ^ (3 * dE) * (1 + τ.im⁻¹) ^ (k + 2 * dE) := by
      rw [norm_mul, norm_inv, norm_pow]
      have hτk : (‖(τ : ℂ)‖ ^ k)⁻¹ ≤ (1 + τ.im⁻¹) ^ k := by
        rw [← inv_pow]
        exact pow_le_pow_left₀ (by positivity)
          ((inv_anti₀ hτim hτnorm).trans (by linarith)) k
      have hEw : ‖E w‖ ≤ ME * (1 + ‖(τ : ℂ)‖) ^ (3 * dE) * (1 + τ.im⁻¹) ^ (2 * dE) := by
        have hbase := hE w
        have hp1 : (1 + ‖(w : ℂ)‖) ^ dE ≤ (1 + ‖(τ : ℂ)‖) ^ dE * (1 + τ.im⁻¹) ^ dE := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hwnorm dE
        have hp2 : (1 + w.im⁻¹) ^ dE ≤ (1 + ‖(τ : ℂ)‖) ^ (2 * dE) * (1 + τ.im⁻¹) ^ dE := by
          have : ((1 + ‖(τ : ℂ)‖) ^ 2 * (1 + τ.im⁻¹)) ^ dE =
              (1 + ‖(τ : ℂ)‖) ^ (2 * dE) * (1 + τ.im⁻¹) ^ dE := by
            rw [mul_pow, ← pow_mul]
          rw [← this]; exact pow_le_pow_left₀ (by positivity) hwim_inv dE
        calc ‖E w‖ ≤ ME * (1 + ‖(w : ℂ)‖) ^ dE * (1 + w.im⁻¹) ^ dE := hbase
          _ ≤ ME * ((1 + ‖(τ : ℂ)‖) ^ dE * (1 + τ.im⁻¹) ^ dE) *
                ((1 + ‖(τ : ℂ)‖) ^ (2 * dE) * (1 + τ.im⁻¹) ^ dE) := by gcongr
          _ = ME * (1 + ‖(τ : ℂ)‖) ^ (3 * dE) * (1 + τ.im⁻¹) ^ (2 * dE) := by
                have h3 : dE + 2 * dE = 3 * dE := by omega
                have h2d : dE + dE = 2 * dE := by omega
                rw [← h3, ← h2d, pow_add, pow_add]; ring
      calc (‖(τ : ℂ)‖ ^ k)⁻¹ * ‖E w‖
          ≤ (1 + τ.im⁻¹) ^ k * (ME * (1 + ‖(τ : ℂ)‖) ^ (3 * dE) * (1 + τ.im⁻¹) ^ (2 * dE)) := by
            gcongr
        _ = ME * (1 + ‖(τ : ℂ)‖) ^ (3 * dE) * (1 + τ.im⁻¹) ^ (k + 2 * dE) := by
            rw [pow_add]; ring
    linarith [norm_add_le (-2 * σ * E τ) (((τ : ℂ) ^ k)⁻¹ * E w)]

/-! #### Private helper lemmas for Euclidean-reduction polynomial growth -/

private def matTpow (σ : ℂ) (m : ℤ) : Matrix (Fin 3) (Fin 3) ℂ :=
  if 0 ≤ m then matT σ ^ m.natAbs else matTInv σ ^ m.natAbs

private lemma matTpow_pos (m : ℤ) : matTpow 1 m = rhoPosMat (ModularGroup.T ^ m) := by
  simp only [matTpow]
  split_ifs with hm
  · lift m to ℕ using hm
    simp only [Int.natAbs_natCast, zpow_natCast]
    induction m with
    | zero => simp [rhoPosMat_one]
    | succ n ih => rw [pow_succ, pow_succ, rhoPosMat_mul, ih, rhoPosMat_T]
  · push Not at hm
    have hTi : matTInv 1 = rhoPosMat ModularGroup.T⁻¹ := by
      have h1 : rhoPosMat ModularGroup.T * rhoPosMat ModularGroup.T⁻¹ = 1 := by
        rw [← rhoPosMat_mul, mul_inv_cancel, rhoPosMat_one]
      rw [rhoPosMat_T] at h1
      calc matTInv 1 = matTInv 1 * 1 := (Matrix.mul_one _).symm
        _ = matTInv 1 * (matT 1 * rhoPosMat ModularGroup.T⁻¹) := by rw [h1]
        _ = (matTInv 1 * matT 1) * rhoPosMat ModularGroup.T⁻¹ := (Matrix.mul_assoc _ _ _).symm
        _ = rhoPosMat ModularGroup.T⁻¹ := by rw [matTInv_mul_matT (by norm_num), Matrix.one_mul]
    have hm_eq : m = -(m.natAbs : ℤ) := by omega
    generalize hk : m.natAbs = k
    rw [hk] at hm_eq
    rw [hm_eq, _root_.zpow_neg, zpow_natCast, ← inv_pow]
    clear hm_eq hk
    induction k with
    | zero => simp [rhoPosMat_one]
    | succ n ih => rw [pow_succ, pow_succ, rhoPosMat_mul, ih, hTi]

private lemma isG6Block_matTpow_neg (m : ℤ) (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : IsG6Block A) :
    let N := (matQNegInv * matTpow (-1) m * matQNeg) * A
    IsG6Block N ∧ ‖N 0 1‖ + ‖N 0 2‖ ≤ ‖A 0 1‖ + ‖A 0 2‖ + 2 * (m.natAbs : ℝ) := by
  simp only [matTpow]
  split_ifs with hm
  · induction m.natAbs generalizing A with
    | zero =>
      rw [pow_zero, Matrix.mul_one, matQNegInv_mul, Matrix.one_mul]
      exact ⟨hA, by simp⟩
    | succ n ih =>
      have hsplit : matQNegInv * matT (-1) ^ (n + 1) * matQNeg =
          (matQNegInv * matT (-1) * matQNeg) * (matQNegInv * matT (-1) ^ n * matQNeg) := by
        rw [pow_succ']
        calc matQNegInv * (matT (-1) * matT (-1) ^ n) * matQNeg
            = matQNegInv * matT (-1) * (1 * matT (-1) ^ n) * matQNeg := by
                simp only [Matrix.one_mul, Matrix.mul_assoc]
          _ = matQNegInv * matT (-1) * ((matQNeg * matQNegInv) * matT (-1) ^ n) * matQNeg := by
                rw [matQNeg_mul_inv]
          _ = _ := by simp only [Matrix.mul_assoc]
      change IsG6Block ((matQNegInv * matT (-1) ^ (n + 1) * matQNeg) * A) ∧ _
      rw [hsplit, Matrix.mul_assoc]
      obtain ⟨h1, hb1⟩ := ih A hA
      obtain ⟨h2, hb2⟩ := isG6Block_T_mul h1
      refine ⟨h2, ?_⟩
      push_cast; linarith
  · induction m.natAbs generalizing A with
    | zero =>
      rw [pow_zero, Matrix.mul_one, matQNegInv_mul, Matrix.one_mul]
      exact ⟨hA, by simp⟩
    | succ n ih =>
      have hsplit : matQNegInv * matTInv (-1) ^ (n + 1) * matQNeg =
          (matQNegInv * matTInv (-1) * matQNeg) * (matQNegInv * matTInv (-1) ^ n * matQNeg) := by
        rw [pow_succ']
        calc matQNegInv * (matTInv (-1) * matTInv (-1) ^ n) * matQNeg
            = matQNegInv * matTInv (-1) * (1 * matTInv (-1) ^ n) * matQNeg := by
                simp only [Matrix.one_mul, Matrix.mul_assoc]
          _ = matQNegInv * matTInv (-1) *
                ((matQNeg * matQNegInv) * matTInv (-1) ^ n) * matQNeg := by
                rw [matQNeg_mul_inv]
          _ = _ := by simp only [Matrix.mul_assoc]
      change IsG6Block ((matQNegInv * matTInv (-1) ^ (n + 1) * matQNeg) * A) ∧ _
      rw [hsplit, Matrix.mul_assoc]
      obtain ⟨h1, hb1⟩ := ih A hA
      obtain ⟨h2, hb2⟩ := isG6Block_TInv_mul h1
      refine ⟨h2, ?_⟩
      push_cast; linarith

private lemma isG6Block_inv {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : IsG6Block A) :
    ∃ Ainv : Matrix (Fin 3) (Fin 3) ℂ,
      A * Ainv = 1 ∧ Ainv * A = 1 ∧ IsG6Block Ainv ∧
      ‖Ainv 0 1‖ + ‖Ainv 0 2‖ ≤ 2 * (‖A 0 1‖ + ‖A 0 2‖) := by
  rcases hA with ⟨h00, h10, h20, hcases⟩
  have mk_inv : ∀ (b11 b12 b21 b22 : ℂ),
      A 1 1 * b11 + A 1 2 * b21 = 1 → A 1 1 * b12 + A 1 2 * b22 = 0 →
      A 2 1 * b11 + A 2 2 * b21 = 0 → A 2 1 * b12 + A 2 2 * b22 = 1 →
      b11 * A 1 1 + b12 * A 2 1 = 1 → b11 * A 1 2 + b12 * A 2 2 = 0 →
      b21 * A 1 1 + b22 * A 2 1 = 0 → b21 * A 1 2 + b22 * A 2 2 = 1 →
      ‖b11‖ + ‖b12‖ ≤ 2 → ‖b21‖ + ‖b22‖ ≤ 2 →
      ((b11 = 1 ∧ b12 = 0 ∧ b21 = 0 ∧ b22 = 1) ∨
       (b11 = 0 ∧ b12 = 1 ∧ b21 = 1 ∧ b22 = 0) ∨
       (b11 = 1 ∧ b12 = 0 ∧ b21 = -1 ∧ b22 = -1) ∨
       (b11 = -1 ∧ b12 = -1 ∧ b21 = 1 ∧ b22 = 0) ∨
       (b11 = 0 ∧ b12 = 1 ∧ b21 = -1 ∧ b22 = -1) ∨
       (b11 = -1 ∧ b12 = -1 ∧ b21 = 0 ∧ b22 = 1)) →
      ∃ Ainv : Matrix (Fin 3) (Fin 3) ℂ,
        A * Ainv = 1 ∧ Ainv * A = 1 ∧ IsG6Block Ainv ∧
        ‖Ainv 0 1‖ + ‖Ainv 0 2‖ ≤ 2 * (‖A 0 1‖ + ‖A 0 2‖) := by
    intro b11 b12 b21 b22 hr1 hr2 hr3 hr4 hl1 hl2 hl3 hl4 hb1 hb2 hbg
    let Ainv : Matrix (Fin 3) (Fin 3) ℂ :=
      !![1, -(A 0 1 * b11 + A 0 2 * b21), -(A 0 1 * b12 + A 0 2 * b22);
         0, b11, b12;
         0, b21, b22]
    refine ⟨Ainv, ?_, ?_, ⟨rfl, rfl, rfl, hbg⟩, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j
      · simp [Ainv, Matrix.mul_apply, Fin.sum_univ_three, h00]
      · simp [Ainv, Matrix.mul_apply, Fin.sum_univ_three, h00]
      · simp [Ainv, Matrix.mul_apply, Fin.sum_univ_three, h00]
      · simp [Ainv, Matrix.mul_apply, Fin.sum_univ_three, h10]
      · simpa [Ainv, Matrix.mul_apply, Fin.sum_univ_three, h10] using hr1
      · simpa [Ainv, Matrix.mul_apply, Fin.sum_univ_three, h10] using hr2
      · simp [Ainv, Matrix.mul_apply, Fin.sum_univ_three, h20]
      · simpa [Ainv, Matrix.mul_apply, Fin.sum_univ_three, h20] using hr3
      · simpa [Ainv, Matrix.mul_apply, Fin.sum_univ_three, h20] using hr4
    · ext i j; fin_cases i <;> fin_cases j
      · simp [Ainv, Matrix.mul_apply, Fin.sum_univ_three, h00, h10, h20]
      · have hE : (Ainv * A) 0 1 =
            A 0 1 - (A 0 1 * b11 + A 0 2 * b21) * A 1 1 - (A 0 1 * b12 + A 0 2 * b22) * A 2 1 := by
          simp [Ainv, Matrix.mul_apply, Fin.sum_univ_three]; ring
        change (Ainv * A) 0 1 = 0
        rw [hE]; linear_combination -A 0 1 * hl1 - A 0 2 * hl3
      · have hE : (Ainv * A) 0 2 =
            A 0 2 - (A 0 1 * b11 + A 0 2 * b21) * A 1 2 - (A 0 1 * b12 + A 0 2 * b22) * A 2 2 := by
          simp [Ainv, Matrix.mul_apply, Fin.sum_univ_three]; ring
        change (Ainv * A) 0 2 = 0
        rw [hE]; linear_combination -A 0 1 * hl2 - A 0 2 * hl4
      · simp [Ainv, Matrix.mul_apply, Fin.sum_univ_three, h10, h20]
      · simpa [Ainv, Matrix.mul_apply, Fin.sum_univ_three] using hl1
      · simpa [Ainv, Matrix.mul_apply, Fin.sum_univ_three] using hl2
      · simp [Ainv, Matrix.mul_apply, Fin.sum_univ_three, h10, h20]
      · simpa [Ainv, Matrix.mul_apply, Fin.sum_univ_three] using hl3
      · simpa [Ainv, Matrix.mul_apply, Fin.sum_univ_three] using hl4
    · change ‖-(A 0 1 * b11 + A 0 2 * b21)‖ + ‖-(A 0 1 * b12 + A 0 2 * b22)‖ ≤ _
      rw [norm_neg, norm_neg]
      have h1 := norm_add_le (A 0 1 * b11) (A 0 2 * b21)
      have h2 := norm_add_le (A 0 1 * b12) (A 0 2 * b22)
      simp only [norm_mul] at h1 h2
      nlinarith [norm_nonneg (A 0 1), norm_nonneg (A 0 2)]
  rcases hcases with ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩
  · exact mk_inv 1 0 0 1 (by simp [a,b]) (by simp [a,b]) (by simp [c,d]) (by simp [c,d])
      (by simp [a,c]) (by simp [b,d]) (by simp [a,c]) (by simp [b,d]) (by norm_num) (by norm_num)
      (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
  · exact mk_inv 0 1 1 0 (by simp [a,b]) (by simp [a,b]) (by simp [c,d]) (by simp [c,d])
      (by simp [a,c]) (by simp [b,d]) (by simp [a,c]) (by simp [b,d]) (by norm_num) (by norm_num)
      (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
  · exact mk_inv 1 0 (-1) (-1) (by simp [a,b]) (by simp [a,b]) (by simp [c,d]) (by simp [c,d])
      (by simp [a,c]) (by simp [b,d]) (by simp [a,c]) (by simp [b,d]) (by norm_num) (by norm_num)
      (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))
  · exact mk_inv 0 1 (-1) (-1) (by simp [a,b]) (by simp [a,b]) (by simp [c,d]) (by simp [c,d])
      (by simp [a,c]) (by simp [b,d]) (by simp [a,c]) (by simp [b,d]) (by norm_num) (by norm_num)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))))
  · exact mk_inv (-1) (-1) 1 0 (by simp [a,b]) (by simp [a,b]) (by simp [c,d]) (by simp [c,d])
      (by simp [a,c]) (by simp [b,d]) (by simp [a,c]) (by simp [b,d]) (by norm_num) (by norm_num)
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))
  · exact mk_inv (-1) (-1) 0 1 (by simp [a,b]) (by simp [a,b]) (by simp [c,d]) (by simp [c,d])
      (by simp [a,c]) (by simp [b,d]) (by simp [a,c]) (by simp [b,d]) (by norm_num) (by norm_num)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)))))

private lemma sl2z_entries_sq_le (τ : ℍ) (γ : SL(2, ℤ))
    (hτre : |τ.re| ≤ 1 / 2) (hτim3 : τ.im ≤ 3) (hwim_ge : τ.im ≤ (γ • τ).im)
    (hw_norm : ‖((γ • τ : ℍ) : ℂ)‖ ≤ 11 * τ.im⁻¹) :
    ((γ 0 0 : ℤ) : ℝ) ^ 2 + ((γ 0 1 : ℤ) : ℝ) ^ 2 +
      ((γ 1 0 : ℤ) : ℝ) ^ 2 + ((γ 1 1 : ℤ) : ℝ) ^ 2 ≤
      6500 * τ.im⁻¹ ^ 4 := by
  have hτim : 0 < τ.im := τ.im_pos
  have hinv_ge : (1 / 3 : ℝ) ≤ τ.im⁻¹ := by
    rw [one_div]; exact inv_anti₀ hτim hτim3
  have h1_le : (1 : ℝ) ≤ 3 * τ.im⁻¹ := by linarith
  have hns_le : Complex.normSq (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) (τ : ℂ)) ≤ 1 := by
    have him := ModularGroup.im_smul_eq_div_normSq γ τ
    have hpos : 0 < Complex.normSq (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) (τ : ℂ)) :=
      Complex.normSq_pos.mpr (UpperHalfPlane.denom_ne_zero _ τ)
    rw [him, le_div_iff₀ hpos] at hwim_ge
    nlinarith
  have hden_norm : ‖UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) (τ : ℂ)‖ ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq] at hns_le
    nlinarith [norm_nonneg (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) (τ : ℂ))]
  have hτ_norm : ‖(τ : ℂ)‖ ≤ 4 := by
    have hre2 : τ.re ^ 2 ≤ 1 / 4 := by
      have hsq := sq_abs τ.re
      nlinarith [abs_nonneg τ.re]
    have hns : Complex.normSq (τ : ℂ) = τ.re ^ 2 + τ.im ^ 2 := by
      simp only [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]; ring
    rw [Complex.normSq_eq_norm_sq] at hns
    nlinarith [norm_nonneg (τ : ℂ)]
  have hc_le : |((γ 1 0 : ℤ) : ℝ)| ≤ τ.im⁻¹ := by
    have him_eq : (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) (τ : ℂ)).im =
        ((γ 1 0 : ℤ) : ℝ) * τ.im := by
      rw [ModularGroup.denom_apply]; simp
    have habs := Complex.abs_im_le_norm (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) (τ : ℂ))
    rw [him_eq, abs_mul, abs_of_pos hτim] at habs
    have h1 := mul_le_mul_of_nonneg_right (habs.trans hden_norm) (inv_pos.mpr hτim).le
    rwa [mul_assoc, mul_inv_cancel₀ hτim.ne', mul_one, one_mul] at h1
  have hd_le : |((γ 1 1 : ℤ) : ℝ)| ≤ 7 * τ.im⁻¹ := by
    have hden_eq : ((γ 1 1 : ℤ) : ℂ) =
        UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) (τ : ℂ) - ((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) := by
      rw [ModularGroup.denom_apply]; ring
    have htri := norm_sub_le (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) (τ : ℂ))
      (((γ 1 0 : ℤ) : ℂ) * (τ : ℂ))
    rw [← hden_eq, Complex.norm_intCast, norm_mul, Complex.norm_intCast] at htri
    have : |((γ 1 0 : ℤ) : ℝ)| * ‖(τ : ℂ)‖ ≤ 4 * τ.im⁻¹ := by
      nlinarith [abs_nonneg ((γ 1 0 : ℤ) : ℝ)]
    linarith
  let numC : ℂ := ((γ 0 0 : ℤ) : ℂ) * (τ : ℂ) + (γ 0 1 : ℤ)
  have hnum_norm : ‖numC‖ ≤ 11 * τ.im⁻¹ := by
    have hsmul : ((γ • τ : ℍ) : ℂ) =
        numC / UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) (τ : ℂ) := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply, ModularGroup.denom_apply]
      simp [numC]
    have hden0 : UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) (τ : ℂ) ≠ 0 :=
      UpperHalfPlane.denom_ne_zero _ τ
    have hnum_eq : numC =
        ((γ • τ : ℍ) : ℂ) * UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) (τ : ℂ) := by
      rw [hsmul, div_mul_cancel₀ _ hden0]
    rw [hnum_eq, norm_mul]
    calc ‖((γ • τ : ℍ) : ℂ)‖ * ‖UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) (τ : ℂ)‖
        ≤ (11 * τ.im⁻¹) * 1 := mul_le_mul hw_norm hden_norm (norm_nonneg _) (by positivity)
      _ = 11 * τ.im⁻¹ := mul_one _
  have ha_le : |((γ 0 0 : ℤ) : ℝ)| ≤ 11 * τ.im⁻¹ ^ 2 := by
    have him_eq : numC.im = ((γ 0 0 : ℤ) : ℝ) * τ.im := by simp [numC]
    have habs := Complex.abs_im_le_norm numC
    rw [him_eq, abs_mul, abs_of_pos hτim] at habs
    have h1 : |((γ 0 0 : ℤ) : ℝ)| * τ.im ≤ 11 * τ.im⁻¹ := le_trans habs hnum_norm
    have h2 := mul_le_mul_of_nonneg_right h1 (inv_pos.mpr hτim).le
    rw [mul_assoc, mul_inv_cancel₀ hτim.ne', mul_one, mul_assoc, ← sq] at h2
    exact h2
  have hb_le : |((γ 0 1 : ℤ) : ℝ)| ≤ 77 * τ.im⁻¹ ^ 2 := by
    have hnum_eq : ((γ 0 1 : ℤ) : ℂ) = numC - ((γ 0 0 : ℤ) : ℂ) * (τ : ℂ) := by
      simp [numC]
    have htri := norm_sub_le numC (((γ 0 0 : ℤ) : ℂ) * (τ : ℂ))
    rw [← hnum_eq, Complex.norm_intCast, norm_mul, Complex.norm_intCast] at htri
    have h1 : |((γ 0 0 : ℤ) : ℝ)| * ‖(τ : ℂ)‖ ≤ 44 * τ.im⁻¹ ^ 2 := by
      nlinarith [abs_nonneg ((γ 0 0 : ℤ) : ℝ)]
    have h2 : 11 * τ.im⁻¹ ≤ 33 * τ.im⁻¹ ^ 2 := by nlinarith [inv_pos.mpr hτim]
    linarith
  have hinv2 : (1 : ℝ) ≤ 9 * τ.im⁻¹ ^ 2 := by nlinarith
  have hpow4 : τ.im⁻¹ ^ 2 * τ.im⁻¹ ^ 2 = τ.im⁻¹ ^ 4 := by ring
  have ha2 : ((γ 0 0 : ℤ) : ℝ) ^ 2 ≤ 121 * τ.im⁻¹ ^ 4 := by
    have := sq_abs ((γ 0 0 : ℤ) : ℝ); nlinarith [abs_nonneg ((γ 0 0 : ℤ) : ℝ)]
  have hb2 : ((γ 0 1 : ℤ) : ℝ) ^ 2 ≤ 5929 * τ.im⁻¹ ^ 4 := by
    have := sq_abs ((γ 0 1 : ℤ) : ℝ); nlinarith [abs_nonneg ((γ 0 1 : ℤ) : ℝ)]
  have hc2 : ((γ 1 0 : ℤ) : ℝ) ^ 2 ≤ 9 * τ.im⁻¹ ^ 4 := by
    have := sq_abs ((γ 1 0 : ℤ) : ℝ); nlinarith [abs_nonneg ((γ 1 0 : ℤ) : ℝ)]
  have hd2 : ((γ 1 1 : ℤ) : ℝ) ^ 2 ≤ 441 * τ.im⁻¹ ^ 4 := by
    have := sq_abs ((γ 1 1 : ℤ) : ℝ); nlinarith [abs_nonneg ((γ 1 1 : ℤ) : ℝ)]
  linarith

private lemma norm_rhoPosMat_inv_entry_le (γ : SL(2, ℤ)) (i j : Fin 3) :
    ‖rhoPosMat γ⁻¹ i j‖ ≤
      6 * (((γ 0 0 : ℤ) : ℝ) ^ 2 + ((γ 0 1 : ℤ) : ℝ) ^ 2 +
        ((γ 1 0 : ℤ) : ℝ) ^ 2 + ((γ 1 1 : ℤ) : ℝ) ^ 2) := by
  have h := norm_rhoPosMat_entry_le γ⁻¹ i j
  have h00 : (γ⁻¹ 0 0 : ℤ) = γ 1 1 := by simp [Matrix.SpecialLinearGroup.SL2_inv_expl]
  have h01 : (γ⁻¹ 0 1 : ℤ) = -γ 0 1 := by simp [Matrix.SpecialLinearGroup.SL2_inv_expl]
  have h10 : (γ⁻¹ 1 0 : ℤ) = -γ 1 0 := by simp [Matrix.SpecialLinearGroup.SL2_inv_expl]
  have h11 : (γ⁻¹ 1 1 : ℤ) = γ 0 0 := by simp [Matrix.SpecialLinearGroup.SL2_inv_expl]
  rw [h00, h01, h10, h11] at h
  push_cast at h
  linarith

private lemma rhoPosMat_neg (γ : SL(2, ℤ)) : rhoPosMat (-γ) = rhoPosMat γ := by
  simp only [rhoPosMat, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg,
    neg_mul, mul_neg, neg_neg]

private lemma denom_S_mul (γ : SL(2, ℤ)) (τ : ℍ) :
    UpperHalfPlane.denom ((ModularGroup.S * γ : SL(2, ℤ)) : GL (Fin 2) ℝ) (τ : ℂ) =
      ((γ • τ : ℍ) : ℂ) * UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) (τ : ℂ) := by
  have hden0 : UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) (τ : ℂ) ≠ 0 :=
    UpperHalfPlane.denom_ne_zero _ τ
  have hsmul : ((γ • τ : ℍ) : ℂ) =
      (((γ 0 0 : ℤ) : ℂ) * (τ : ℂ) + (γ 0 1 : ℤ)) /
        UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) (τ : ℂ) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, ModularGroup.denom_apply]; simp
  rw [hsmul, div_mul_cancel₀ _ hden0, ModularGroup.denom_apply]
  have h10 : ((ModularGroup.S * γ : SL(2, ℤ)) 1 0 : ℤ) = γ 0 0 := by
    simp [ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : ((ModularGroup.S * γ : SL(2, ℤ)) 1 1 : ℤ) = γ 0 1 := by
    simp [ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]
  simp [h10, h11]

private lemma denom_Tzpow_mul (m : ℤ) (γ : SL(2, ℤ)) (τ : ℍ) :
    UpperHalfPlane.denom ((ModularGroup.T ^ m * γ : SL(2, ℤ)) : GL (Fin 2) ℝ) (τ : ℂ) =
      UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) (τ : ℂ) := by
  have h10 : ((ModularGroup.T ^ m * γ : SL(2, ℤ)) 1 0 : ℤ) = γ 1 0 := by simp
  have h11 : ((ModularGroup.T ^ m * γ : SL(2, ℤ)) 1 1 : ℤ) = γ 1 1 := by simp
  rw [ModularGroup.denom_apply, ModularGroup.denom_apply, h10, h11]

private lemma matTpow_add_one {σ : ℂ} (hσ2 : σ ^ 2 = 1) (m : ℤ) :
    matTpow σ (m + 1) = matT σ * matTpow σ m := by
  simp only [matTpow]
  by_cases hm : 0 ≤ m
  · have hm1 : 0 ≤ m + 1 := by omega
    simp only [hm, hm1, ↓reduceIte]
    have hna : (m + 1).natAbs = m.natAbs + 1 := by omega
    rw [hna, pow_succ']
  · by_cases hm1 : 0 ≤ m + 1
    · have hm_eq : m = -1 := by omega
      subst hm_eq; simp [matT_mul_matTInv hσ2]
    · simp only [hm, hm1, ↓reduceIte]
      have hna : m.natAbs = (m + 1).natAbs + 1 := by omega
      rw [hna, pow_succ', ← Matrix.mul_assoc, matT_mul_matTInv hσ2, Matrix.one_mul]

private lemma matTpow_sub_one {σ : ℂ} (hσ2 : σ ^ 2 = 1) (m : ℤ) :
    matTpow σ (m - 1) = matTInv σ * matTpow σ m := by
  have h := matTpow_add_one hσ2 (m - 1)
  rw [sub_add_cancel] at h
  calc matTpow σ (m - 1) = 1 * matTpow σ (m - 1) := (Matrix.one_mul _).symm
    _ = (matTInv σ * matT σ) * matTpow σ (m - 1) := by rw [matTInv_mul_matT hσ2]
    _ = matTInv σ * (matT σ * matTpow σ (m - 1)) := Matrix.mul_assoc _ _ _
    _ = matTInv σ * matTpow σ m := by rw [← h]

private lemma matTpow_inv {σ : ℂ} (hσ2 : σ ^ 2 = 1) (m : ℤ) :
    matTpow σ (-m) * matTpow σ m = 1 ∧ matTpow σ m * matTpow σ (-m) = 1 := by
  have hstep : ∀ n : ℕ, matTpow σ (-(n : ℤ)) * matTpow σ (n : ℤ) = 1 ∧
      matTpow σ (n : ℤ) * matTpow σ (-(n : ℤ)) = 1 := by
    intro n; induction n with
    | zero => simp [matTpow]
    | succ n ih =>
      have h1 : -((n + 1 : ℕ) : ℤ) = -((n : ℤ)) - 1 := by push_cast; ring
      have h2 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
      rw [h1, h2, matTpow_sub_one hσ2, matTpow_add_one hσ2]
      constructor
      · calc matTInv σ * matTpow σ (-(n : ℤ)) * (matT σ * matTpow σ (n : ℤ))
            = matTInv σ * (matTpow σ (-(n : ℤ)) * (matTpow σ (n : ℤ) * matT σ)) := by
                have hcomm : matT σ * matTpow σ (n : ℤ) = matTpow σ (n : ℤ) * matT σ := by
                  simp only [matTpow, Nat.cast_nonneg, ↓reduceIte, pow_mul_comm']
                rw [hcomm, Matrix.mul_assoc]
          _ = matTInv σ * ((matTpow σ (-(n : ℤ)) * matTpow σ (n : ℤ)) * matT σ) := by
                rw [Matrix.mul_assoc]
          _ = 1 := by rw [ih.1, Matrix.one_mul, matTInv_mul_matT hσ2]
      · calc matT σ * matTpow σ (n : ℤ) * (matTInv σ * matTpow σ (-(n : ℤ)))
            = matT σ * (matTpow σ (n : ℤ) * (matTpow σ (-(n : ℤ)) * matTInv σ)) := by
                have hcomm : matTInv σ * matTpow σ (-(n : ℤ)) =
                    matTpow σ (-(n : ℤ)) * matTInv σ := by
                  rcases Nat.eq_zero_or_pos n with rfl | hn
                  · simp [matTpow]
                  · have hneg : ¬ (0 : ℤ) ≤ -(n : ℤ) := by omega
                    simp only [matTpow, hneg, ↓reduceIte, pow_mul_comm']
                rw [hcomm, Matrix.mul_assoc]
          _ = matT σ * ((matTpow σ (n : ℤ) * matTpow σ (-(n : ℤ))) * matTInv σ) := by
                rw [Matrix.mul_assoc]
          _ = 1 := by rw [ih.2, Matrix.one_mul, matT_mul_matTInv hσ2]
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · exact hstep n
  · simpa [neg_neg] using (hstep n).symm

private lemma matTpow_comm_T {σ : ℂ} (hσ2 : σ ^ 2 = 1) (m : ℤ) :
    matTpow σ m * matT σ = matT σ * matTpow σ m := by
  have h1 := matTpow_add_one hσ2 m
  have h2 : matTpow σ m * matT σ = matTpow σ (m + 1) := by
    rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
    · simp only [matTpow, Nat.cast_nonneg, Int.natAbs_natCast, ↓reduceIte]
      have hpos : (0 : ℤ) ≤ (n : ℤ) + 1 := by omega
      simp only [hpos, ↓reduceIte]
      have hna : ((n : ℤ) + 1).natAbs = n + 1 := by omega
      rw [hna, pow_succ]
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [matTpow]
      · have hneg : ¬ (0 : ℤ) ≤ -(n : ℤ) := by omega
        by_cases h1n : n = 1
        · subst h1n; simp [matTpow, matTInv_mul_matT hσ2]
        · have hneg1 : ¬ (0 : ℤ) ≤ -(n : ℤ) + 1 := by omega
          simp only [matTpow, hneg, hneg1, ↓reduceIte]
          have hna : (-(n : ℤ)).natAbs = (-(n : ℤ) + 1).natAbs + 1 := by omega
          rw [hna, pow_succ, Matrix.mul_assoc, matTInv_mul_matT hσ2, Matrix.mul_one]
  rw [h2, h1]

private lemma matTpow_comm_TInv {σ : ℂ} (hσ2 : σ ^ 2 = 1) (m : ℤ) :
    matTpow σ m * matTInv σ = matTInv σ * matTpow σ m := by
  calc matTpow σ m * matTInv σ = 1 * (matTpow σ m * matTInv σ) := (Matrix.one_mul _).symm
    _ = (matTInv σ * matT σ) * (matTpow σ m * matTInv σ) := by rw [matTInv_mul_matT hσ2]
    _ = matTInv σ * ((matT σ * matTpow σ m) * matTInv σ) := by simp only [Matrix.mul_assoc]
    _ = matTInv σ * ((matTpow σ m * matT σ) * matTInv σ) := by rw [matTpow_comm_T hσ2]
    _ = matTInv σ * (matTpow σ m * (matT σ * matTInv σ)) := by simp only [Matrix.mul_assoc]
    _ = matTInv σ * matTpow σ m := by rw [matT_mul_matTInv hσ2, Matrix.mul_one]

private def ValidCocycleState (σ : ℂ) (γ : SL(2, ℤ))
    (R A : Matrix (Fin 3) (Fin 3) ℂ) (L : ℝ) : Prop :=
  (σ = 1 → R = rhoPosMat γ⁻¹) ∧
  (σ = -1 → IsG6Block A ∧ R * (matQNeg * A * matQNegInv) = 1 ∧
    (matQNeg * A * matQNegInv) * R = 1 ∧ ‖A 0 1‖ + ‖A 0 2‖ ≤ 2 * L)

private lemma validCocycleState_R_bound {σ : ℂ} (hσ_cases : σ = 1 ∨ σ = -1)
    {τ : ℍ} {γ : SL(2, ℤ)} {R A : Matrix (Fin 3) (Fin 3) ℂ} {L : ℝ}
    (hτre : |τ.re| ≤ 1 / 2) (hτ7 : τ.im ≤ 7 / 10)
    (hwim : τ.im ≤ (γ • τ).im) (hw_norm : ‖((γ • τ : ℍ) : ℂ)‖ ≤ 11 * τ.im⁻¹)
    (_hL0 : 0 ≤ L) (hL_le : L ≤ 10 * τ.im⁻¹)
    (hVS : ValidCocycleState σ γ R A L) (i j : Fin 3) :
    ‖R i j‖ ≤ 40000 * τ.im⁻¹ ^ 4 := by
  have hτim : 0 < τ.im := τ.im_pos
  have hinv_ge : (1 : ℝ) ≤ τ.im⁻¹ := by rw [one_le_inv₀ hτim]; linarith
  rcases hσ_cases with hsp | hsm
  · rw [hVS.1 hsp]
    have h1 := norm_rhoPosMat_inv_entry_le γ i j
    have h2 := sl2z_entries_sq_le τ γ hτre (by linarith) hwim hw_norm
    linarith [show (0 : ℝ) ≤ τ.im⁻¹ ^ 4 by positivity]
  · obtain ⟨hG6, hRA, _, hA_le⟩ := hVS.2 hsm
    obtain ⟨Ainv, hAAi, _, hG6i, hAi_le⟩ := isG6Block_inv hG6
    have hR_eq : R = matQNeg * Ainv * matQNegInv := by
      have h1 : (matQNeg * A * matQNegInv) * (matQNeg * Ainv * matQNegInv) = 1 := by
        calc (matQNeg * A * matQNegInv) * (matQNeg * Ainv * matQNegInv)
            = matQNeg * A * ((matQNegInv * matQNeg) * Ainv) * matQNegInv := by
                simp only [Matrix.mul_assoc]
          _ = matQNeg * (A * Ainv) * matQNegInv := by
                rw [matQNegInv_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hAAi, Matrix.mul_one, matQNeg_mul_inv]
      calc R = R * 1 := (Matrix.mul_one _).symm
        _ = R * ((matQNeg * A * matQNegInv) * (matQNeg * Ainv * matQNegInv)) := by rw [h1]
        _ = (R * (matQNeg * A * matQNegInv)) * (matQNeg * Ainv * matQNegInv) :=
              (Matrix.mul_assoc _ _ _).symm
        _ = matQNeg * Ainv * matQNegInv := by rw [hRA, Matrix.one_mul]
    rw [hR_eq]
    have hb := norm_conj_of_isG6Block hG6i i j
    have hpow4 : (1 : ℝ) ≤ τ.im⁻¹ ^ 4 := one_le_pow₀ hinv_ge
    have h1_4 : τ.im⁻¹ ≤ τ.im⁻¹ ^ 4 := le_self_pow₀ hinv_ge (by norm_num)
    linarith

private lemma validCocycleState_T_upd {σ : ℂ} (hσ2 : σ ^ 2 = 1)
    (g : SL(2, ℤ)) (R0 A0 : Matrix (Fin 3) (Fin 3) ℂ) (L0 : ℝ) (s : ℤ)
    (hV0 : ValidCocycleState σ g R0 A0 L0) :
    ValidCocycleState σ (ModularGroup.T ^ s * g) (R0 * matTpow σ (-s))
      ((matQNegInv * matTpow σ s * matQNeg) * A0) (L0 + (s.natAbs : ℝ)) := by
  constructor
  · intro hsp
    rw [hV0.1 hsp, hsp, matTpow_pos (-s), ← rhoPosMat_mul, _root_.mul_inv_rev, _root_.zpow_neg]
  · intro hsm
    obtain ⟨hG6, hRA, hAR, hAle⟩ := hV0.2 hsm
    subst hsm
    obtain ⟨hG6', hA'le⟩ := isG6Block_matTpow_neg s A0 hG6
    have hQconj : matQNeg * ((matQNegInv * matTpow (-1) s * matQNeg) * A0) * matQNegInv =
        matTpow (-1) s * (matQNeg * A0 * matQNegInv) := by
      calc matQNeg * ((matQNegInv * matTpow (-1) s * matQNeg) * A0) * matQNegInv
          = (matQNeg * matQNegInv) * matTpow (-1) s * matQNeg * A0 * matQNegInv := by
              simp only [Matrix.mul_assoc]
        _ = matTpow (-1) s * (matQNeg * A0 * matQNegInv) := by
              rw [matQNeg_mul_inv, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    refine ⟨hG6', ?_, ?_, by linarith⟩
    · rw [hQconj]
      calc R0 * matTpow (-1) (-s) * (matTpow (-1) s * (matQNeg * A0 * matQNegInv))
          = R0 * ((matTpow (-1) (-s) * matTpow (-1) s) * (matQNeg * A0 * matQNegInv)) := by
              simp only [Matrix.mul_assoc]
        _ = 1 := by rw [(matTpow_inv hσ2 s).1, Matrix.one_mul, hRA]
    · rw [hQconj]
      calc matTpow (-1) s * (matQNeg * A0 * matQNegInv) * (R0 * matTpow (-1) (-s))
          = matTpow (-1) s * (((matQNeg * A0 * matQNegInv) * R0) * matTpow (-1) (-s)) := by
              simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hAR, Matrix.one_mul, (matTpow_inv hσ2 s).2]

private lemma validCocycleState_S_upd {σ : ℂ}
    (γ : SL(2, ℤ)) (R A : Matrix (Fin 3) (Fin 3) ℂ) (L : ℝ)
    (hVS : ValidCocycleState σ γ R A L) :
    ValidCocycleState σ (ModularGroup.S * γ) (R * matS σ)
      ((matQNegInv * matS (-1) * matQNeg) * A) L := by
  constructor
  · intro hsp
    rw [hVS.1 hsp, hsp]
    have hSinv : ModularGroup.S⁻¹ = -ModularGroup.S := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [ModularGroup.S, Matrix.SpecialLinearGroup.SL2_inv_expl]
    rw [_root_.mul_inv_rev, hSinv, mul_neg, rhoPosMat_neg, rhoPosMat_mul, rhoPosMat_S]
  · intro hsm
    obtain ⟨hG6, hRA, hAR, hAle⟩ := hVS.2 hsm
    obtain ⟨hG6', hA'eq⟩ := isG6Block_S_mul hG6
    have hQconj : matQNeg * ((matQNegInv * matS (-1) * matQNeg) * A) * matQNegInv =
        matS (-1) * (matQNeg * A * matQNegInv) := by
      calc matQNeg * ((matQNegInv * matS (-1) * matQNeg) * A) * matQNegInv
          = (matQNeg * matQNegInv) * matS (-1) * matQNeg * A * matQNegInv := by
              simp only [Matrix.mul_assoc]
        _ = matS (-1) * (matQNeg * A * matQNegInv) := by
              rw [matQNeg_mul_inv, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    refine ⟨hG6', ?_, ?_, by linarith⟩
    · rw [hQconj, hsm]
      calc R * matS (-1) * (matS (-1) * (matQNeg * A * matQNegInv))
          = R * ((matS (-1) * matS (-1)) * (matQNeg * A * matQNegInv)) := by
              simp only [Matrix.mul_assoc]
        _ = 1 := by rw [matS_mul_matS (by norm_num), Matrix.one_mul, hRA]
    · rw [hQconj, hsm]
      calc matS (-1) * (matQNeg * A * matQNegInv) * (R * matS (-1))
          = matS (-1) * (((matQNeg * A * matQNegInv) * R) * matS (-1)) := by
              simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hAR, Matrix.one_mul, matS_mul_matS (by norm_num)]

private lemma denom_inv_pow_le {k : ℕ} {τ : ℍ} (g : SL(2, ℤ)) (hgle : (g • τ).im ≤ 1 / τ.im) :
    ‖(UpperHalfPlane.denom (g : GL (Fin 2) ℝ) (τ : ℂ) ^ k)⁻¹‖ ≤ τ.im⁻¹ ^ k := by
  have hτim : 0 < τ.im := τ.im_pos
  rw [norm_inv, norm_pow, ← inv_pow]
  have hns : Complex.normSq (UpperHalfPlane.denom (g : GL (Fin 2) ℝ) (τ : ℂ)) =
      τ.im / (g • τ).im := by
    have him := ModularGroup.im_smul_eq_div_normSq g τ
    rw [him, div_div_cancel₀ (by positivity)]
  have hge : τ.im ^ 2 ≤ Complex.normSq (UpperHalfPlane.denom (g : GL (Fin 2) ℝ) (τ : ℂ)) := by
    rw [hns, le_div_iff₀ (g • τ).im_pos]
    have h1 := mul_le_mul_of_nonneg_left hgle (sq_nonneg τ.im)
    have h2 : τ.im ^ 2 * (1 / τ.im) = τ.im := by field_simp
    linarith
  have hdge : τ.im ≤ ‖UpperHalfPlane.denom (g : GL (Fin 2) ℝ) (τ : ℂ)‖ := by
    rw [Complex.normSq_eq_norm_sq] at hge
    nlinarith [norm_nonneg (UpperHalfPlane.denom (g : GL (Fin 2) ℝ) (τ : ℂ))]
  exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hτim hdge) k

private lemma cocycle_T_shift_bound {k dE : ℕ} {σ : ℂ} (hσ_cases : σ = 1 ∨ σ = -1)
    {E : ℍ → ℂ} {ME : ℝ} (hME : 0 ≤ ME)
    (hE : ∀ τ : ℍ, ‖E τ‖ ≤ ME * (1 + ‖(τ : ℂ)‖) ^ dE * (1 + τ.im⁻¹) ^ dE)
    {U : ℍ → Fin 3 → ℂ}
    (hU_T : ∀ τ : ℍ, U ((1 : ℝ) +ᵥ τ) = matT σ *ᵥ U τ + cocycleTVec k σ E τ)
    {τ : ℍ} {γ' : SL(2, ℤ)} {R' A' : Matrix (Fin 3) (Fin 3) ℂ} {L : ℝ} (m : ℤ)
    (hτre : |τ.re| ≤ 1 / 2) (hτ7 : τ.im ≤ 7 / 10)
    (hw'im_ge : τ.im ≤ (γ' • τ).im) (hw'im_le : (γ' • τ).im ≤ 1 / τ.im)
    (hw're : |(γ' • τ).re| ≤ 2 * τ.im⁻¹) (hm_le : (m.natAbs : ℝ) ≤ 4 * τ.im⁻¹)
    (hL0 : 0 ≤ L) (hLm_le : L + (m.natAbs : ℝ) ≤ 10 * τ.im⁻¹)
    (hVS : ValidCocycleState σ γ' R' A' L) :
    let C_T : ℝ := 3 * (8 : ℝ) ^ (3 * dE) * (2 : ℝ) ^ (k + 2 * dE)
    ValidCocycleState σ (ModularGroup.T ^ m * γ') (R' * matTpow σ (-m))
      ((matQNegInv * matTpow σ m * matQNeg) * A') (L + (m.natAbs : ℝ)) ∧
    ∀ i : Fin 3,
      ‖(R' *ᵥ U (γ' • τ) - (R' * matTpow σ (-m)) *ᵥ U ((m : ℝ) +ᵥ (γ' • τ))) i‖ ≤
        (m.natAbs : ℝ) * (120000 * τ.im⁻¹ ^ 4) * (C_T * ME * τ.im⁻¹ ^ (k + 5 * dE)) := by
  have hσ2 : σ ^ 2 = 1 := by rcases hσ_cases with rfl | rfl <;> norm_num
  have hσ_norm : ‖σ‖ = 1 := by rcases hσ_cases with rfl | rfl <;> simp
  let C_T : ℝ := 3 * (8 : ℝ) ^ (3 * dE) * (2 : ℝ) ^ (k + 2 * dE)
  have hτim : 0 < τ.im := τ.im_pos
  have hinv_ge : (1 : ℝ) ≤ τ.im⁻¹ := by rw [one_le_inv₀ hτim]; linarith
  refine ⟨validCocycleState_T_upd hσ2 γ' R' A' L m hVS, ?_⟩
  have hstep_vec : ∀ (r : ℤ), (r.natAbs : ℝ) ≤ (m.natAbs : ℝ) →
      ∀ j : Fin 3,
        ‖cocycleTVec k σ E ((r : ℝ) +ᵥ (γ' • τ)) j‖ ≤ C_T * ME * τ.im⁻¹ ^ (k + 5 * dE) := by
    intro r hr j
    let w : ℍ := (r : ℝ) +ᵥ (γ' • τ)
    have hwim : τ.im ≤ w.im := by simpa [w, UpperHalfPlane.vadd_im] using hw'im_ge
    have hwinv : 1 + w.im⁻¹ ≤ 2 * τ.im⁻¹ := by
      have : w.im⁻¹ ≤ τ.im⁻¹ := inv_anti₀ hτim hwim
      linarith
    have hwnorm : 1 + ‖(w : ℂ)‖ ≤ 8 * τ.im⁻¹ := by
      have hre : |w.re| ≤ 6 * τ.im⁻¹ := by
        have hwre : w.re = (r : ℝ) + (γ' • τ).re := by simp [w]
        rw [hwre]
        have hr_abs : |(r : ℝ)| ≤ 4 * τ.im⁻¹ := by
          have h1 : |(r : ℝ)| = (r.natAbs : ℝ) := by
            rcases Int.natAbs_eq r with h | h <;> [rw [h]; rw [h]] <;> simp
          linarith
        linarith [abs_add_le (r : ℝ) (γ' • τ).re]
      have him : w.im ≤ τ.im⁻¹ := by
        have : w.im = (γ' • τ).im := by simp [w, UpperHalfPlane.vadd_im]
        rw [this]; simpa [one_div] using hw'im_le
      have htri := norm_le_abs_re_add_abs_im (w : ℂ)
      rw [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, abs_of_pos w.im_pos] at htri
      linarith
    have hb := norm_cocycleTVec_le (k := k) hσ_norm hME hE w j
    have hp1 : (1 + ‖(w : ℂ)‖) ^ (3 * dE) ≤ (8 : ℝ) ^ (3 * dE) * τ.im⁻¹ ^ (3 * dE) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hwnorm _
    have hp2 : (1 + w.im⁻¹) ^ (k + 2 * dE) ≤ (2 : ℝ) ^ (k + 2 * dE) * τ.im⁻¹ ^ (k + 2 * dE) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hwinv _
    have hexp : 3 * dE + (k + 2 * dE) = k + 5 * dE := by omega
    calc ‖cocycleTVec k σ E w j‖
        ≤ 3 * ME * (1 + ‖(w : ℂ)‖) ^ (3 * dE) * (1 + w.im⁻¹) ^ (k + 2 * dE) := hb
      _ ≤ 3 * ME * ((8 : ℝ) ^ (3 * dE) * τ.im⁻¹ ^ (3 * dE)) *
            ((2 : ℝ) ^ (k + 2 * dE) * τ.im⁻¹ ^ (k + 2 * dE)) := by gcongr
      _ = C_T * ME * (τ.im⁻¹ ^ (3 * dE) * τ.im⁻¹ ^ (k + 2 * dE)) := by simp only [C_T]; ring
      _ = C_T * ME * τ.im⁻¹ ^ (k + 5 * dE) := by rw [← pow_add, hexp]
  have hR_step : ∀ (r : ℤ), (r.natAbs : ℝ) ≤ (m.natAbs : ℝ) →
      ∀ i j : Fin 3, ‖(R' * matTpow σ (-r)) i j‖ ≤ 40000 * τ.im⁻¹ ^ 4 := by
    intro r hr i j
    have hV := validCocycleState_T_upd hσ2 γ' R' A' L r hVS
    have hwn : ‖(((ModularGroup.T ^ r * γ') • τ : ℍ) : ℂ)‖ ≤ 11 * τ.im⁻¹ := by
      have hsm : (ModularGroup.T ^ r * γ') • τ = (r : ℝ) +ᵥ (γ' • τ) := by
        rw [mul_smul, UpperHalfPlane.modular_T_zpow_smul]
      rw [hsm]
      have hr_abs : |(r : ℝ)| ≤ 4 * τ.im⁻¹ := by
        have h1 : |(r : ℝ)| = (r.natAbs : ℝ) := by
          rcases Int.natAbs_eq r with h | h <;> [rw [h]; rw [h]] <;> simp
        linarith
      have htri := norm_le_abs_re_add_abs_im (((r : ℝ) +ᵥ (γ' • τ) : ℍ) : ℂ)
      rw [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, UpperHalfPlane.vadd_im,
        abs_of_pos (γ' • τ).im_pos] at htri
      have hre : ((r : ℝ) +ᵥ (γ' • τ)).re = (r : ℝ) + (γ' • τ).re := by simp
      rw [hre] at htri
      have him' : (γ' • τ).im ≤ τ.im⁻¹ := by simpa [one_div] using hw'im_le
      linarith [abs_add_le (r : ℝ) (γ' • τ).re]
    have hwim' : τ.im ≤ ((ModularGroup.T ^ r * γ') • τ).im := by
      rw [mul_smul, UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.vadd_im]
      exact hw'im_ge
    exact validCocycleState_R_bound hσ_cases hτre hτ7 hwim' hwn (by positivity) (by linarith) hV i j
  have hpos_ind : ∀ n : ℕ, (n : ℝ) ≤ (m.natAbs : ℝ) → ∀ i : Fin 3,
      ‖(R' *ᵥ U (γ' • τ) - (R' * matTpow σ (-(n : ℤ))) *ᵥ U ((n : ℝ) +ᵥ (γ' • τ))) i‖ ≤
        (n : ℝ) * (120000 * τ.im⁻¹ ^ 4) * (C_T * ME * τ.im⁻¹ ^ (k + 5 * dE)) := by
    intro n
    induction n with
    | zero => intro _ i; simp [matTpow]
    | succ n ih =>
      intro hn i
      have hn' : (n : ℝ) ≤ (m.natAbs : ℝ) := by push_cast at hn; linarith
      have hstep1 :
          (R' * matTpow σ (-(n : ℤ))) *ᵥ U ((n : ℝ) +ᵥ (γ' • τ)) -
            (R' * matTpow σ (-((n + 1 : ℕ) : ℤ))) *ᵥ U (((n + 1 : ℕ) : ℝ) +ᵥ (γ' • τ)) =
          -((R' * matTpow σ (-((n + 1 : ℕ) : ℤ))) *ᵥ
            cocycleTVec k σ E ((n : ℝ) +ᵥ (γ' • τ))) := by
        have h1 : (((n + 1 : ℕ) : ℝ) +ᵥ (γ' • τ)) = (1 : ℝ) +ᵥ ((n : ℝ) +ᵥ (γ' • τ)) := by
          rw [vadd_vadd]; congr 1; push_cast; ring
        rw [h1, hU_T, Matrix.mulVec_add]
        have hmat : (R' * matTpow σ (-((n + 1 : ℕ) : ℤ))) * matT σ =
            R' * matTpow σ (-(n : ℤ)) := by
          have heq : -((n + 1 : ℕ) : ℤ) = -((n : ℤ)) - 1 := by push_cast; ring
          rw [heq, matTpow_sub_one hσ2, ← matTpow_comm_TInv hσ2,
            Matrix.mul_assoc R', Matrix.mul_assoc (matTpow σ (-(n : ℤ))),
            matTInv_mul_matT hσ2, Matrix.mul_one]
        rw [Matrix.mulVec_mulVec, hmat]
        ext j; simp
      have hsplit : (R' *ᵥ U (γ' • τ) -
          (R' * matTpow σ (-((n + 1 : ℕ) : ℤ))) *ᵥ U (((n + 1 : ℕ) : ℝ) +ᵥ (γ' • τ))) i =
          (R' *ᵥ U (γ' • τ) - (R' * matTpow σ (-(n : ℤ))) *ᵥ U ((n : ℝ) +ᵥ (γ' • τ))) i +
          ((R' * matTpow σ (-(n : ℤ))) *ᵥ U ((n : ℝ) +ᵥ (γ' • τ)) -
            (R' * matTpow σ (-((n + 1 : ℕ) : ℤ))) *ᵥ U (((n + 1 : ℕ) : ℝ) +ᵥ (γ' • τ))) i := by
        simp only [Pi.sub_apply]; ring
      rw [hsplit, hstep1, Pi.neg_apply]
      have htri := norm_add_le
        ((R' *ᵥ U (γ' • τ) - (R' * matTpow σ (-(n : ℤ))) *ᵥ U ((n : ℝ) +ᵥ (γ' • τ))) i)
        (-((R' * matTpow σ (-((n + 1 : ℕ) : ℤ))) *ᵥ
          cocycleTVec k σ E ((n : ℝ) +ᵥ (γ' • τ))) i)
      rw [norm_neg] at htri
      have hterm := norm_mulVec_fin3_le
        (hR_step ((n + 1 : ℕ) : ℤ) (by simpa only [Int.natAbs_natCast] using hn))
        (hstep_vec (n : ℤ) (by simpa only [Int.natAbs_natCast] using hn')) i
      have hih := ih hn' i
      simp only [Int.cast_natCast] at hterm
      push_cast at htri hterm ⊢
      linarith
  have hneg_ind : ∀ n : ℕ, (n : ℝ) ≤ (m.natAbs : ℝ) → ∀ i : Fin 3,
      ‖(R' *ᵥ U (γ' • τ) - (R' * matTpow σ (n : ℤ)) *ᵥ U ((-(n : ℝ)) +ᵥ (γ' • τ))) i‖ ≤
        (n : ℝ) * (120000 * τ.im⁻¹ ^ 4) * (C_T * ME * τ.im⁻¹ ^ (k + 5 * dE)) := by
    intro n
    induction n with
    | zero => intro _ i; simp [matTpow]
    | succ n ih =>
      intro hn i
      have hn' : (n : ℝ) ≤ (m.natAbs : ℝ) := by push_cast at hn; linarith
      have hstep1 :
          (R' * matTpow σ (n : ℤ)) *ᵥ U ((-(n : ℝ)) +ᵥ (γ' • τ)) -
            (R' * matTpow σ ((n + 1 : ℕ) : ℤ)) *ᵥ U ((-((n + 1 : ℕ) : ℝ)) +ᵥ (γ' • τ)) =
          (R' * matTpow σ (n : ℤ)) *ᵥ
            cocycleTVec k σ E ((-((n + 1 : ℕ) : ℝ)) +ᵥ (γ' • τ)) := by
        have h1 : (-(n : ℝ)) +ᵥ (γ' • τ) =
            (1 : ℝ) +ᵥ ((-((n + 1 : ℕ) : ℝ)) +ᵥ (γ' • τ)) := by
          rw [vadd_vadd]; congr 1; push_cast; ring
        rw [h1, hU_T, Matrix.mulVec_add, Matrix.mulVec_mulVec]
        have hmat : (R' * matTpow σ (n : ℤ)) * matT σ = R' * matTpow σ ((n + 1 : ℕ) : ℤ) := by
          have heq : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
          rw [heq, matTpow_add_one hσ2, ← matTpow_comm_T hσ2, Matrix.mul_assoc]
        rw [hmat]
        ext j; simp
      have hsplit : (R' *ᵥ U (γ' • τ) -
          (R' * matTpow σ ((n + 1 : ℕ) : ℤ)) *ᵥ U ((-((n + 1 : ℕ) : ℝ)) +ᵥ (γ' • τ))) i =
          (R' *ᵥ U (γ' • τ) - (R' * matTpow σ (n : ℤ)) *ᵥ U ((-(n : ℝ)) +ᵥ (γ' • τ))) i +
          ((R' * matTpow σ (n : ℤ)) *ᵥ U ((-(n : ℝ)) +ᵥ (γ' • τ)) -
            (R' * matTpow σ ((n + 1 : ℕ) : ℤ)) *ᵥ U ((-((n + 1 : ℕ) : ℝ)) +ᵥ (γ' • τ))) i := by
        simp only [Pi.sub_apply]; ring
      rw [hsplit, hstep1]
      have htri := norm_add_le
        ((R' *ᵥ U (γ' • τ) - (R' * matTpow σ (n : ℤ)) *ᵥ U ((-(n : ℝ)) +ᵥ (γ' • τ))) i)
        (((R' * matTpow σ (n : ℤ)) *ᵥ
          cocycleTVec k σ E ((-((n + 1 : ℕ) : ℝ)) +ᵥ (γ' • τ))) i)
      have hterm := norm_mulVec_fin3_le
        (hR_step (-(n : ℤ)) (by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hn'))
        (hstep_vec (-((n + 1 : ℕ) : ℤ))
          (by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hn)) i
      have hih := ih hn' i
      simp only [neg_neg, Int.cast_neg, Int.cast_natCast] at hterm
      push_cast at htri hterm ⊢
      linarith
  intro i
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · simpa using hpos_ind n le_rfl i
  · simpa [neg_neg] using hneg_ind n (by simp) i

private lemma global_cocycle_ind {k d₀ dE : ℕ} {σ : ℂ} (hσ_cases : σ = 1 ∨ σ = -1)
    {E : ℍ → ℂ} {ME M₀ : ℝ} (hME : 0 ≤ ME) (hM₀ : 0 ≤ M₀)
    (hE : ∀ τ : ℍ, ‖E τ‖ ≤ ME * (1 + ‖(τ : ℂ)‖) ^ dE * (1 + τ.im⁻¹) ^ dE)
    {U : ℍ → Fin 3 → ℂ}
    (hU_S : ∀ τ : ℍ, ((τ : ℂ) ^ k)⁻¹ • U (ModularGroup.S • τ) = matS σ *ᵥ U τ + cocycleSVec E τ)
    (hU_T : ∀ τ : ℍ, U ((1 : ℝ) +ᵥ τ) = matT σ *ᵥ U τ + cocycleTVec k σ E τ)
    (hU_base : ∀ τ : ℍ, |τ.re| ≤ 1 / 2 → (7 / 10 : ℝ) < τ.im →
      ∀ i : Fin 3, ‖U τ i‖ ≤ M₀ * (1 + τ.im) ^ d₀)
    (n : ℕ) (τ : ℍ) (γ : SL(2, ℤ)) (R A : Matrix (Fin 3) (Fin 3) ℂ) (L : ℝ)
    (hτre : |τ.re| ≤ 1 / 2) (hτ7 : τ.im ≤ 7 / 10)
    (hwre : |(γ • τ).re| ≤ 1 / 2) (hwim_ge : τ.im ≤ (γ • τ).im) (hwim_le : (γ • τ).im ≤ 1 / τ.im)
    (hgt : (7 / 10 : ℝ) * (3 / 4 : ℝ) ^ n < (γ • τ).im)
    (hL0 : 0 ≤ L) (hPot : L + 4 / (γ • τ).im + (n : ℝ) ≤ 10 * τ.im⁻¹)
    (hVS : ValidCocycleState σ γ R A L) (i : Fin 3) :
    let C_T : ℝ := 3 * (8 : ℝ) ^ (3 * dE) * (2 : ℝ) ^ (k + 2 * dE)
    let C_base : ℝ := 120000 * (2 : ℝ) ^ d₀
    let C_S : ℝ := 120000 * (6 : ℝ) ^ dE
    let C_step : ℝ := C_S + 480000 * C_T
    ‖((UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) (τ : ℂ) ^ k)⁻¹ • (R *ᵥ U (γ • τ))) i‖ ≤
      C_base * M₀ * τ.im⁻¹ ^ (k + d₀ + 4) +
        (n : ℝ) * C_step * ME * τ.im⁻¹ ^ (2 * k + 5 * dE + 5) := by
  have hσ2 : σ ^ 2 = 1 := by rcases hσ_cases with rfl | rfl <;> norm_num
  let C_T : ℝ := 3 * (8 : ℝ) ^ (3 * dE) * (2 : ℝ) ^ (k + 2 * dE)
  let C_base : ℝ := 120000 * (2 : ℝ) ^ d₀
  let C_S : ℝ := 120000 * (6 : ℝ) ^ dE
  let C_step : ℝ := C_S + 480000 * C_T
  induction n generalizing τ γ R A L with
  | zero =>
    have hτim : 0 < τ.im := τ.im_pos
    have hinv_ge : (1 : ℝ) ≤ τ.im⁻¹ := by rw [one_le_inv₀ hτim]; linarith
    have hwgt : (7 / 10 : ℝ) < (γ • τ).im := by simpa using hgt
    have hw_norm : ‖((γ • τ : ℍ) : ℂ)‖ ≤ 11 * τ.im⁻¹ := by
      have htri := norm_le_abs_re_add_abs_im ((γ • τ : ℍ) : ℂ)
      rw [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, abs_of_pos (γ • τ).im_pos] at htri
      have : (γ • τ).im ≤ τ.im⁻¹ := by simpa [one_div] using hwim_le
      linarith
    have hL_le : L ≤ 10 * τ.im⁻¹ := by
      have : 0 < 4 / (γ • τ).im := by positivity
      linarith
    have hR := validCocycleState_R_bound hσ_cases hτre hτ7 hwim_ge hw_norm hL0 hL_le hVS
    have hden := denom_inv_pow_le (k := k) γ hwim_le
    have hUw : ∀ j, ‖U (γ • τ) j‖ ≤ M₀ * (2 : ℝ) ^ d₀ * τ.im⁻¹ ^ d₀ := fun j => by
      have hb := hU_base (γ • τ) hwre hwgt j
      have h1 : 1 + (γ • τ).im ≤ 2 * τ.im⁻¹ := by
        have : (γ • τ).im ≤ τ.im⁻¹ := by simpa [one_div] using hwim_le
        linarith
      have hp : (1 + (γ • τ).im) ^ d₀ ≤ (2 : ℝ) ^ d₀ * τ.im⁻¹ ^ d₀ := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 d₀
      calc ‖U (γ • τ) j‖ ≤ M₀ * (1 + (γ • τ).im) ^ d₀ := hb
        _ ≤ M₀ * ((2 : ℝ) ^ d₀ * τ.im⁻¹ ^ d₀) := by gcongr
        _ = M₀ * (2 : ℝ) ^ d₀ * τ.im⁻¹ ^ d₀ := by ring
    have hmv := norm_mulVec_fin3_le hR hUw i
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Nat.cast_zero, zero_mul, add_zero]
    have hexp : k + 4 + d₀ = k + d₀ + 4 := by omega
    calc ‖(UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) (τ : ℂ) ^ k)⁻¹‖ * ‖(R *ᵥ U (γ • τ)) i‖
        ≤ τ.im⁻¹ ^ k * (3 * (40000 * τ.im⁻¹ ^ 4) * (M₀ * (2 : ℝ) ^ d₀ * τ.im⁻¹ ^ d₀)) := by gcongr
      _ = C_base * M₀ * (τ.im⁻¹ ^ k * τ.im⁻¹ ^ 4 * τ.im⁻¹ ^ d₀) := by simp only [C_base]; ring
      _ = C_base * M₀ * τ.im⁻¹ ^ (k + d₀ + 4) := by rw [← pow_add, ← pow_add, hexp]
  | succ n ih =>
    have hτim : 0 < τ.im := τ.im_pos
    have hinv_ge : (1 : ℝ) ≤ τ.im⁻¹ := by rw [one_le_inv₀ hτim]; linarith
    by_cases hwgt : (7 / 10 : ℝ) < (γ • τ).im
    · have h0 := ih τ γ R A L hτre hτ7 hwre hwim_ge hwim_le
        (lt_of_le_of_lt (by
          have : (3 / 4 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          nlinarith) hwgt) hL0 (by push_cast at hPot; linarith) hVS
      have hnonneg : 0 ≤ C_step * ME * τ.im⁻¹ ^ (2 * k + 5 * dE + 5) := by positivity
      dsimp only at h0 ⊢
      push_cast; linarith
    · push Not at hwgt
      let w : ℍ := γ • τ
      have hwim : 0 < w.im := w.im_pos
      have hwns : Complex.normSq (w : ℂ) < 3 / 4 := by
        have h1 : Complex.normSq (w : ℂ) = w.re ^ 2 + w.im ^ 2 := by
          simp only [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]; ring
        have hre2 : w.re ^ 2 ≤ 1 / 4 := by
          have := sq_abs w.re; nlinarith [abs_nonneg w.re]
        have him2 : w.im ^ 2 ≤ 49 / 100 := by nlinarith
        linarith
      have hwns_pos : 0 < Complex.normSq (w : ℂ) := Complex.normSq_pos.mpr w.ne_zero
      let w' : ℍ := ModularGroup.S • w
      have hw'im_eq : w'.im = w.im / Complex.normSq (w : ℂ) := by
        rw [show w' = ModularGroup.S • w from rfl, UpperHalfPlane.modular_S_smul]
        change ((-(w : ℂ))⁻¹).im = _
        rw [inv_neg]
        simp [Complex.inv_im]; ring
      have hw'im_gt : (4 / 3 : ℝ) * w.im < w'.im := by
        rw [hw'im_eq, lt_div_iff₀ hwns_pos]; nlinarith
      have hw'im_le : w'.im ≤ 1 / τ.im := by
        rw [hw'im_eq, div_le_iff₀ hwns_pos]
        have hge : w.im ^ 2 ≤ Complex.normSq (w : ℂ) := by
          simp only [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
          nlinarith [sq_nonneg w.re]
        have h1 : w.im ≤ (1 / τ.im) * w.im ^ 2 := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hτim]; nlinarith
        nlinarith [one_div_pos.mpr hτim]
      have hw'im_ge : τ.im ≤ w'.im := by linarith
      have hw're_le : |w'.re| ≤ 1 / w.im := by
        have h1 : |w'.re| ≤ ‖(w' : ℂ)‖ := by
          simpa [UpperHalfPlane.coe_re] using Complex.abs_re_le_norm (w' : ℂ)
        have h2 : ‖(w' : ℂ)‖ = ‖(w : ℂ)‖⁻¹ := by
          rw [show w' = ModularGroup.S • w from rfl, UpperHalfPlane.modular_S_smul]
          change ‖(-(w : ℂ))⁻¹‖ = _
          simp
        have h3 : w.im ≤ ‖(w : ℂ)‖ := by
          simpa [UpperHalfPlane.coe_im, abs_of_pos hwim] using Complex.abs_im_le_norm (w : ℂ)
        rw [h2] at h1
        rw [one_div]
        exact h1.trans (inv_anti₀ hwim h3)
      let m : ℤ := -round w'.re
      let γ' : SL(2, ℤ) := ModularGroup.S * γ
      let γ₁ : SL(2, ℤ) := ModularGroup.T ^ m * γ'
      have hm_nat_le : (m.natAbs : ℝ) ≤ 1 / w.im + 1 := by
        have hr : |w'.re - (round w'.re : ℝ)| ≤ 1 / 2 := abs_sub_round w'.re
        have habs : |(round w'.re : ℝ)| ≤ |w'.re| + 1 / 2 := by
          have := abs_sub_abs_le_abs_sub (round w'.re : ℝ) w'.re
          rw [abs_sub_comm] at this; linarith
        have hmeq : (m.natAbs : ℝ) = |(round w'.re : ℝ)| := by
          simp only [m, Int.natAbs_neg]
          rcases Int.natAbs_eq (round w'.re) with h | h <;> [rw [h]; rw [h]] <;> simp
        linarith
      have h4w_drop : 4 / w'.im < 4 / w.im - 1 / w.im := by
        have h1 : 4 / w'.im < 4 / ((4 / 3 : ℝ) * w.im) :=
          div_lt_div_of_pos_left (by norm_num) (by positivity) hw'im_gt
        have h2 : 4 / ((4 / 3 : ℝ) * w.im) = 3 / w.im := by field_simp
        have h3 : 4 / w.im - 1 / w.im = 3 / w.im := by ring
        linarith
      let R' : Matrix (Fin 3) (Fin 3) ℂ := R * matS σ
      let A' : Matrix (Fin 3) (Fin 3) ℂ := (matQNegInv * matS (-1) * matQNeg) * A
      have hVS' : ValidCocycleState σ γ' R' A' L := validCocycleState_S_upd γ R A L hVS
      have hγ'_eq : γ' • τ = w' := by simp [γ', w', w, mul_smul]
      have hγ₁_eq : γ₁ • τ = (m : ℝ) +ᵥ w' := by
        rw [show γ₁ = ModularGroup.T ^ m * γ' from rfl, mul_smul, hγ'_eq,
          UpperHalfPlane.modular_T_zpow_smul]
      have hm_le_4 : (m.natAbs : ℝ) ≤ 4 * τ.im⁻¹ := by
        have : 1 / w.im ≤ τ.im⁻¹ := by rw [one_div]; exact inv_anti₀ hτim hwim_ge
        linarith
      have hL_pot_new : (L + (m.natAbs : ℝ)) + 4 / (γ₁ • τ).im + (n : ℝ) ≤ 10 * τ.im⁻¹ := by
        rw [hγ₁_eq, UpperHalfPlane.vadd_im]
        push_cast at hPot; linarith
      have hLm_le_10 : L + (m.natAbs : ℝ) ≤ 10 * τ.im⁻¹ := by
        have : 0 < 4 / (γ₁ • τ).im := by positivity
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      have hw're_le_2 : |(γ' • τ).re| ≤ 2 * τ.im⁻¹ := by
        rw [hγ'_eq]
        have : 1 / w.im ≤ τ.im⁻¹ := by rw [one_div]; exact inv_anti₀ hτim hwim_ge
        linarith
      obtain ⟨hVS₁, hT_err⟩ := cocycle_T_shift_bound hσ_cases hME hE hU_T m hτre hτ7
        (hγ'_eq ▸ hw'im_ge) (hγ'_eq ▸ hw'im_le) hw're_le_2 hm_le_4 hL0 hLm_le_10 hVS'
      have hw₁re : |(γ₁ • τ).re| ≤ 1 / 2 := by
        rw [hγ₁_eq]
        have h1 : ((m : ℝ) +ᵥ w').re = w'.re - (round w'.re : ℝ) := by simp [m]; ring
        rw [h1]; exact abs_sub_round w'.re
      have hw₁im_gt : (7 / 10 : ℝ) * (3 / 4 : ℝ) ^ n < (γ₁ • τ).im := by
        rw [hγ₁_eq, UpperHalfPlane.vadd_im]
        have h1 : (7 / 10 : ℝ) * (3 / 4 : ℝ) ^ (n + 1) =
            (3 / 4 : ℝ) * ((7 / 10 : ℝ) * (3 / 4 : ℝ) ^ n) := by rw [pow_succ]; ring
        rw [h1] at hgt
        nlinarith
      have hih := ih τ γ₁ (R' * matTpow σ (-m))
        ((matQNegInv * matTpow σ m * matQNeg) * A') (L + (m.natAbs : ℝ))
        hτre hτ7 hw₁re (by rw [hγ₁_eq, UpperHalfPlane.vadd_im]; exact hw'im_ge)
        (by rw [hγ₁_eq, UpperHalfPlane.vadd_im]; exact hw'im_le)
        hw₁im_gt (by positivity) hL_pot_new hVS₁
      have hS_step_id : U w = matS σ *ᵥ (((w : ℂ) ^ k)⁻¹ • U w' - cocycleSVec E w) := by
        rw [hU_S w, add_sub_cancel_right, Matrix.mulVec_mulVec, matS_mul_matS hσ2,
          Matrix.one_mulVec]
      have hden_γ' : UpperHalfPlane.denom (γ' : GL (Fin 2) ℝ) (τ : ℂ) =
          (w : ℂ) * UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) (τ : ℂ) := denom_S_mul γ τ
      have hden_γ₁ : UpperHalfPlane.denom (γ₁ : GL (Fin 2) ℝ) (τ : ℂ) =
          UpperHalfPlane.denom (γ' : GL (Fin 2) ℝ) (τ : ℂ) := denom_Tzpow_mul m γ' τ
      have hvec_decomp :
          ((UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) (τ : ℂ) ^ k)⁻¹ • (R *ᵥ U w)) i =
          ((UpperHalfPlane.denom (γ₁ : GL (Fin 2) ℝ) (τ : ℂ) ^ k)⁻¹ •
            ((R' * matTpow σ (-m)) *ᵥ U (γ₁ • τ))) i +
          ((UpperHalfPlane.denom (γ' : GL (Fin 2) ℝ) (τ : ℂ) ^ k)⁻¹ •
            (R' *ᵥ U (γ' • τ) - (R' * matTpow σ (-m)) *ᵥ U ((m : ℝ) +ᵥ (γ' • τ)))) i -
          ((UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) (τ : ℂ) ^ k)⁻¹ •
            (R' *ᵥ cocycleSVec E w)) i := by
        rw [hS_step_id, Matrix.mulVec_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul]
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, R', hγ'_eq, hγ₁_eq, hden_γ₁, hden_γ',
          mul_pow, mul_inv]
        ring
      dsimp only at hih ⊢
      rw [show γ • τ = w from rfl, hvec_decomp]
      have hden_γ := denom_inv_pow_le (k := k) γ hwim_le
      have hden_γ'_le := denom_inv_pow_le (k := k) γ' (hγ'_eq ▸ hw'im_le)
      have hR'_bound : ∀ a b : Fin 3, ‖R' a b‖ ≤ 40000 * τ.im⁻¹ ^ 4 := by
        have hw'n : ‖((γ' • τ : ℍ) : ℂ)‖ ≤ 11 * τ.im⁻¹ := by
          have htri := norm_le_abs_re_add_abs_im ((γ' • τ : ℍ) : ℂ)
          rw [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, abs_of_pos (γ' • τ).im_pos] at htri
          have : (γ' • τ).im ≤ τ.im⁻¹ := by rw [hγ'_eq]; simpa [one_div] using hw'im_le
          linarith
        exact validCocycleState_R_bound hσ_cases hτre hτ7 (hγ'_eq ▸ hw'im_ge) hw'n hL0
          (by have hm0 : (0 : ℝ) ≤ (m.natAbs : ℝ) := Nat.cast_nonneg _; linarith [hLm_le_10]) hVS'
      have hEw_bound : ∀ j : Fin 3, ‖cocycleSVec E w j‖ ≤ ME * (6 : ℝ) ^ dE * τ.im⁻¹ ^ dE := by
        intro j; fin_cases j
        · simp only [cocycleSVec]
          have hwn : 1 + ‖(w : ℂ)‖ ≤ 3 := by
            have htri := norm_le_abs_re_add_abs_im (w : ℂ)
            rw [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, abs_of_pos hwim] at htri
            linarith
          have hwinv : 1 + w.im⁻¹ ≤ 2 * τ.im⁻¹ := by
            have : w.im⁻¹ ≤ τ.im⁻¹ := inv_anti₀ hτim hwim_ge
            linarith
          have hbase := hE w
          have hp1 : (1 + ‖(w : ℂ)‖) ^ dE ≤ (3 : ℝ) ^ dE :=
            pow_le_pow_left₀ (by positivity) hwn dE
          have hp2 : (1 + w.im⁻¹) ^ dE ≤ (2 : ℝ) ^ dE * τ.im⁻¹ ^ dE := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hwinv dE
          calc ‖E w‖ ≤ ME * (1 + ‖(w : ℂ)‖) ^ dE * (1 + w.im⁻¹) ^ dE := hbase
            _ ≤ ME * (3 : ℝ) ^ dE * ((2 : ℝ) ^ dE * τ.im⁻¹ ^ dE) := by gcongr
            _ = ME * ((3 : ℝ) ^ dE * (2 : ℝ) ^ dE) * τ.im⁻¹ ^ dE := by ring
            _ = ME * (6 : ℝ) ^ dE * τ.im⁻¹ ^ dE := by
                  rw [show (3 : ℝ) ^ dE * (2 : ℝ) ^ dE = (6 : ℝ) ^ dE by rw [← mul_pow]; norm_num]
        · change ‖(0 : ℂ)‖ ≤ _; rw [norm_zero]; positivity
        · change ‖(0 : ℂ)‖ ≤ _; rw [norm_zero]; positivity
      have hS_err_bound :
          ‖((UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) (τ : ℂ) ^ k)⁻¹ •
            (R' *ᵥ cocycleSVec E w)) i‖ ≤
          C_S * ME * τ.im⁻¹ ^ (2 * k + 5 * dE + 5) := by
        simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
        have hmv := norm_mulVec_fin3_le hR'_bound hEw_bound i
        have hpow_le : τ.im⁻¹ ^ (k + 4 + dE) ≤ τ.im⁻¹ ^ (2 * k + 5 * dE + 5) :=
          pow_le_pow_right₀ hinv_ge (by omega)
        calc ‖(UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) (τ : ℂ) ^ k)⁻¹‖ *
              ‖(R' *ᵥ cocycleSVec E w) i‖
            ≤ τ.im⁻¹ ^ k * (3 * (40000 * τ.im⁻¹ ^ 4) * (ME * (6 : ℝ) ^ dE * τ.im⁻¹ ^ dE)) := by
              gcongr
          _ = C_S * ME * (τ.im⁻¹ ^ k * τ.im⁻¹ ^ 4 * τ.im⁻¹ ^ dE) := by simp only [C_S]; ring
          _ = C_S * ME * τ.im⁻¹ ^ (k + 4 + dE) := by rw [← pow_add, ← pow_add]
          _ ≤ C_S * ME * τ.im⁻¹ ^ (2 * k + 5 * dE + 5) := by gcongr
      have hT_err_bound :
          ‖((UpperHalfPlane.denom (γ' : GL (Fin 2) ℝ) (τ : ℂ) ^ k)⁻¹ •
            (R' *ᵥ U (γ' • τ) - (R' * matTpow σ (-m)) *ᵥ U ((m : ℝ) +ᵥ (γ' • τ)))) i‖ ≤
          480000 * C_T * ME * τ.im⁻¹ ^ (2 * k + 5 * dE + 5) := by
        simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
        have h1 := hT_err i
        have hexp : k + 1 + 4 + (k + 5 * dE) = 2 * k + 5 * dE + 5 := by omega
        calc ‖(UpperHalfPlane.denom (γ' : GL (Fin 2) ℝ) (τ : ℂ) ^ k)⁻¹‖ *
              ‖(R' *ᵥ U (γ' • τ) - (R' * matTpow σ (-m)) *ᵥ U ((m : ℝ) +ᵥ (γ' • τ))) i‖
            ≤ τ.im⁻¹ ^ k * ((4 * τ.im⁻¹) * (120000 * τ.im⁻¹ ^ 4) *
                (C_T * ME * τ.im⁻¹ ^ (k + 5 * dE))) := by
              refine mul_le_mul hden_γ'_le ?_ (norm_nonneg _) (by positivity)
              exact h1.trans (by gcongr)
          _ = 480000 * C_T * ME *
                (τ.im⁻¹ ^ k * τ.im⁻¹ ^ 1 * τ.im⁻¹ ^ 4 * τ.im⁻¹ ^ (k + 5 * dE)) := by ring
          _ = 480000 * C_T * ME * τ.im⁻¹ ^ (2 * k + 5 * dE + 5) := by
                rw [← pow_add, ← pow_add, ← pow_add, hexp]
      have htri1 := norm_sub_le
        (((UpperHalfPlane.denom (γ₁ : GL (Fin 2) ℝ) (τ : ℂ) ^ k)⁻¹ •
            ((R' * matTpow σ (-m)) *ᵥ U (γ₁ • τ))) i +
          ((UpperHalfPlane.denom (γ' : GL (Fin 2) ℝ) (τ : ℂ) ^ k)⁻¹ •
            (R' *ᵥ U (γ' • τ) - (R' * matTpow σ (-m)) *ᵥ U ((m : ℝ) +ᵥ (γ' • τ)))) i)
        (((UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) (τ : ℂ) ^ k)⁻¹ •
            (R' *ᵥ cocycleSVec E w)) i)
      have htri2 := norm_add_le
        (((UpperHalfPlane.denom (γ₁ : GL (Fin 2) ℝ) (τ : ℂ) ^ k)⁻¹ •
            ((R' * matTpow σ (-m)) *ᵥ U (γ₁ • τ))) i)
        (((UpperHalfPlane.denom (γ' : GL (Fin 2) ℝ) (τ : ℂ) ^ k)⁻¹ •
            (R' *ᵥ U (γ' • τ) - (R' * matTpow σ (-m)) *ᵥ U ((m : ℝ) +ᵥ (γ' • τ)))) i)
      have hstep_sum : C_S * ME * τ.im⁻¹ ^ (2 * k + 5 * dE + 5) +
          480000 * C_T * ME * τ.im⁻¹ ^ (2 * k + 5 * dE + 5) =
          C_step * ME * τ.im⁻¹ ^ (2 * k + 5 * dE + 5) := by
        simp only [C_step]; ring
      push_cast
      linarith

/-- The explicit constant of `global_cocycle_poly_bound`; it depends only on `k`, `d₀`, `dE`. -/
def cocyclePolyConst (k d₀ dE : ℕ) : ℝ :=
  max ((12 : ℝ) ^ d₀ * (3 : ℝ) ^ (2 * k + 5 * dE + 10))
    (120000 * (2 : ℝ) ^ d₀ +
      5 * (120000 * (6 : ℝ) ^ dE + 480000 * (3 * (8 : ℝ) ^ (3 * dE) * (2 : ℝ) ^ (k + 2 * dE))))

lemma cocyclePolyConst_pos (k d₀ dE : ℕ) : 0 < cocyclePolyConst k d₀ dE := by
  unfold cocyclePolyConst; positivity

/-- `global_cocycle_poly_bound` with its explicit constant `cocyclePolyConst k d₀ dE`, which does
not depend on `E`, `U`, `ME` or `M₀` (needed when the bound is applied to a family of cocycles). -/
theorem global_cocycle_poly_bound_const {k d₀ dE : ℕ} {σ : ℂ} (hσ_cases : σ = 1 ∨ σ = -1)
    {E : ℍ → ℂ} {ME M₀ : ℝ} (hME : 0 ≤ ME) (hM₀ : 0 ≤ M₀)
    (hE : ∀ τ : ℍ, ‖E τ‖ ≤ ME * (1 + ‖(τ : ℂ)‖) ^ dE * (1 + τ.im⁻¹) ^ dE)
    {U : ℍ → Fin 3 → ℂ}
    (hU_S : ∀ τ : ℍ, ((τ : ℂ) ^ k)⁻¹ • U (ModularGroup.S • τ) = matS σ *ᵥ U τ + cocycleSVec E τ)
    (hU_T : ∀ τ : ℍ, U ((1 : ℝ) +ᵥ τ) = matT σ *ᵥ U τ + cocycleTVec k σ E τ)
    (hU_base : ∀ τ : ℍ, |τ.re| ≤ 1 / 2 → (7 / 10 : ℝ) < τ.im →
      ∀ i : Fin 3, ‖U τ i‖ ≤ M₀ * (1 + τ.im) ^ d₀) :
    ∀ τ : ℍ, |τ.re| ≤ 1 / 2 → τ.im ≤ 3 → ∀ i : Fin 3,
      ‖U τ i‖ ≤ cocyclePolyConst k d₀ dE * (M₀ + ME) *
        τ.im⁻¹ ^ (2 * k + d₀ + 5 * dE + 10) := by
  let C_T : ℝ := 3 * (8 : ℝ) ^ (3 * dE) * (2 : ℝ) ^ (k + 2 * dE)
  let C_base : ℝ := 120000 * (2 : ℝ) ^ d₀
  let C_S : ℝ := 120000 * (6 : ℝ) ^ dE
  let C_step : ℝ := C_S + 480000 * C_T
  let C_tot : ℝ := max ((12 : ℝ) ^ d₀ * (3 : ℝ) ^ (2 * k + 5 * dE + 10)) (C_base + 5 * C_step)
  change ∀ τ : ℍ, |τ.re| ≤ 1 / 2 → τ.im ≤ 3 → ∀ i : Fin 3,
      ‖U τ i‖ ≤ C_tot * (M₀ + ME) * τ.im⁻¹ ^ (2 * k + d₀ + 5 * dE + 10)
  intro τ hτre hτ3 i
  have hτim : 0 < τ.im := τ.im_pos
  have hinv_ge_third : (1 / 3 : ℝ) ≤ τ.im⁻¹ := by
    rw [one_div]; exact inv_anti₀ hτim hτ3
  by_cases hτ7 : (7 / 10 : ℝ) < τ.im
  · have hb := hU_base τ hτre hτ7 i
    have h1 : 1 + τ.im ≤ 4 := by linarith
    have h2 : (4 : ℝ) ^ d₀ ≤ (12 : ℝ) ^ d₀ * τ.im⁻¹ ^ d₀ := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by norm_num) (by linarith) d₀
    have hpow : (1 + τ.im) ^ d₀ ≤ (12 : ℝ) ^ d₀ * τ.im⁻¹ ^ d₀ :=
      (pow_le_pow_left₀ (by positivity) h1 d₀).trans h2
    have hinv_pow : τ.im⁻¹ ^ d₀ ≤
        (3 : ℝ) ^ (2 * k + 5 * dE + 10) * τ.im⁻¹ ^ (2 * k + d₀ + 5 * dE + 10) := by
      have h1_le : (1 : ℝ) ≤ (3 * τ.im⁻¹) ^ (2 * k + 5 * dE + 10) := one_le_pow₀ (by linarith)
      rw [mul_pow] at h1_le
      have hexp : 2 * k + d₀ + 5 * dE + 10 = d₀ + (2 * k + 5 * dE + 10) := by omega
      calc τ.im⁻¹ ^ d₀ = τ.im⁻¹ ^ d₀ * 1 := (mul_one _).symm
        _ ≤ τ.im⁻¹ ^ d₀ * ((3 : ℝ) ^ (2 * k + 5 * dE + 10) *
              τ.im⁻¹ ^ (2 * k + 5 * dE + 10)) :=
            mul_le_mul_of_nonneg_left h1_le (by positivity)
        _ = (3 : ℝ) ^ (2 * k + 5 * dE + 10) * τ.im⁻¹ ^ (2 * k + d₀ + 5 * dE + 10) := by
            rw [hexp, pow_add]; ring
    have hC0 : (12 : ℝ) ^ d₀ * (3 : ℝ) ^ (2 * k + 5 * dE + 10) ≤ C_tot := le_max_left _ _
    have hM : M₀ ≤ M₀ + ME := by linarith
    calc ‖U τ i‖ ≤ M₀ * (1 + τ.im) ^ d₀ := hb
      _ ≤ M₀ * ((12 : ℝ) ^ d₀ * τ.im⁻¹ ^ d₀) := by gcongr
      _ ≤ M₀ * ((12 : ℝ) ^ d₀ * ((3 : ℝ) ^ (2 * k + 5 * dE + 10) *
            τ.im⁻¹ ^ (2 * k + d₀ + 5 * dE + 10))) := by gcongr
      _ = ((12 : ℝ) ^ d₀ * (3 : ℝ) ^ (2 * k + 5 * dE + 10)) * M₀ *
            τ.im⁻¹ ^ (2 * k + d₀ + 5 * dE + 10) := by ring
      _ ≤ C_tot * (M₀ + ME) * τ.im⁻¹ ^ (2 * k + d₀ + 5 * dE + 10) := by gcongr
  · push Not at hτ7
    have hinv_ge : (1 : ℝ) ≤ τ.im⁻¹ := by rw [one_le_inv₀ hτim]; linarith
    let N : ℕ := Nat.ceil (3 * τ.im⁻¹)
    have hN_ge : 3 * τ.im⁻¹ ≤ (N : ℝ) := Nat.le_ceil _
    have hN_lt : (N : ℝ) < 3 * τ.im⁻¹ + 1 := Nat.ceil_lt_add_one (by positivity)
    have hN_le : (N : ℝ) ≤ 4 * τ.im⁻¹ := by linarith
    have hbern : ∀ m : ℕ, 1 + (m : ℝ) / 3 ≤ (4 / 3 : ℝ) ^ m := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ]; push_cast
        have : 0 ≤ (m : ℝ) / 9 := by positivity
        nlinarith
    have hgt : (7 / 10 : ℝ) * (3 / 4 : ℝ) ^ N < τ.im := by
      have h1 : 1 + τ.im⁻¹ ≤ (4 / 3 : ℝ) ^ N := by linarith [hbern N]
      have h2 : (7 / 10 : ℝ) < τ.im * (4 / 3 : ℝ) ^ N := by
        have := mul_le_mul_of_nonneg_left h1 hτim.le
        rw [mul_add, mul_one, mul_inv_cancel₀ hτim.ne'] at this
        linarith
      have hinv_pow : (3 / 4 : ℝ) ^ N = ((4 / 3 : ℝ) ^ N)⁻¹ := by
        rw [← inv_pow]; norm_num
      rw [hinv_pow, mul_inv_lt_iff₀ (by positivity)]
      linarith
    have hVS0 : ValidCocycleState σ 1 1 1 0 := by
      refine ⟨fun _ => by simp [rhoPosMat_one], fun _ => ⟨isG6Block_one, ?_, ?_, by simp⟩⟩
      · rw [Matrix.one_mul, Matrix.mul_one, matQNeg_mul_inv]
      · rw [Matrix.mul_one, Matrix.mul_one, matQNeg_mul_inv]
    have h1 := global_cocycle_ind hσ_cases hME hM₀ hE hU_S hU_T hU_base N τ 1 1 1 0
      hτre hτ7 (by simpa using hτre) (by simp)
      (by simp only [one_smul, one_div]; exact le_trans hτ7 (by linarith))
      (by simpa using hgt) le_rfl
      (by simp only [one_smul, zero_add]; rw [div_eq_mul_inv]; linarith) hVS0 i
    have hden1 : UpperHalfPlane.denom ((1 : SL(2, ℤ)) : GL (Fin 2) ℝ) (τ : ℂ) = 1 := by
      rw [ModularGroup.denom_apply]; simp
    simp only [one_smul, hden1, one_pow, inv_one, one_smul, Matrix.one_mulVec] at h1
    have hp1 : τ.im⁻¹ ^ (k + d₀ + 4) ≤ τ.im⁻¹ ^ (2 * k + d₀ + 5 * dE + 10) :=
      pow_le_pow_right₀ hinv_ge (by omega)
    have hp2 : τ.im⁻¹ * τ.im⁻¹ ^ (2 * k + 5 * dE + 5) ≤ τ.im⁻¹ ^ (2 * k + d₀ + 5 * dE + 10) := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ hinv_ge (by omega)
    have hC1 : C_base ≤ C_tot :=
      le_trans (by linarith [show 0 ≤ 5 * C_step by positivity]) (le_max_right _ _)
    have hC2 : 4 * C_step ≤ C_tot :=
      le_trans (by linarith [show 0 ≤ C_base by positivity, show 0 ≤ C_step by positivity])
        (le_max_right _ _)
    calc ‖U τ i‖
        ≤ C_base * M₀ * τ.im⁻¹ ^ (k + d₀ + 4) +
            (N : ℝ) * C_step * ME * τ.im⁻¹ ^ (2 * k + 5 * dE + 5) := h1
      _ ≤ C_base * M₀ * τ.im⁻¹ ^ (2 * k + d₀ + 5 * dE + 10) +
            (4 * τ.im⁻¹) * C_step * ME * τ.im⁻¹ ^ (2 * k + 5 * dE + 5) := by gcongr
      _ = C_base * M₀ * τ.im⁻¹ ^ (2 * k + d₀ + 5 * dE + 10) +
            4 * C_step * ME * (τ.im⁻¹ * τ.im⁻¹ ^ (2 * k + 5 * dE + 5)) := by ring
      _ ≤ C_base * M₀ * τ.im⁻¹ ^ (2 * k + d₀ + 5 * dE + 10) +
            4 * C_step * ME * τ.im⁻¹ ^ (2 * k + d₀ + 5 * dE + 10) := by gcongr
      _ ≤ C_tot * M₀ * τ.im⁻¹ ^ (2 * k + d₀ + 5 * dE + 10) +
            C_tot * ME * τ.im⁻¹ ^ (2 * k + d₀ + 5 * dE + 10) := by gcongr
      _ = C_tot * (M₀ + ME) * τ.im⁻¹ ^ (2 * k + d₀ + 5 * dE + 10) := by ring

/-- **Global polynomial growth bound from Euclidean reduction (for BOTH `σ = +1` and `σ = -1`):**
given a global weight-`k` cocycle solution `U` with base polynomial bound `M₀ (1 + Im τ)^d₀` on
`|Re τ| ≤ 1/2, Im τ > 7/10` and inhomogeneity bound `ME (1 + ‖τ‖)^dE (1 + (Im τ)⁻¹)^dE`, every
`τ : ℍ` with `|Re τ| ≤ 1/2` and `0 < Im τ ≤ 3` satisfies
`‖U τ i‖ ≤ C * (M₀ + ME) * (Im τ)^{-(2 * k + d₀ + 5 * dE + 10)}` for an explicit constant `C`
depending ONLY on `(k, d₀, dE)`! -/
theorem global_cocycle_poly_bound {k d₀ dE : ℕ} {σ : ℂ} (hσ_cases : σ = 1 ∨ σ = -1)
    {E : ℍ → ℂ} {ME M₀ : ℝ} (hME : 0 ≤ ME) (hM₀ : 0 ≤ M₀)
    (hE : ∀ τ : ℍ, ‖E τ‖ ≤ ME * (1 + ‖(τ : ℂ)‖) ^ dE * (1 + τ.im⁻¹) ^ dE)
    {U : ℍ → Fin 3 → ℂ}
    (hU_S : ∀ τ : ℍ, ((τ : ℂ) ^ k)⁻¹ • U (ModularGroup.S • τ) = matS σ *ᵥ U τ + cocycleSVec E τ)
    (hU_T : ∀ τ : ℍ, U ((1 : ℝ) +ᵥ τ) = matT σ *ᵥ U τ + cocycleTVec k σ E τ)
    (hU_base : ∀ τ : ℍ, |τ.re| ≤ 1 / 2 → (7 / 10 : ℝ) < τ.im →
      ∀ i : Fin 3, ‖U τ i‖ ≤ M₀ * (1 + τ.im) ^ d₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, |τ.re| ≤ 1 / 2 → τ.im ≤ 3 → ∀ i : Fin 3,
      ‖U τ i‖ ≤ C * (M₀ + ME) * τ.im⁻¹ ^ (2 * k + d₀ + 5 * dE + 10) :=
  ⟨cocyclePolyConst k d₀ dE, cocyclePolyConst_pos k d₀ dE,
    global_cocycle_poly_bound_const hσ_cases hME hM₀ hE hU_S hU_T hU_base⟩

end CocycleExtension

/-! ### Section 4: Cauchy Fourier-coefficient extraction for 1-periodic holomorphic functions -/

section CauchyFourierExtraction

/-- The `n`-th Fourier coefficient of `g : ℍ → ℂ` extracted on the horizontal segment
`[0, 1] + i Y` (`Y > 0`). -/
def fourierCoeffAt (g : ℍ → ℂ) (Y : ℝ) (hY : 0 < Y) (n : ℕ) : ℂ :=
  ∫ x in (0 : ℝ)..1,
    g ⟨(x : ℂ) + I * Y, by simpa using hY⟩ * cexp (-2 * π * I * (n : ℂ) * ((x : ℂ) + I * Y))

/-- **Cauchy height-invariance:** for any `1`-periodic holomorphic function `g : ℍ → ℂ`,
`fourierCoeffAt g Y₁ hY₁ n = fourierCoeffAt g Y₂ hY₂ n` for all `Y₁, Y₂ > 0`. -/
theorem fourierCoeffAt_eq_of_periodic {g : ℍ → ℂ}
    (hg_diff : DifferentiableOn ℂ (g ∘ UpperHalfPlane.ofComplex) upperHalfPlaneSet)
    (hg_per : ∀ τ : ℍ, g ((1 : ℝ) +ᵥ τ) = g τ)
    {Y₁ Y₂ : ℝ} (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) (n : ℕ) :
    fourierCoeffAt g Y₁ hY₁ n = fourierCoeffAt g Y₂ hY₂ n := by
  let F : ℂ → ℂ := fun z => g (UpperHalfPlane.ofComplex z) * cexp (-2 * π * I * (n : ℂ) * z)
  have hF_diff : DifferentiableOn ℂ F upperHalfPlaneSet := by
    have hexp : DifferentiableOn ℂ (fun z : ℂ => cexp (-2 * π * I * (n : ℂ) * z))
        upperHalfPlaneSet :=
      ((differentiableOn_const _).mul differentiableOn_id).cexp
    exact hg_diff.mul hexp
  have hF_per : ∀ z : ℂ, 0 < z.im → F (z + 1) = F z := by
    intro z hz
    have hz1 : 0 < (z + 1).im := by simpa using hz
    have hof : UpperHalfPlane.ofComplex (z + 1) = (1 : ℝ) +ᵥ UpperHalfPlane.ofComplex z := by
      apply UpperHalfPlane.ext
      simp only [UpperHalfPlane.coe_vadd, UpperHalfPlane.ofComplex_apply_of_im_pos hz1,
        UpperHalfPlane.ofComplex_apply_of_im_pos hz, UpperHalfPlane.coe_mk]
      push_cast; ring
    simp only [F, hof, hg_per]
    congr 1
    rw [mul_add, mul_one, Complex.exp_add]
    have h1 : -2 * (π : ℂ) * I * (n : ℂ) = ((-n : ℤ) : ℂ) * (2 * π * I) := by push_cast; ring
    rw [h1, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  let z0 : ℂ := I * Y₁
  let w0 : ℂ := (1 : ℂ) + I * Y₂
  have hrect_sub : Set.uIcc z0.re w0.re ×ℂ Set.uIcc z0.im w0.im ⊆ upperHalfPlaneSet := by
    rintro z ⟨_, him⟩
    change 0 < z.im
    have hz0im : z0.im = Y₁ := by simp [z0]
    have hw0im : w0.im = Y₂ := by simp [w0]
    rw [hz0im, hw0im] at him
    have hmin : 0 < min Y₁ Y₂ := lt_min hY₁ hY₂
    exact lt_of_lt_of_le hmin him.1
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F z0 w0
    (hF_diff.mono hrect_sub)
  have hz0re : z0.re = 0 := by simp [z0]
  have hw0re : w0.re = 1 := by simp [w0]
  have hz0im : z0.im = Y₁ := by simp [z0]
  have hw0im : w0.im = Y₂ := by simp [w0]
  rw [hz0re, hw0re, hz0im, hw0im] at hcauchy
  have hvert_eq : (∫ y : ℝ in Y₁..Y₂, F ((1 : ℝ) + y * I)) =
      ∫ y : ℝ in Y₁..Y₂, F ((0 : ℝ) + y * I) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    have hypos : 0 < y := lt_of_lt_of_le (lt_min hY₁ hY₂) hy.1
    have hz : ((1 : ℝ) : ℂ) + (y : ℂ) * I = ((0 : ℝ) + (y : ℂ) * I) + 1 := by simp; ring
    rw [hz]
    exact hF_per ((0 : ℝ) + (y : ℂ) * I) (by simpa using hypos)
  rw [hvert_eq] at hcauchy
  have hbot_eq : (∫ x : ℝ in (0 : ℝ)..1, F ((x : ℂ) + (Y₁ : ℂ) * I)) =
      fourierCoeffAt g Y₁ hY₁ n := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    have him : 0 < ((x : ℂ) + (Y₁ : ℂ) * I).im := by simpa using hY₁
    have hof : UpperHalfPlane.ofComplex ((x : ℂ) + (Y₁ : ℂ) * I) =
        ⟨(x : ℂ) + I * Y₁, by simpa using hY₁⟩ := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos him, UpperHalfPlane.coe_mk]
      ring
    simp only [F, hof]; ring_nf
  have htop_eq : (∫ x : ℝ in (0 : ℝ)..1, F ((x : ℂ) + (Y₂ : ℂ) * I)) =
      fourierCoeffAt g Y₂ hY₂ n := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    have him : 0 < ((x : ℂ) + (Y₂ : ℂ) * I).im := by simpa using hY₂
    have hof : UpperHalfPlane.ofComplex ((x : ℂ) + (Y₂ : ℂ) * I) =
        ⟨(x : ℂ) + I * Y₂, by simpa using hY₂⟩ := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos him, UpperHalfPlane.coe_mk]
      ring
    simp only [F, hof]; ring_nf
  rw [hbot_eq, htop_eq] at hcauchy
  linear_combination hcauchy

/-- **Cauchy polynomial bound on Fourier coefficients:** if `g : ℍ → ℂ` is `1`-periodic,
holomorphic on `ℍ`, and satisfies `‖g τ‖ ≤ M * τ.im⁻¹ ^ N` on `Re τ ∈ [0, 1], 0 < Im τ ≤ 1`,
then for every `n ≥ 1` and any extraction height `Y > 0`,
`‖fourierCoeffAt g Y hY n‖ ≤ Real.exp (2 * π) * M * (n : ℝ) ^ N`. -/
theorem norm_fourierCoeffAt_le_of_poly_bound {g : ℍ → ℂ} {M : ℝ} {N : ℕ}
    (hg_diff : DifferentiableOn ℂ (g ∘ UpperHalfPlane.ofComplex) upperHalfPlaneSet)
    (hg_per : ∀ τ : ℍ, g ((1 : ℝ) +ᵥ τ) = g τ)
    (hg_bound : ∀ τ : ℍ, 0 ≤ τ.re → τ.re ≤ 1 → τ.im ≤ 1 → ‖g τ‖ ≤ M * τ.im⁻¹ ^ N)
    {Y : ℝ} (hY : 0 < Y) {n : ℕ} (hn : 1 ≤ n) :
    ‖fourierCoeffAt g Y hY n‖ ≤ Real.exp (2 * π) * M * (n : ℝ) ^ N := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  let Y₁ : ℝ := (n : ℝ)⁻¹
  have hY₁ : 0 < Y₁ := inv_pos.mpr hn_pos
  have hY₁_le1 : Y₁ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
  rw [fourierCoeffAt_eq_of_periodic hg_diff hg_per hY hY₁ n]
  unfold fourierCoeffAt
  have hbound_int : ∀ x ∈ Set.uIoc (0 : ℝ) 1,
      ‖g ⟨(x : ℂ) + I * Y₁, by simpa using hY₁⟩ *
        cexp (-2 * π * I * (n : ℂ) * ((x : ℂ) + I * Y₁))‖ ≤
        Real.exp (2 * π) * M * (n : ℝ) ^ N := by
    intro x hx
    rw [Set.uIoc_of_le zero_le_one] at hx
    let τ : ℍ := ⟨(x : ℂ) + I * Y₁, by simpa using hY₁⟩
    have hτre : τ.re = x := by simp [τ]
    have hτim : τ.im = Y₁ := by simp [τ]
    have hgτ : ‖g τ‖ ≤ M * (n : ℝ) ^ N := by
      have h1 := hg_bound τ (by rw [hτre]; exact hx.1.le) (by rw [hτre]; exact hx.2)
        (by rw [hτim]; exact hY₁_le1)
      simpa [hτim, Y₁] using h1
    have hexp_norm : ‖cexp (-2 * π * I * (n : ℂ) * ((x : ℂ) + I * Y₁))‖ = Real.exp (2 * π) := by
      rw [Complex.norm_exp]
      congr 1
      have hre : (-2 * (π : ℂ) * I * (n : ℂ) * ((x : ℂ) + I * (Y₁ : ℂ))).re =
          2 * π * (n : ℝ) * Y₁ := by
        have : -2 * (π : ℂ) * I * (n : ℂ) * ((x : ℂ) + I * (Y₁ : ℂ)) =
            ((2 * π * (n : ℝ) * Y₁ : ℝ) : ℂ) + ((-2 * π * (n : ℝ) * x : ℝ) : ℂ) * I := by
          push_cast; ring_nf; simp [Complex.I_sq]
        rw [this]; simp
      rw [hre, mul_assoc, show (n : ℝ) * Y₁ = 1 from mul_inv_cancel₀ hn_pos.ne', mul_one]
    rw [norm_mul, hexp_norm]
    calc ‖g τ‖ * Real.exp (2 * π) ≤ (M * (n : ℝ) ^ N) * Real.exp (2 * π) := by gcongr
      _ = Real.exp (2 * π) * M * (n : ℝ) ^ N := by ring
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound_int
  simpa using hle

end CauchyFourierExtraction

end MathlibExt.Analysis.Fourier.CKMRVContourTools
