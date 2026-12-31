/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import MathlibExt.Analysis.Scattering.NonRadialScatteringNormalCoercivity3D

/-!
# Curved-Metric 3D Normal-Operator Quantization & Exact Gaussian Fourier Symbol Bridge (`NC-10`)

This module closes the quantization bridge from `NC-8` (`NonRadialLocalNormalOperator3D`, PR #1521)
and `NC-9` (`NonRadialScatteringNormalCoercivity3D`, PR #1522) by proving directly from the curved
non-radial 3D geodesic ODE that the **true curved-metric exponentially conjugated normal operator**
`N_λ(f) = ∫_0^{2π} (I_λ(f_cos; γ_θ, τ)² + I_λ(f_sin; γ_θ, τ)²) dθ` (both scalar and full
3-component radial-gauged symmetric 2-tensor) is coercive on each single-frequency plane-wave mode
with constant amplitude, at one base point `x`, for `λ ≥ λ₀(k)`, along any given family of grazing
geodesics through `x` (their existence is a hypothesis), for metrics with the small-gradient
condition `(3/(2c₀))‖Dg₀‖R < 1`. No operator remainder bound is assumed. It is not a coercivity
estimate for the normal operator on general tensor fields: there is no uniformity in `k`, no
cross terms between modes, and the amplitude does not depend on `x`.

1. **Section 1 — Exact Gaussian Fourier Transform & Exact Uhlmann–Vasy Symbol Identity:**
   - Proves `gaussian_cosine_fourier_integral_exact` and `gaussian_sine_fourier_integral_exact`
     directly from Mathlib's `fourierIntegral_gaussian` via `integral_re` / `integral_im`.
   - Proves the **exact** osculating normal-operator symbol identities
     `osculating_normal_op_equals_uv_scalar_symbol_3D` and
     `osculating_normal_op_equals_uv_sym2_symbol_3D`, establishing that integrating the squared
     Gaussian-weighted grazing plane-wave X-ray transform over the 3D tangent circle `S¹(T_x S²)`
     reproduces `NC-8`'s `uvScalarSymbol3D` and `uvSym2Symbol3D` with zero approximation error.

2. **Section 2 — Exponentially Small Finite-Geodesic (`[-τ, τ]`) Gaussian Tail Truncation:**
   - Proves `truncated_vs_full_gaussian_trig_error`: truncating the full-line Gaussian Fourier
     transform to a finite thin-cap grazing geodesic `Icc (-τ) τ` (`τ > 0`) incurs only the
     exponentially small error `(2 / (a * τ)) * Real.exp (-(a / 2) * τ ^ 2)` (proved via exact 1D
     FTC on `[τ, T]` and `[-T, -τ]` + `intervalIntegral_tendsto_integral`).

3. **Section 3 — True Curved-Metric Conjugated Normal-Operator Quantization (Scalar & Full
   3-Component Sym2 Directly from the Curved Geodesic ODE!):**
   - Proves `nonradial_curved_tensor_xray_stationary_phase_3D`: combines `NC-9`'s curved-phase and
     curved-trajectory `O(1/λ) + O(1/λ^{3/2})` stationary-phase theorem with an explicit `O(1/λ)`
     velocity-drift bound for `conjugatedGrazingTensorXRay3D`.
   - Proves `curved_normal_op_scalar_quantization_3D` and `curved_normal_op_sym2_quantization_3D`:
     despite angle-dependent curvature `κ₀(θ) ∈ [κ_min, K_hi]` and non-radial metric speed
     normalization `g₀(x)(v θ)(v θ) ∈ [c₀, C₀]`, at explicit `λ ≥ λ₀` (independent of the tensor
     amplitudes `(h₁₁, h₁₂, h₂₂)`!), the TRUE curved-metric conjugated normal operator obeys an
     explicit positive elliptic lower bound inherited from `uvScalarSymbol3D` / `uvSym2Symbol3D`,
     forcing `h₁₁ = 0 ∧ h₁₂ = 0 ∧ h₂₂ = 0` for that mode when the curved normal operator
     vanishes on it.

4. **Section 4 — Concrete Non-Radial Curved-Metric Normal-Operator Quantization Witness:**
   - Instantiates `curved_normal_op_sym2_quantization_3D` directly on the non-radial off-diagonal
     curved 3D metric `g₀ = nonRadialAnisoCurvedMetric3D ε` (`|ε| ≤ 1 / 10`) on
     `outerShell3D (1 / 2) 1`, proving explicit positive lower coercivity and zero-kernel
     uniqueness across all 3 tangential symmetric 2-tensor components directly from the curved
     geodesic ODE!
-/

open MeasureTheory Set Real Filter
open scoped Topology
open MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.CarlemanPestovOuterShell3D
open MathlibExt.Analysis.Scattering.NonRadialGrazingJetRigidity3D
open MathlibExt.Analysis.Scattering.NonRadialNonlinearJetRigidity3D
open MathlibExt.Analysis.Scattering.NonRadialCarlemanLayerStripping3D
open MathlibExt.Analysis.Scattering.NonRadialLocalNormalOperator3D
open MathlibExt.Analysis.Scattering.NonRadialScatteringNormalCoercivity3D

namespace MathlibExt.Analysis.Scattering.NonRadialNormalKernelQuantization3D

set_option autoImplicit false

@[expose] public section

/-! ## Section 1: Exact Gaussian Fourier Transform & Exact Uhlmann–Vasy Symbol Identity -/

/-- Complex Gaussian Fourier integrability helper for `a > 0` and real frequency `ω`. -/
private theorem integrable_gaussian_cexp_trig {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    Integrable (fun t : ℝ =>
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        Complex.exp (-((a / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2)) volume := by
  have hb : 0 < ((a / 2 : ℝ) : ℂ).re := by simp [ha]
  have hint := integrable_cexp_quadratic hb (Complex.I * (ω : ℂ)) 0
  refine hint.congr (Eventually.of_forall fun t => ?_)
  dsimp only; rw [add_zero, Complex.exp_add, mul_comm]

/-- **Exact Gaussian Cosine Fourier Transform:** for every `a > 0` and `ω : ℝ`,
`∫ t : ℝ, exp (-(a / 2) * t²) * cos (ω * t) = √(2 * π / a) * exp (-ω² / (2 * a))`. -/
theorem gaussian_cosine_fourier_integral_exact {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    (∫ t : ℝ, Real.exp (-(a / 2) * t ^ 2) * Real.cos (ω * t)) =
      √(2 * π / a) * Real.exp (-ω ^ 2 / (2 * a)) := by
  have hb : 0 < ((a / 2 : ℝ) : ℂ).re := by simp [ha]
  have hf := fourierIntegral_gaussian hb (ω : ℂ)
  have hint := integrable_gaussian_cexp_trig ha ω
  have hre := congrArg Complex.reCLM hf
  rw [← Complex.reCLM.integral_comp_comm hint] at hre
  simp only [Complex.reCLM_apply] at hre
  have hlhs : (fun t : ℝ => (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
      Complex.exp (-((a / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2)).re) =
      fun t : ℝ => Real.exp (-(a / 2) * t ^ 2) * Real.cos (ω * t) := by
    ext t
    have h1 : Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) =
        Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    have h2 : Complex.exp (-((a / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) =
        ((Real.exp (-(a / 2) * t ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [h1, h2, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hlhs] at hre
  have hrhs : (((π : ℂ) / ((a / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) *
      Complex.exp (-(ω : ℂ) ^ 2 / (4 * ((a / 2 : ℝ) : ℂ)))).re =
      √(2 * π / a) * Real.exp (-ω ^ 2 / (2 * a)) := by
    have hdiv : ((π : ℂ) / ((a / 2 : ℝ) : ℂ)) = ((2 * π / a : ℝ) : ℂ) := by
      push_cast; field_simp [ha.ne']
    have hcpow : ((2 * π / a : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((√(2 * π / a) : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow]
      have hpos : (0 : ℝ) ≤ 2 * π / a := by positivity
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hpos]
    have hexp : Complex.exp (-(ω : ℂ) ^ 2 / (4 * ((a / 2 : ℝ) : ℂ))) =
        ((Real.exp (-ω ^ 2 / (2 * a)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; field_simp [ha.ne']; ring
    rw [hdiv, hcpow, hexp, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hrhs] at hre
  exact hre

/-- **Exact Gaussian Sine Fourier Transform:** for every `a > 0` and `ω : ℝ`,
`∫ t : ℝ, exp (-(a / 2) * t²) * sin (ω * t) = 0`. -/
theorem gaussian_sine_fourier_integral_exact {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    (∫ t : ℝ, Real.exp (-(a / 2) * t ^ 2) * Real.sin (ω * t)) = 0 := by
  have hb : 0 < ((a / 2 : ℝ) : ℂ).re := by simp [ha]
  have hf := fourierIntegral_gaussian hb (ω : ℂ)
  have hint := integrable_gaussian_cexp_trig ha ω
  have him := congrArg Complex.imCLM hf
  rw [← Complex.imCLM.integral_comp_comm hint] at him
  simp only [Complex.imCLM_apply] at him
  have hlhs : (fun t : ℝ => (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
      Complex.exp (-((a / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2)).im) =
      fun t : ℝ => Real.exp (-(a / 2) * t ^ 2) * Real.sin (ω * t) := by
    ext t
    have h1 : Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) =
        Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    have h2 : Complex.exp (-((a / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) =
        ((Real.exp (-(a / 2) * t ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [h1, h2, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hlhs] at him
  have hrhs : (((π : ℂ) / ((a / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) *
      Complex.exp (-(ω : ℂ) ^ 2 / (4 * ((a / 2 : ℝ) : ℂ)))).im = 0 := by
    have hdiv : ((π : ℂ) / ((a / 2 : ℝ) : ℂ)) = ((2 * π / a : ℝ) : ℂ) := by
      push_cast; field_simp [ha.ne']
    have hcpow : ((2 * π / a : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((√(2 * π / a) : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow]
      have hpos : (0 : ℝ) ≤ 2 * π / a := by positivity
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hpos]
    have hexp : Complex.exp (-(ω : ℂ) ^ 2 / (4 * ((a / 2 : ℝ) : ℂ))) =
        ((Real.exp (-ω ^ 2 / (2 * a)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; field_simp [ha.ne']; ring
    rw [hdiv, hcpow, hexp, ← Complex.ofReal_mul, Complex.ofReal_im]
  rw [hrhs] at him
  exact him

/-- Integrability of `exp (-(a / 2) * t²) * g t` for any continuous bounded `|g t| ≤ M`. -/
theorem integrable_gaussian_mul_of_bounded {a M : ℝ} (ha : 0 < a) {g : ℝ → ℝ}
    (hg_c : Continuous g) (hg_bd : ∀ t, |g t| ≤ M) :
    Integrable (fun t : ℝ => Real.exp (-(a / 2) * t ^ 2) * g t) volume := by
  have hgauss : Integrable (fun t : ℝ => Real.exp (-(a / 2) * t ^ 2)) volume :=
    integrable_exp_neg_mul_sq (half_pos ha)
  refine (hgauss.const_mul M).mono'
    ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_pow 2))).mul hg_c).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hm := mul_le_mul_of_nonneg_left (hg_bd t) (Real.exp_pos (-(a / 2) * t ^ 2)).le
  linarith

/-- **Exact Phase-Shifted Gaussian Cosine & Sine Integrals:** for `a > 0`, phase `α`, frequency `ω`:
`∫ exp (-(a / 2) * t²) * cos (α + ω * t) = cos α * √(2π / a) * exp (-ω² / (2 a))` and
`∫ exp (-(a / 2) * t²) * sin (α + ω * t) = sin α * √(2π / a) * exp (-ω² / (2 a))`. -/
theorem gaussian_phase_shifted_trig_integrals_exact {a : ℝ} (ha : 0 < a) (α ω : ℝ) :
    (∫ t : ℝ, Real.exp (-(a / 2) * t ^ 2) * Real.cos (α + ω * t)) =
      Real.cos α * (√(2 * π / a) * Real.exp (-ω ^ 2 / (2 * a))) ∧
    (∫ t : ℝ, Real.exp (-(a / 2) * t ^ 2) * Real.sin (α + ω * t)) =
      Real.sin α * (√(2 * π / a) * Real.exp (-ω ^ 2 / (2 * a))) := by
  have hic : Integrable (fun t : ℝ => Real.exp (-(a / 2) * t ^ 2) * Real.cos (ω * t)) volume :=
    integrable_gaussian_mul_of_bounded ha
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
      (fun t => Real.abs_cos_le_one (ω * t))
  have his : Integrable (fun t : ℝ => Real.exp (-(a / 2) * t ^ 2) * Real.sin (ω * t)) volume :=
    integrable_gaussian_mul_of_bounded ha
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))
      (fun t => Real.abs_sin_le_one (ω * t))
  constructor
  · have hrew : (fun t : ℝ => Real.exp (-(a / 2) * t ^ 2) * Real.cos (α + ω * t)) =
        fun t : ℝ => Real.cos α * (Real.exp (-(a / 2) * t ^ 2) * Real.cos (ω * t)) -
          Real.sin α * (Real.exp (-(a / 2) * t ^ 2) * Real.sin (ω * t)) := by
      ext t; rw [Real.cos_add]; ring
    rw [hrew, integral_sub (hic.const_mul _) (his.const_mul _),
      integral_const_mul, integral_const_mul,
      gaussian_cosine_fourier_integral_exact ha ω,
      gaussian_sine_fourier_integral_exact ha ω]
    ring
  · have hrew : (fun t : ℝ => Real.exp (-(a / 2) * t ^ 2) * Real.sin (α + ω * t)) =
        fun t : ℝ => Real.sin α * (Real.exp (-(a / 2) * t ^ 2) * Real.cos (ω * t)) +
          Real.cos α * (Real.exp (-(a / 2) * t ^ 2) * Real.sin (ω * t)) := by
      ext t; rw [Real.sin_add]; ring
    rw [hrew, integral_add (hic.const_mul _) (his.const_mul _),
      integral_const_mul, integral_const_mul,
      gaussian_cosine_fourier_integral_exact ha ω,
      gaussian_sine_fourier_integral_exact ha ω]
    ring

/-- **Exact Osculating Plane-Wave Normal-Operator Scalar Symbol Identity:**
integrating the squared full-line osculating Gaussian plane-wave transform over `θ ∈ [0, 2π]`
reproduces `NC-8`'s `uvScalarSymbol3D` with **exact equality**! -/
theorem osculating_normal_op_equals_uv_scalar_symbol_3D {a k α : ℝ} (ha : 0 < a) :
    (∫ θ in (0 : ℝ)..(2 * π),
      ((∫ t : ℝ, Real.exp (-(a / 2) * t ^ 2) * Real.cos (α + (k * Real.cos θ) * t)) ^ 2 +
       (∫ t : ℝ, Real.exp (-(a / 2) * t ^ 2) * Real.sin (α + (k * Real.cos θ) * t)) ^ 2)) =
      (2 * π / a) * uvScalarSymbol3D (k ^ 2 / a) := by
  have hpt : ∀ θ : ℝ,
      (∫ t : ℝ, Real.exp (-(a / 2) * t ^ 2) * Real.cos (α + (k * Real.cos θ) * t)) ^ 2 +
      (∫ t : ℝ, Real.exp (-(a / 2) * t ^ 2) * Real.sin (α + (k * Real.cos θ) * t)) ^ 2 =
        (2 * π / a) * Real.exp (-(k ^ 2 / a) * Real.cos θ ^ 2) := fun θ => by
    obtain ⟨hc, hs⟩ := gaussian_phase_shifted_trig_integrals_exact ha α (k * Real.cos θ)
    rw [hc, hs]
    have htrig : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
    have hrt : √(2 * π / a) ^ 2 = 2 * π / a := Real.sq_sqrt (by positivity)
    have hexp : Real.exp (-(k * Real.cos θ) ^ 2 / (2 * a)) ^ 2 =
        Real.exp (-(k ^ 2 / a) * Real.cos θ ^ 2) := by
      rw [sq, ← Real.exp_add]; congr 1; field_simp [ha.ne']; ring
    calc (Real.cos α * (√(2 * π / a) * Real.exp (-(k * Real.cos θ) ^ 2 / (2 * a)))) ^ 2 +
          (Real.sin α * (√(2 * π / a) * Real.exp (-(k * Real.cos θ) ^ 2 / (2 * a)))) ^ 2
        = (Real.cos α ^ 2 + Real.sin α ^ 2) *
            (√(2 * π / a) ^ 2 * Real.exp (-(k * Real.cos θ) ^ 2 / (2 * a)) ^ 2) := by ring
      _ = 1 * ((2 * π / a) * Real.exp (-(k ^ 2 / a) * Real.cos θ ^ 2)) := by
            rw [htrig, hrt, hexp]
      _ = (2 * π / a) * Real.exp (-(k ^ 2 / a) * Real.cos θ ^ 2) := one_mul _
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul]
  rfl

/-- **Exact Osculating Plane-Wave Normal-Operator Full 3-Component Sym2 Symbol Identity:**
integrating the squared full-line osculating Gaussian 2-tensor plane-wave transform over
`θ ∈ [0, 2π]` reproduces `NC-8`'s full 3-component `uvSym2Symbol3D` with **exact equality**! -/
theorem osculating_normal_op_equals_uv_sym2_symbol_3D {a k α : ℝ} (ha : 0 < a)
    (h₁₁ h₁₂ h₂₂ : ℝ) :
    let q : ℝ → ℝ := fun θ =>
      h₁₁ * Real.cos θ ^ 2 + 2 * h₁₂ * Real.cos θ * Real.sin θ + h₂₂ * Real.sin θ ^ 2
    (∫ θ in (0 : ℝ)..(2 * π),
      ((q θ * ∫ t : ℝ, Real.exp (-(a / 2) * t ^ 2) * Real.cos (α + (k * Real.cos θ) * t)) ^ 2 +
       (q θ * ∫ t : ℝ, Real.exp (-(a / 2) * t ^ 2) * Real.sin (α + (k * Real.cos θ) * t)) ^ 2)) =
      (2 * π / a) * uvSym2Symbol3D (k ^ 2 / a) h₁₁ h₁₂ h₂₂ := by
  dsimp only
  set q : ℝ → ℝ := fun θ =>
    h₁₁ * Real.cos θ ^ 2 + 2 * h₁₂ * Real.cos θ * Real.sin θ + h₂₂ * Real.sin θ ^ 2
  have hpt : ∀ θ : ℝ,
      (q θ * ∫ t : ℝ, Real.exp (-(a / 2) * t ^ 2) * Real.cos (α + (k * Real.cos θ) * t)) ^ 2 +
      (q θ * ∫ t : ℝ, Real.exp (-(a / 2) * t ^ 2) * Real.sin (α + (k * Real.cos θ) * t)) ^ 2 =
        (2 * π / a) * (Real.exp (-(k ^ 2 / a) * Real.cos θ ^ 2) * q θ ^ 2) := fun θ => by
    obtain ⟨hc, hs⟩ := gaussian_phase_shifted_trig_integrals_exact ha α (k * Real.cos θ)
    rw [hc, hs]
    have htrig : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
    have hrt : √(2 * π / a) ^ 2 = 2 * π / a := Real.sq_sqrt (by positivity)
    have hexp : Real.exp (-(k * Real.cos θ) ^ 2 / (2 * a)) ^ 2 =
        Real.exp (-(k ^ 2 / a) * Real.cos θ ^ 2) := by
      rw [sq, ← Real.exp_add]; congr 1; field_simp [ha.ne']; ring
    calc (q θ * (Real.cos α * (√(2 * π / a) * Real.exp (-(k * Real.cos θ) ^ 2 / (2 * a))))) ^ 2 +
          (q θ * (Real.sin α * (√(2 * π / a) * Real.exp (-(k * Real.cos θ) ^ 2 / (2 * a))))) ^ 2
        = (Real.cos α ^ 2 + Real.sin α ^ 2) *
            (√(2 * π / a) ^ 2 * (Real.exp (-(k * Real.cos θ) ^ 2 / (2 * a)) ^ 2 * q θ ^ 2)) := by
            ring
      _ = 1 * ((2 * π / a) * (Real.exp (-(k ^ 2 / a) * Real.cos θ ^ 2) * q θ ^ 2)) := by
            rw [htrig, hrt, hexp]
      _ = (2 * π / a) * (Real.exp (-(k ^ 2 / a) * Real.cos θ ^ 2) * q θ ^ 2) := one_mul _
  rw [intervalIntegral.integral_congr (fun θ _ => hpt θ), intervalIntegral.integral_const_mul]
  rfl

/-! ## Section 2: Exponentially Small Finite-Geodesic (`[-τ, τ]`) Gaussian Tail Truncation -/

/-- **Exponentially Small Finite-Interval Gaussian Tail Truncation Error:**
for ANY `a > 0`, `τ > 0`, and continuous `g : ℝ → ℝ` with `|g t| ≤ 1`,
`|(∫ t in (-τ)..τ, exp (-(a / 2) * t²) * g t) - (∫ t : ℝ, exp (-(a / 2) * t²) * g t)| ≤
  (2 / (a * τ)) * exp (-(a / 2) * τ²)`. -/
theorem truncated_vs_full_gaussian_error {a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ)
    {g : ℝ → ℝ} (hg_c : Continuous g) (hg_bd : ∀ t, |g t| ≤ 1) :
    |(∫ t in (-τ)..τ, Real.exp (-(a / 2) * t ^ 2) * g t) -
      (∫ t : ℝ, Real.exp (-(a / 2) * t ^ 2) * g t)| ≤
      (2 / (a * τ)) * Real.exp (-(a / 2) * τ ^ 2) := by
  let f : ℝ → ℝ := fun t => Real.exp (-(a / 2) * t ^ 2) * g t
  have hf_c : Continuous f :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).mul hg_c
  have hf_int : Integrable f volume := integrable_gaussian_mul_of_bounded ha hg_c hg_bd
  -- For every `T ≥ τ`, bound `|(∫_{-τ}^{τ} f) - (∫_{-T}^{T} f)| ≤ (2 / (a * τ)) exp (-(a / 2) τ²)`.
  have hT_bd : ∀ T : ℝ, τ ≤ T →
      |(∫ t in (-τ)..τ, f t) - (∫ t in (-T)..T, f t)| ≤
        (2 / (a * τ)) * Real.exp (-(a / 2) * τ ^ 2) := by
    intro T hT
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals
      (hf_c.intervalIntegrable (μ := volume) (-T) (-τ))
      (hf_c.intervalIntegrable (μ := volume) (-τ) τ)
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals
      (hf_c.intervalIntegrable (μ := volume) (-T) τ)
      (hf_c.intervalIntegrable (μ := volume) τ T)
    have hdiff : (∫ t in (-τ)..τ, f t) - (∫ t in (-T)..T, f t) =
        -(∫ t in (-T)..(-τ), f t) - (∫ t in τ..T, f t) := by linarith
    rw [hdiff]
    -- Right tail `∫_{τ}^{T}` via `1 ≤ t / τ` and exact FTC antiderivative
    -- `-(1 / (a * τ)) exp(...)`.
    have hright : |∫ t in τ..T, f t| ≤ (1 / (a * τ)) * Real.exp (-(a / 2) * τ ^ 2) := by
      have habs := intervalIntegral.abs_integral_le_integral_abs (f := f) (μ := volume) hT
      have hpt : ∀ t ∈ Icc τ T, |f t| ≤ (t / τ) * Real.exp (-(a / 2) * t ^ 2) := fun t ht => by
        dsimp only [f]
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have h1 : 1 ≤ t / τ := (one_le_div hτ).2 ht.1
        have h2 : Real.exp (-(a / 2) * t ^ 2) * |g t| ≤ Real.exp (-(a / 2) * t ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left (hg_bd t) (Real.exp_pos _).le
        have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(a / 2) * t ^ 2)).le
        linarith
      have hc_rhs : Continuous (fun t : ℝ => (t / τ) * Real.exp (-(a / 2) * t ^ 2)) :=
        (continuous_id.div_const τ).mul
          (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
      have hmono := intervalIntegral.integral_mono_on hT
        (hf_c.abs.intervalIntegrable (μ := volume) τ T)
        (hc_rhs.intervalIntegrable (μ := volume) τ T) hpt
      have hF : ∀ t ∈ uIcc τ T,
          HasDerivAt (fun s => -(1 / (a * τ)) * Real.exp (-(a / 2) * s ^ 2))
            ((t / τ) * Real.exp (-(a / 2) * t ^ 2)) t := fun t _ => by
        have h1 : HasDerivAt (fun s : ℝ => -(a / 2) * s ^ 2) (-(a / 2) * (2 * t)) t := by
          simpa [pow_one] using (hasDerivAt_pow 2 t).const_mul (-(a / 2))
        convert h1.exp.const_mul (-(1 / (a * τ))) using 1
        field_simp [ha.ne', hτ.ne']
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        (hc_rhs.intervalIntegrable (μ := volume) τ T)
      rw [hftc] at hmono
      have htail_nn : 0 ≤ (1 / (a * τ)) * Real.exp (-(a / 2) * T ^ 2) := by positivity
      linarith
    -- Left tail `∫_{-T}^{-τ}` via `1 ≤ (-t) / τ` and exact FTC antiderivative
    -- `(1 / (a * τ)) exp(...)`.
    have hleft : |∫ t in (-T)..(-τ), f t| ≤ (1 / (a * τ)) * Real.exp (-(a / 2) * τ ^ 2) := by
      have habs := intervalIntegral.abs_integral_le_integral_abs (f := f) (μ := volume)
        (by linarith : -T ≤ -τ)
      have hpt : ∀ t ∈ Icc (-T) (-τ), |f t| ≤ ((-t) / τ) * Real.exp (-(a / 2) * t ^ 2) :=
        fun t ht => by
          dsimp only [f]
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          have h1 : 1 ≤ (-t) / τ := (one_le_div hτ).2 (by linarith [ht.2])
          have h2 : Real.exp (-(a / 2) * t ^ 2) * |g t| ≤ Real.exp (-(a / 2) * t ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left (hg_bd t) (Real.exp_pos _).le
          have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(a / 2) * t ^ 2)).le
          linarith
      have hc_rhs : Continuous (fun t : ℝ => ((-t) / τ) * Real.exp (-(a / 2) * t ^ 2)) :=
        (continuous_neg.div_const τ).mul
          (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
      have hmono := intervalIntegral.integral_mono_on (by linarith : -T ≤ -τ)
        (hf_c.abs.intervalIntegrable (μ := volume) (-T) (-τ))
        (hc_rhs.intervalIntegrable (μ := volume) (-T) (-τ)) hpt
      have hF : ∀ t ∈ uIcc (-T) (-τ),
          HasDerivAt (fun s => (1 / (a * τ)) * Real.exp (-(a / 2) * s ^ 2))
            (((-t) / τ) * Real.exp (-(a / 2) * t ^ 2)) t := fun t _ => by
        have h1 : HasDerivAt (fun s : ℝ => -(a / 2) * s ^ 2) (-(a / 2) * (2 * t)) t := by
          simpa [pow_one] using (hasDerivAt_pow 2 t).const_mul (-(a / 2))
        convert h1.exp.const_mul (1 / (a * τ)) using 1
        field_simp [ha.ne', hτ.ne']
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        (hc_rhs.intervalIntegrable (μ := volume) (-T) (-τ))
      rw [hftc] at hmono
      have hsq1 : (-τ) ^ 2 = τ ^ 2 := neg_sq τ
      rw [hsq1] at hmono
      have htail_nn : 0 ≤ (1 / (a * τ)) * Real.exp (-(a / 2) * (-T) ^ 2) := by positivity
      linarith
    have htri : |-(∫ t in (-T)..(-τ), f t) - (∫ t in τ..T, f t)| ≤
        |∫ t in (-T)..(-τ), f t| + |∫ t in τ..T, f t| := by
      rw [sub_eq_add_neg]
      have h1 := abs_add_le (-(∫ t in (-T)..(-τ), f t)) (-(∫ t in τ..T, f t))
      rwa [abs_neg, abs_neg] at h1
    linarith [show (1 / (a * τ)) * Real.exp (-(a / 2) * τ ^ 2) +
      (1 / (a * τ)) * Real.exp (-(a / 2) * τ ^ 2) =
      (2 / (a * τ)) * Real.exp (-(a / 2) * τ ^ 2) by ring]
  -- Pass `T → +∞` via `intervalIntegral_tendsto_integral`!
  have htend : Tendsto (fun T : ℝ => |(∫ t in (-τ)..τ, f t) - (∫ t in (-T)..T, f t)|) atTop
      (𝓝 |(∫ t in (-τ)..τ, f t) - (∫ t : ℝ, f t)|) := by
    have h1 := intervalIntegral_tendsto_integral hf_int tendsto_neg_atTop_atBot tendsto_id
    exact (tendsto_const_nhds.sub h1).abs
  exact le_of_tendsto htend (eventually_atTop.2 ⟨τ, hT_bd⟩)

/-- **Truncated Finite-Geodesic Gaussian Cosine & Sine Tail Bounds:** -/
theorem truncated_vs_full_gaussian_trig_error {a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ) (α ω : ℝ) :
    |(∫ t in (-τ)..τ, Real.exp (-(a / 2) * t ^ 2) * Real.cos (α + ω * t)) -
      Real.cos α * (√(2 * π / a) * Real.exp (-ω ^ 2 / (2 * a)))| ≤
      (2 / (a * τ)) * Real.exp (-(a / 2) * τ ^ 2) ∧
    |(∫ t in (-τ)..τ, Real.exp (-(a / 2) * t ^ 2) * Real.sin (α + ω * t)) -
      Real.sin α * (√(2 * π / a) * Real.exp (-ω ^ 2 / (2 * a)))| ≤
      (2 / (a * τ)) * Real.exp (-(a / 2) * τ ^ 2) := by
  obtain ⟨hcos, hsin⟩ := gaussian_phase_shifted_trig_integrals_exact ha α ω
  refine ⟨?_, ?_⟩
  · rw [← hcos]
    exact truncated_vs_full_gaussian_error ha hτ
      (Real.continuous_cos.comp (continuous_const.add (continuous_const.mul continuous_id)))
      (fun t => Real.abs_cos_le_one _)
  · rw [← hsin]
    exact truncated_vs_full_gaussian_error ha hτ
      (Real.continuous_sin.comp (continuous_const.add (continuous_const.mul continuous_id)))
      (fun t => Real.abs_sin_le_one _)

/-! ## Section 3: True Curved-Metric Conjugated Normal-Operator Quantization -/

/-- Elementary reverse quadratic perturbation inequality: `(1 / 2) B² - (A - B)² ≤ A²`. -/
private theorem half_sq_sub_err_sq_le (A B : ℝ) :
    (1 / 2) * B ^ 2 - (A - B) ^ 2 ≤ A ^ 2 := by
  nlinarith [sq_nonneg (2 * A - B)]

/-- **Curved-Metric Conjugated 2-Tensor Grazing X-Ray Stationary-Phase Approximation (`O(1 / λ)`):**
for ANY strictly radial-foliation convex non-radial Lipschitz-`C¹` 3D SPD metric `(g₀, Dg₀)`, ANY
constant symmetric bilinear tensor `H` (`|H a b| ≤ M_H * ‖a‖ * ‖b‖`), and ANY `L`-Lipschitz,
`B`-bounded scalar modulation `f`, compares the **true curved-metric conjugated 2-tensor grazing
X-ray transform** `conjugatedGrazingTensorXRay3D lam (fun z => f z • H) γ γ' τ` against the
frozen-velocity osculating Gaussian transform
`H (γ' 0) (γ' 0) * ∫_{-τ}^{τ} exp(-λ κ₀ t²/2) f(γ 0 + t • γ' 0) dt`
with explicit `O(1 / lam) + O(1 / lam^{3/2})` error! -/
theorem nonradial_curved_tensor_xray_stationary_phase_3D
    {r₀ R c₀ C₀ M_Dg₀ L_g L_Dg τ lam L B M_H : ℝ}
    {g₀ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {H : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hr₀ : 0 < r₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hMDg₀_nn : 0 ≤ M_Dg₀)
    (hLg_nn : 0 ≤ L_g) (hLDg_nn : 0 ≤ L_Dg) (hlam : 0 < lam)
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hMH : 0 ≤ M_H)
    (hconv₀ : (3 / (2 * c₀)) * M_Dg₀ * R < 1)
    (hg₀_symm : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), g₀ x a b = g₀ x b a)
    (hg₀_c : ContinuousOn g₀ (Metric.closedBall 0 R))
    (hg₀_d : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun y => g₀ y a b) (Dg₀ x a b) (Metric.closedBall 0 R) x)
    (hg₀_lo : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), c₀ * ‖w‖ ^ 2 ≤ g₀ x w w)
    (hg₀_hi : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), g₀ x w w ≤ C₀ * ‖w‖ ^ 2)
    (hDg₀_bd : ∀ x ∈ outerShell3D r₀ R, ∀ a b w : EuclideanSpace ℝ (Fin 3),
      |Dg₀ x a b w| ≤ M_Dg₀ * ‖a‖ * ‖b‖ * ‖w‖)
    (hg₀_lip : ∀ x ∈ outerShell3D r₀ R, ∀ y ∈ outerShell3D r₀ R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), |g₀ x a b - g₀ y a b| ≤ L_g * ‖x - y‖ * ‖a‖ * ‖b‖)
    (hDg₀_lip : ∀ x ∈ outerShell3D r₀ R, ∀ y ∈ outerShell3D r₀ R,
      ∀ a b w : EuclideanSpace ℝ (Fin 3),
        |Dg₀ x a b w - Dg₀ y a b w| ≤ L_Dg * ‖x - y‖ * ‖a‖ * ‖b‖ * ‖w‖)
    (hH_bd : ∀ a b : EuclideanSpace ℝ (Fin 3), |H a b| ≤ M_H * ‖a‖ * ‖b‖)
    (hgeo : IsNonRadialGrazingGeodesic3D g₀ Dg₀ γ γ' γ'' r₀ R τ)
    (hunit : g₀ (γ 0) (γ' 0) (γ' 0) = 1)
    (hfγ_c : ContinuousOn (fun t => f (γ t)) (Icc (-τ) τ))
    (hflin_c : ContinuousOn (fun t => f (γ 0 + t • γ' 0)) (Icc (-τ) τ))
    (hf_bd : ∀ t ∈ Icc (-τ) τ, |f (γ t)| ≤ B)
    (hf_lip : ∀ t ∈ Icc (-τ) τ,
      |f (γ t) - f (γ 0 + t • γ' 0)| ≤ L * ‖γ t - (γ 0 + t • γ' 0)‖) :
    let κ_min : ℝ := (1 - (3 / (2 * c₀)) * M_Dg₀ * R) / C₀
    let κ₀ : ℝ := ‖γ' 0‖ ^ 2 + inner ℝ (γ 0) (γ'' 0)
    let M₂ : ℝ := (3 / (2 * c₀ ^ 2)) * M_Dg₀
    let L_acc : ℝ := (L_g * M₂ / √c₀ + (3 / 2) * L_Dg / (c₀ * √c₀) +
        3 * M_Dg₀ * M₂ / √c₀) / c₀
    let C₃ : ℝ := (2 / √c₀) * M₂ + (1 / √c₀) * M₂ + R * L_acc
    |conjugatedGrazingTensorXRay3D lam (fun z => f z • H) γ γ' τ -
      H (γ' 0) (γ' 0) *
        (∫ t in (-τ)..τ, Real.exp (-(lam * κ₀ / 2) * t ^ 2) * f (γ 0 + t • γ' 0))| ≤
      4 * B * M_H * M₂ / (√c₀ * lam * κ_min) +
      (M_H / c₀) * (4 * B * (C₃ / 6) / (lam * κ_min ^ 2) +
        (3 * L * M₂ / 2) / ((lam * κ₀) * √(lam * κ₀))) := by
  dsimp only
  set κ_min : ℝ := (1 - (3 / (2 * c₀)) * M_Dg₀ * R) / C₀
  set κ₀ : ℝ := ‖γ' 0‖ ^ 2 + inner ℝ (γ 0) (γ'' 0)
  set M₂ : ℝ := (3 / (2 * c₀ ^ 2)) * M_Dg₀
  set L_acc : ℝ := (L_g * M₂ / √c₀ + (3 / 2) * L_Dg / (c₀ * √c₀) +
      3 * M_Dg₀ * M₂ / √c₀) / c₀
  set C₃ : ℝ := (2 / √c₀) * M₂ + (1 / √c₀) * M₂ + R * L_acc
  have hκ_min_pos : 0 < κ_min := div_pos (by linarith) hC₀
  have hrt : 0 < √c₀ := Real.sqrt_pos.2 hc₀
  have hle : -τ ≤ τ := by linarith [hgeo.hτ]
  have h0_mem : (0 : ℝ) ∈ Icc (-τ) τ := ⟨by linarith [hgeo.hτ], hgeo.hτ.le⟩
  obtain ⟨hφ_d, -, hvel, -, -, hdrift⟩ :=
    nonradial_grazing_geodesic_bounds_3D hc₀ hC₀ hMDg₀_nn hconv₀ hg₀_symm hg₀_c hg₀_d
      hg₀_lo hg₀_hi hDg₀_bd hgeo hunit
  have hsand := nonradial_conjugated_weight_gaussian_sandwich_3D hc₀ hC₀ hMDg₀_nn hlam.le
    hconv₀ hg₀_symm hg₀_c hg₀_d hg₀_lo hg₀_hi hDg₀_bd hgeo hunit
  have hφ_c : ContinuousOn (fun t => carlemanPhi3D (γ t)) (Icc (-τ) τ) :=
    fun t ht => (hφ_d t ht).continuousWithinAt
  have hH_c : ContinuousOn (fun t => H (γ' t) (γ' t)) (Icc (-τ) τ) :=
    (H.continuous.comp_continuousOn hgeo.cont_γ').clm_apply hgeo.cont_γ'
  have hW_c : ContinuousOn (fun t =>
      Real.exp (-lam * (carlemanPhi3D (γ t) - carlemanPhi3D (γ 0)))) (Icc (-τ) τ) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (hφ_c.sub continuousOn_const))
  -- Split `conjugatedGrazingTensorXRay3D` into velocity-drift part + frozen-velocity scalar part!
  have hsplit : conjugatedGrazingTensorXRay3D lam (fun z => f z • H) γ γ' τ -
      H (γ' 0) (γ' 0) *
        (∫ t in (-τ)..τ, Real.exp (-(lam * κ₀ / 2) * t ^ 2) * f (γ 0 + t • γ' 0)) =
      (∫ t in (-τ)..τ, Real.exp (-lam * (carlemanPhi3D (γ t) - carlemanPhi3D (γ 0))) *
        (f (γ t) * (H (γ' t) (γ' t) - H (γ' 0) (γ' 0)))) +
      H (γ' 0) (γ' 0) * (conjugatedGrazingXRay3D lam (fun t => f (γ t)) γ τ -
        (∫ t in (-τ)..τ, Real.exp (-(lam * κ₀ / 2) * t ^ 2) * f (γ 0 + t • γ' 0))) := by
    dsimp only [conjugatedGrazingTensorXRay3D, conjugatedGrazingXRay3D]
    have hi1 : IntervalIntegrable (fun t =>
        Real.exp (-lam * (carlemanPhi3D (γ t) - carlemanPhi3D (γ 0))) *
          (f (γ t) * H (γ' t) (γ' t))) volume (-τ) τ :=
      (hW_c.mul (hfγ_c.mul hH_c)).intervalIntegrable_of_Icc hle
    have hi2 : IntervalIntegrable (fun t =>
        Real.exp (-lam * (carlemanPhi3D (γ t) - carlemanPhi3D (γ 0))) *
          (f (γ t) * H (γ' 0) (γ' 0))) volume (-τ) τ :=
      (hW_c.mul (hfγ_c.mul continuousOn_const)).intervalIntegrable_of_Icc hle
    have h1 : (∫ t in (-τ)..τ, Real.exp (-lam * (carlemanPhi3D (γ t) - carlemanPhi3D (γ 0))) *
          (f (γ t) * (H (γ' t) (γ' t) - H (γ' 0) (γ' 0)))) =
        (∫ t in (-τ)..τ, Real.exp (-lam * (carlemanPhi3D (γ t) - carlemanPhi3D (γ 0))) *
          (f (γ t) * H (γ' t) (γ' t))) -
        (∫ t in (-τ)..τ, Real.exp (-lam * (carlemanPhi3D (γ t) - carlemanPhi3D (γ 0))) *
          (f (γ t) * H (γ' 0) (γ' 0))) := by
      rw [← intervalIntegral.integral_sub hi1 hi2]
      refine intervalIntegral.integral_congr fun t _ => ?_; ring
    have h2 : (∫ t in (-τ)..τ, Real.exp (-lam * (carlemanPhi3D (γ t) - carlemanPhi3D (γ 0))) *
          (f (γ t) * H (γ' 0) (γ' 0))) =
        H (γ' 0) (γ' 0) * (∫ t in (-τ)..τ,
          Real.exp (-lam * (carlemanPhi3D (γ t) - carlemanPhi3D (γ 0))) * f (γ t)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_; ring
    have h3 : (∫ t in (-τ)..τ, Real.exp (-lam * (carlemanPhi3D (γ t) - carlemanPhi3D (γ 0))) *
          ((f (γ t) • H) (γ' t) (γ' t))) =
        ∫ t in (-τ)..τ, Real.exp (-lam * (carlemanPhi3D (γ t) - carlemanPhi3D (γ 0))) *
          (f (γ t) * H (γ' t) (γ' t)) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [smul_apply, smul_eq_mul]
    rw [h3, h1, h2]; ring
  -- Part A: velocity-drift error `≤ 4 * B * M_H * M₂ / (√c₀ * lam * κ_min)`.
  have hvel_err : |∫ t in (-τ)..τ, Real.exp (-lam * (carlemanPhi3D (γ t) - carlemanPhi3D (γ 0))) *
      (f (γ t) * (H (γ' t) (γ' t) - H (γ' 0) (γ' 0)))| ≤
      4 * B * M_H * M₂ / (√c₀ * lam * κ_min) := by
    have habs := intervalIntegral.abs_integral_le_integral_abs
      (f := fun t => Real.exp (-lam * (carlemanPhi3D (γ t) - carlemanPhi3D (γ 0))) *
        (f (γ t) * (H (γ' t) (γ' t) - H (γ' 0) (γ' 0)))) (μ := volume) hle
    have hpt : ∀ t ∈ Icc (-τ) τ,
        |Real.exp (-lam * (carlemanPhi3D (γ t) - carlemanPhi3D (γ 0))) *
          (f (γ t) * (H (γ' t) (γ' t) - H (γ' 0) (γ' 0)))| ≤
        (2 * B * M_H * M₂ / √c₀) * (|t| * Real.exp (-(lam * κ_min / 2) * t ^ 2)) := fun t ht => by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hHdiff : |H (γ' t) (γ' t) - H (γ' 0) (γ' 0)| ≤ (2 * M_H * M₂ / √c₀) * |t| := by
        have hfac : H (γ' t) (γ' t) - H (γ' 0) (γ' 0) =
            H (γ' t - γ' 0) (γ' t) + H (γ' 0) (γ' t - γ' 0) := by
          have h1 : H (γ' t - γ' 0) (γ' t) = H (γ' t) (γ' t) - H (γ' 0) (γ' t) := by
            rw [map_sub, sub_apply]
          have h2 : H (γ' 0) (γ' t - γ' 0) = H (γ' 0) (γ' t) - H (γ' 0) (γ' 0) := by
            rw [map_sub]
          linarith
        rw [hfac]
        have ha := hH_bd (γ' t - γ' 0) (γ' t)
        have hb := hH_bd (γ' 0) (γ' t - γ' 0)
        have htr := (abs_add_le _ _).trans (add_le_add ha hb)
        have hvs : ‖γ' t‖ + ‖γ' 0‖ ≤ 2 / √c₀ := by
          linarith [(hvel t ht).2, (hvel 0 h0_mem).2, show 1 / √c₀ + 1 / √c₀ = 2 / √c₀ by ring]
        have hm := mul_le_mul (mul_le_mul_of_nonneg_left hvs hMH) (hdrift t ht).2
          (norm_nonneg _) (by positivity)
        have hrew : M_H * ‖γ' t - γ' 0‖ * ‖γ' t‖ + M_H * ‖γ' 0‖ * ‖γ' t - γ' 0‖ =
            M_H * (‖γ' t‖ + ‖γ' 0‖) * ‖γ' t - γ' 0‖ := by ring
        linarith [show M_H * (2 / √c₀) * (M₂ * |t|) = (2 * M_H * M₂ / √c₀) * |t| by ring]
      have hW_le : Real.exp (-lam * (carlemanPhi3D (γ t) - carlemanPhi3D (γ 0))) ≤
          Real.exp (-(lam * κ_min / 2) * t ^ 2) := (hsand t ht).2.2.2
      have hprod := mul_le_mul (hf_bd t ht) hHdiff (abs_nonneg _) hB
      have hprod2 := mul_le_mul hW_le hprod (by positivity) (Real.exp_pos _).le
      linarith [show Real.exp (-(lam * κ_min / 2) * t ^ 2) * (B * (2 * M_H * M₂ / √c₀ * |t|)) =
        (2 * B * M_H * M₂ / √c₀) * (|t| * Real.exp (-(lam * κ_min / 2) * t ^ 2)) by ring]
    have hc_rhs : Continuous (fun t : ℝ => |t| * Real.exp (-(lam * κ_min / 2) * t ^ 2)) :=
      continuous_abs.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
    have habs_c : ContinuousOn (fun t =>
        |Real.exp (-lam * (carlemanPhi3D (γ t) - carlemanPhi3D (γ 0))) *
          (f (γ t) * (H (γ' t) (γ' t) - H (γ' 0) (γ' 0)))|) (Icc (-τ) τ) :=
      (hW_c.mul (hfγ_c.mul (hH_c.sub continuousOn_const))).abs
    have hmono := intervalIntegral.integral_mono_on hle
      (habs_c.intervalIntegrable_of_Icc hle)
      ((hc_rhs.const_mul (2 * B * M_H * M₂ / √c₀)).intervalIntegrable (μ := volume) (-τ) τ) hpt
    rw [intervalIntegral.integral_const_mul] at hmono
    have hlin := abs_mul_gaussian_integral_le (a := lam * κ_min)
      (mul_pos hlam hκ_min_pos) hgeo.hτ.le
    have hmul := mul_le_mul_of_nonneg_left hlin (by positivity : (0 : ℝ) ≤ 2 * B * M_H * M₂ / √c₀)
    have hrew : 2 * B * M_H * M₂ / √c₀ * (2 / (lam * κ_min)) =
        4 * B * M_H * M₂ / (√c₀ * lam * κ_min) := by
      rw [div_mul_div_comm]; congr 1 <;> ring
    linarith only [habs, hmono, hmul, hrew]
  -- Part B: frozen-velocity scalar curved stationary-phase error via `NC-9`.
  have hH0_le : |H (γ' 0) (γ' 0)| ≤ M_H / c₀ := by
    have h1 := hH_bd (γ' 0) (γ' 0)
    have hv0 : ‖γ' 0‖ ^ 2 ≤ 1 / c₀ := by
      have := pow_le_pow_left₀ (norm_nonneg _) (hvel 0 h0_mem).2 2
      rwa [one_div_pow, Real.sq_sqrt hc₀.le] at this
    have hm := mul_le_mul_of_nonneg_left hv0 hMH
    linarith [show M_H * ‖γ' 0‖ * ‖γ' 0‖ = M_H * ‖γ' 0‖ ^ 2 by ring,
      show M_H * (1 / c₀) = M_H / c₀ by ring]
  have hscal := nonradial_curved_grazing_xray_stationary_phase_3D hr₀ hc₀ hC₀ hMDg₀_nn hLg_nn
    hLDg_nn hlam hL hB hconv₀ hg₀_symm hg₀_c hg₀_d hg₀_lo hg₀_hi hDg₀_bd hg₀_lip hDg₀_lip
    hgeo hunit hfγ_c hflin_c hf_bd hf_lip
  have hpartB : |H (γ' 0) (γ' 0) * (conjugatedGrazingXRay3D lam (fun t => f (γ t)) γ τ -
      (∫ t in (-τ)..τ, Real.exp (-(lam * κ₀ / 2) * t ^ 2) * f (γ 0 + t • γ' 0)))| ≤
      (M_H / c₀) * (4 * B * (C₃ / 6) / (lam * κ_min ^ 2) +
        (3 * L * M₂ / 2) / ((lam * κ₀) * √(lam * κ₀))) := by
    rw [abs_mul]
    exact mul_le_mul hH0_le hscal (abs_nonneg _) (by positivity)
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add hvel_err hpartB)

/-- **True Curved-Metric Conjugated Scalar Normal-Operator Quantization & Elliptic Coercivity:**
for ANY strictly radial-foliation convex non-radial Lipschitz-`C¹` 3D SPD metric `(g₀, Dg₀)`, ANY
point `x ∈ outerShell3D r₀ R`, ANY tangent orthonormal frame `(e₁, e₂)` at `x`, and ANY tangential
frequency `k ≥ 0` (NO bandlimit!), there exists an EXPLICIT Carleman threshold `λ₀ > 0` such that
for EVERY `lam ≥ λ₀` and EVERY angular family of unit-speed curved grazing geodesics `γ θ` turning
at `x` in direction `v θ = cos θ • e₁ + sin θ • e₂` (`τ ≥ τ_min > 0`), the **TRUE CURVED-METRIC
CONJUGATED NORMAL OPERATOR** on the plane-wave pair `cos(k ⟨e₁, ·⟩), sin(k ⟨e₁, ·⟩)` satisfies:
`π² / (4 * exp 1 * lam * K_hi * √(1 + k² / (lam * c₀ * κ_min))) ≤
  ∫ θ in 0..2π, (I_λ(cos; γ θ, τ)² + I_λ(sin; γ θ, τ)²)`!
(ZERO assumed operator remainder bound — derived directly from the curved geodesic ODE!) -/
theorem curved_normal_op_scalar_quantization_3D {r₀ R c₀ C₀ M_Dg₀ L_g L_Dg τ_min k : ℝ}
    {g₀ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hr₀ : 0 < r₀) (hr₀R : r₀ ≤ R) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hMDg₀_nn : 0 ≤ M_Dg₀)
    (hLg_nn : 0 ≤ L_g) (hLDg_nn : 0 ≤ L_Dg) (hτ_min : 0 < τ_min) (hk : 0 ≤ k)
    (hconv₀ : (3 / (2 * c₀)) * M_Dg₀ * R < 1)
    (hg₀_symm : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), g₀ x a b = g₀ x b a)
    (hg₀_c : ContinuousOn g₀ (Metric.closedBall 0 R))
    (hg₀_d : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun y => g₀ y a b) (Dg₀ x a b) (Metric.closedBall 0 R) x)
    (hg₀_lo : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), c₀ * ‖w‖ ^ 2 ≤ g₀ x w w)
    (hg₀_hi : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), g₀ x w w ≤ C₀ * ‖w‖ ^ 2)
    (hDg₀_bd : ∀ x ∈ outerShell3D r₀ R, ∀ a b w : EuclideanSpace ℝ (Fin 3),
      |Dg₀ x a b w| ≤ M_Dg₀ * ‖a‖ * ‖b‖ * ‖w‖)
    (hg₀_lip : ∀ x ∈ outerShell3D r₀ R, ∀ y ∈ outerShell3D r₀ R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), |g₀ x a b - g₀ y a b| ≤ L_g * ‖x - y‖ * ‖a‖ * ‖b‖)
    (hDg₀_lip : ∀ x ∈ outerShell3D r₀ R, ∀ y ∈ outerShell3D r₀ R,
      ∀ a b w : EuclideanSpace ℝ (Fin 3),
        |Dg₀ x a b w - Dg₀ y a b w| ≤ L_Dg * ‖x - y‖ * ‖a‖ * ‖b‖ * ‖w‖) :
    let κ_min : ℝ := (1 - (3 / (2 * c₀)) * M_Dg₀ * R) / C₀
    let K_hi : ℝ := (1 + (3 / (2 * c₀)) * M_Dg₀ * R) / c₀
    ∃ lam₀ > 0, ∀ (lam : ℝ) (x e₁ e₂ : EuclideanSpace ℝ (Fin 3))
      (τ : ℝ → ℝ) (γ γ' γ'' : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)),
      lam₀ ≤ lam →
      x ∈ outerShell3D r₀ R → ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
      (∀ θ ∈ Icc (0 : ℝ) (2 * π),
        τ_min ≤ τ θ ∧
        IsNonRadialGrazingGeodesic3D g₀ Dg₀ (γ θ) (γ' θ) (γ'' θ) r₀ R (τ θ) ∧
        γ θ 0 = x ∧
        let v : EuclideanSpace ℝ (Fin 3) := Real.cos θ • e₁ + Real.sin θ • e₂
        γ' θ 0 = (1 / √(g₀ x v v)) • v) →
      IntervalIntegrable (fun θ =>
        conjugatedGrazingXRay3D lam (fun t => Real.cos (k * inner ℝ e₁ (γ θ t))) (γ θ) (τ θ) ^ 2 +
        conjugatedGrazingXRay3D lam (fun t => Real.sin (k * inner ℝ e₁ (γ θ t))) (γ θ) (τ θ) ^ 2)
        volume 0 (2 * π) →
      π ^ 2 / (4 * Real.exp 1 * lam * K_hi * √(1 + k ^ 2 / (lam * (c₀ * κ_min)))) ≤
        ∫ θ in (0 : ℝ)..(2 * π),
          (conjugatedGrazingXRay3D lam
              (fun t => Real.cos (k * inner ℝ e₁ (γ θ t))) (γ θ) (τ θ) ^ 2 +
           conjugatedGrazingXRay3D lam
              (fun t => Real.sin (k * inner ℝ e₁ (γ θ t))) (γ θ) (τ θ) ^ 2) := by
  dsimp only
  set κ_min : ℝ := (1 - (3 / (2 * c₀)) * M_Dg₀ * R) / C₀
  set K_hi : ℝ := (1 + (3 / (2 * c₀)) * M_Dg₀ * R) / c₀
  set M₂ : ℝ := (3 / (2 * c₀ ^ 2)) * M_Dg₀
  set L_acc : ℝ := (L_g * M₂ / √c₀ + (3 / 2) * L_Dg / (c₀ * √c₀) +
      3 * M_Dg₀ * M₂ / √c₀) / c₀
  set C₃ : ℝ := (2 / √c₀) * M₂ + (1 / √c₀) * M₂ + R * L_acc
  have hR_pos : 0 < R := hr₀.trans_le hr₀R
  have hκ_min_pos : 0 < κ_min := div_pos (by linarith) hC₀
  have hK_hi_pos : 0 < K_hi := div_pos (by positivity) hc₀
  have hM₂_nn : 0 ≤ M₂ := by positivity
  have hC₃_nn : 0 ≤ C₃ := by positivity
  -- Uniform `O(1 / lam)` error envelope `E_coeff / lam` (combining `NC-9` + Section 2 tail!).
  set E_coeff : ℝ := 4 * (C₃ / 6) / κ_min ^ 2 +
      (3 * k * M₂ / 2) / (κ_min * √κ_min) + 2 / (κ_min * τ_min)
  have hE_nn : 0 ≤ E_coeff := by positivity
  -- Choose `lam₀ = max 1 (max (k² / (c₀ * κ_min)) (16 * Real.exp 1 * K_hi * √2 * E_coeff² / π))`.
  set lam₀ : ℝ := max 1 (max (k ^ 2 / (c₀ * κ_min))
      (16 * Real.exp 1 * K_hi * √2 * E_coeff ^ 2 / π))
  have hlam₀_pos : 0 < lam₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨lam₀, hlam₀_pos, fun lam x e₁ e₂ τ γ γ' γ'' hlam_ge hx he₁ he₂ he12 hfam hint => ?_⟩
  have hlam_pos : 0 < lam := hlam₀_pos.trans_le hlam_ge
  have hlam_ge1 : 1 ≤ lam := (le_max_left _ _).trans hlam_ge
  have hrt_lam : 1 ≤ √lam := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlam_ge1
  have hlam_freq : k ^ 2 / (c₀ * κ_min) ≤ lam :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hlam_ge)
  have hlam_err : 16 * Real.exp 1 * K_hi * √2 * E_coeff ^ 2 / π ≤ lam :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hlam_ge)
  -- Pointwise lower bound at each `θ ∈ Icc 0 (2 * π)`!
  have hpt : ∀ θ ∈ Icc (0 : ℝ) (2 * π),
      (π / (lam * K_hi)) * Real.exp (-(k ^ 2 / (lam * (c₀ * κ_min))) * Real.cos θ ^ 2) -
        2 * (E_coeff / lam) ^ 2 ≤
        conjugatedGrazingXRay3D lam
            (fun t => Real.cos (k * inner ℝ e₁ (γ θ t))) (γ θ) (τ θ) ^ 2 +
        conjugatedGrazingXRay3D lam
            (fun t => Real.sin (k * inner ℝ e₁ (γ θ t))) (γ θ) (τ θ) ^ 2 := by
    intro θ hθ
    obtain ⟨hτ_ge, hgeo, hγ0, hγ'0⟩ := hfam θ hθ
    set v : EuclideanSpace ℝ (Fin 3) := Real.cos θ • e₁ + Real.sin θ • e₂
    have hv_norm : ‖v‖ = 1 := by
      have hsq : ‖v‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        have he11 : inner ℝ e₁ e₁ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
        have he22 : inner ℝ e₂ e₂ = 1 := by rw [real_inner_self_eq_norm_sq, he₂, one_pow]
        have he21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm, he12]
        simp only [v, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          conj_trivial, he11, he22, he12, he21]
        linarith [Real.cos_sq_add_sin_sq θ]
      have h1 : ‖v‖ = √1 := by rw [← hsq, Real.sqrt_sq (norm_nonneg v)]
      rwa [Real.sqrt_one] at h1
    have hgv_lo : c₀ ≤ g₀ x v v := by
      have h1 := hg₀_lo x hx v; rwa [hv_norm, one_pow, mul_one] at h1
    have hgv_pos : 0 < g₀ x v v := hc₀.trans_le hgv_lo
    have hunit : g₀ (γ θ 0) (γ' θ 0) (γ' θ 0) = 1 := by
      rw [hγ0, hγ'0, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
      have hsq : √(g₀ x v v) ^ 2 = g₀ x v v := Real.sq_sqrt hgv_pos.le
      calc (1 / √(g₀ x v v)) * ((1 / √(g₀ x v v)) * g₀ x v v)
          = g₀ x v v / √(g₀ x v v) ^ 2 := by ring
        _ = g₀ x v v / g₀ x v v := by rw [hsq]
        _ = 1 := div_self hgv_pos.ne'
    obtain ⟨-, -, -, -, hφ''_bd, -⟩ :=
      nonradial_grazing_geodesic_bounds_3D hc₀ hC₀ hMDg₀_nn hconv₀ hg₀_symm hg₀_c hg₀_d
        hg₀_lo hg₀_hi hDg₀_bd hgeo hunit
    have h0_mem : (0 : ℝ) ∈ Icc (-τ θ) (τ θ) := ⟨by linarith [hgeo.hτ], hgeo.hτ.le⟩
    set κ₀ : ℝ := ‖γ' θ 0‖ ^ 2 + inner ℝ (γ θ 0) (γ'' θ 0)
    have hκ₀_ge : κ_min ≤ κ₀ := (hφ''_bd 0 h0_mem).1
    have hκ₀_le : κ₀ ≤ K_hi := (hφ''_bd 0 h0_mem).2
    have hκ₀_pos : 0 < κ₀ := hκ_min_pos.trans_le hκ₀_ge
    set α : ℝ := k * inner ℝ e₁ x
    set ω : ℝ := k * inner ℝ e₁ (γ' θ 0)
    have hω_eq : ω = (k / √(g₀ x v v)) * Real.cos θ := by
      dsimp only [ω]; rw [hγ'0, inner_smul_right]
      have hv1 : inner ℝ e₁ v = Real.cos θ := by
        have he11 : inner ℝ e₁ e₁ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
        simp only [v, inner_add_right, inner_smul_right, he11, he12]; ring
      rw [hv1]; ring
    have hlin_eq : ∀ t : ℝ, k * inner ℝ e₁ (γ θ 0 + t • γ' θ 0) = α + ω * t := fun t => by
      rw [hγ0, inner_add_right, inner_smul_right]; dsimp only [α, ω]; ring
    -- Bound curved-vs-full-line error for BOTH `cos` and `sin` by `E_coeff / lam`!
    have herr_cos : |conjugatedGrazingXRay3D lam
          (fun t => Real.cos (k * inner ℝ e₁ (γ θ t))) (γ θ) (τ θ) -
        Real.cos α * (√(2 * π / (lam * κ₀)) * Real.exp (-ω ^ 2 / (2 * (lam * κ₀))))| ≤
        E_coeff / lam := by
      have hf_c : Continuous (fun z : EuclideanSpace ℝ (Fin 3) => Real.cos (k * inner ℝ e₁ z)) :=
        Real.continuous_cos.comp (continuous_const.mul (innerSL ℝ e₁).continuous)
      have hsp := nonradial_curved_grazing_xray_stationary_phase_3D
        (f := fun z => Real.cos (k * inner ℝ e₁ z)) hr₀ hc₀ hC₀ hMDg₀_nn hLg_nn
        hLDg_nn hlam_pos hk zero_le_one hconv₀ hg₀_symm hg₀_c hg₀_d hg₀_lo hg₀_hi hDg₀_bd hg₀_lip
        hDg₀_lip hgeo hunit
        (hf_c.comp_continuousOn (fun t ht => (hgeo.hasDeriv_γ t ht).continuousWithinAt))
        (hf_c.comp_continuousOn
          ((continuous_const.add (continuous_id.smul continuous_const)).continuousOn))
        (fun t _ => Real.abs_cos_le_one _)
        (fun t _ => by
          have h1 := Real.abs_cos_sub_cos_le (k * inner ℝ e₁ (γ θ t))
            (k * inner ℝ e₁ (γ θ 0 + t • γ' θ 0))
          rw [← mul_sub, ← inner_sub_right, abs_mul, abs_of_nonneg hk] at h1
          have hi := abs_real_inner_le_norm e₁ (γ θ t - (γ θ 0 + t • γ' θ 0))
          rw [he₁, one_mul] at hi
          exact h1.trans (mul_le_mul_of_nonneg_left hi hk))
      have htail := (truncated_vs_full_gaussian_trig_error (mul_pos hlam_pos hκ₀_pos) hgeo.hτ α ω).1
      have hcongr : (∫ t in (-τ θ)..(τ θ),
            Real.exp (-(lam * κ₀ / 2) * t ^ 2) * Real.cos (k * inner ℝ e₁ (γ θ 0 + t • γ' θ 0))) =
          ∫ t in (-τ θ)..(τ θ), Real.exp (-(lam * κ₀ / 2) * t ^ 2) * Real.cos (α + ω * t) :=
        intervalIntegral.integral_congr fun t _ => by rw [hlin_eq t]
      dsimp only at hsp
      rw [hcongr] at hsp
      have htri := (abs_sub_le _ (∫ t in (-τ θ)..(τ θ),
        Real.exp (-(lam * κ₀ / 2) * t ^ 2) * Real.cos (α + ω * t)) _).trans (add_le_add hsp htail)
      -- Bound each term by `E_coeff / lam`!
      have ht2 : (3 * k * M₂ / 2) / ((lam * κ₀) * √(lam * κ₀)) ≤
          ((3 * k * M₂ / 2) / (κ_min * √κ_min)) / lam := by
        have hden : lam * (κ_min * √κ_min) ≤ (lam * κ₀) * √(lam * κ₀) := by
          rw [Real.sqrt_mul hlam_pos.le]
          have h1 := mul_le_mul hκ₀_ge (Real.sqrt_le_sqrt hκ₀_ge) (Real.sqrt_nonneg _) hκ₀_pos.le
          have h2 := mul_le_mul_of_nonneg_left h1 hlam_pos.le
          have h3 := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ lam * (κ₀ * √κ₀)) hrt_lam
          linarith
        have hdiv := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 3 * k * M₂ / 2)
          (by positivity) hden
        exact hdiv.trans_eq (by rw [mul_comm lam, ← div_div])
      have ht3 : (2 / (lam * κ₀ * τ θ)) * Real.exp (-(lam * κ₀ / 2) * τ θ ^ 2) ≤
          (2 / (κ_min * τ_min)) / lam := by
        have hexp_le1 : Real.exp (-(lam * κ₀ / 2) * τ θ ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.2 (by
            have hnn := mul_nonneg (mul_pos hlam_pos hκ₀_pos).le (sq_nonneg (τ θ))
            linarith only [hnn])
        have hden : lam * (κ_min * τ_min) ≤ lam * κ₀ * τ θ := by
          have h1 := mul_le_mul hκ₀_ge hτ_ge hτ_min.le hκ₀_pos.le
          have h2 := mul_le_mul_of_nonneg_left h1 hlam_pos.le
          linarith
        have hdiv := div_le_div_of_nonneg_left zero_le_two (by positivity) hden
        have hm := mul_le_mul hdiv hexp_le1 (Real.exp_pos _).le (by positivity)
        exact hm.trans_eq (by rw [mul_one, mul_comm lam, ← div_div])
      dsimp only [E_coeff]
      have ht1 : 4 * 1 * (C₃ / 6) / (lam * κ_min ^ 2) =
          (4 * (C₃ / 6) / κ_min ^ 2) / lam := by
        rw [mul_one, mul_comm lam, ← div_div]
      have hsum : (4 * (C₃ / 6) / κ_min ^ 2 + (3 * k * M₂ / 2) / (κ_min * √κ_min) +
            2 / (κ_min * τ_min)) / lam = (4 * (C₃ / 6) / κ_min ^ 2) / lam +
            ((3 * k * M₂ / 2) / (κ_min * √κ_min)) / lam + (2 / (κ_min * τ_min)) / lam := by
        ring
      linarith only [htri, ht1, ht2, ht3, hsum]
    have herr_sin : |conjugatedGrazingXRay3D lam
          (fun t => Real.sin (k * inner ℝ e₁ (γ θ t))) (γ θ) (τ θ) -
        Real.sin α * (√(2 * π / (lam * κ₀)) * Real.exp (-ω ^ 2 / (2 * (lam * κ₀))))| ≤
        E_coeff / lam := by
      have hf_c : Continuous (fun z : EuclideanSpace ℝ (Fin 3) => Real.sin (k * inner ℝ e₁ z)) :=
        Real.continuous_sin.comp (continuous_const.mul (innerSL ℝ e₁).continuous)
      have hsp := nonradial_curved_grazing_xray_stationary_phase_3D
        (f := fun z => Real.sin (k * inner ℝ e₁ z)) hr₀ hc₀ hC₀ hMDg₀_nn hLg_nn
        hLDg_nn hlam_pos hk zero_le_one hconv₀ hg₀_symm hg₀_c hg₀_d hg₀_lo hg₀_hi hDg₀_bd hg₀_lip
        hDg₀_lip hgeo hunit
        (hf_c.comp_continuousOn (fun t ht => (hgeo.hasDeriv_γ t ht).continuousWithinAt))
        (hf_c.comp_continuousOn
          ((continuous_const.add (continuous_id.smul continuous_const)).continuousOn))
        (fun t _ => Real.abs_sin_le_one _)
        (fun t _ => by
          have h1 := Real.abs_sin_sub_sin_le (k * inner ℝ e₁ (γ θ t))
            (k * inner ℝ e₁ (γ θ 0 + t • γ' θ 0))
          rw [← mul_sub, ← inner_sub_right, abs_mul, abs_of_nonneg hk] at h1
          have hi := abs_real_inner_le_norm e₁ (γ θ t - (γ θ 0 + t • γ' θ 0))
          rw [he₁, one_mul] at hi
          exact h1.trans (mul_le_mul_of_nonneg_left hi hk))
      have htail := (truncated_vs_full_gaussian_trig_error (mul_pos hlam_pos hκ₀_pos) hgeo.hτ α ω).2
      have hcongr : (∫ t in (-τ θ)..(τ θ),
            Real.exp (-(lam * κ₀ / 2) * t ^ 2) * Real.sin (k * inner ℝ e₁ (γ θ 0 + t • γ' θ 0))) =
          ∫ t in (-τ θ)..(τ θ), Real.exp (-(lam * κ₀ / 2) * t ^ 2) * Real.sin (α + ω * t) :=
        intervalIntegral.integral_congr fun t _ => by rw [hlin_eq t]
      dsimp only at hsp
      rw [hcongr] at hsp
      have htri := (abs_sub_le _ (∫ t in (-τ θ)..(τ θ),
        Real.exp (-(lam * κ₀ / 2) * t ^ 2) * Real.sin (α + ω * t)) _).trans (add_le_add hsp htail)
      have ht2 : (3 * k * M₂ / 2) / ((lam * κ₀) * √(lam * κ₀)) ≤
          ((3 * k * M₂ / 2) / (κ_min * √κ_min)) / lam := by
        have hden : lam * (κ_min * √κ_min) ≤ (lam * κ₀) * √(lam * κ₀) := by
          rw [Real.sqrt_mul hlam_pos.le]
          have h1 := mul_le_mul hκ₀_ge (Real.sqrt_le_sqrt hκ₀_ge) (Real.sqrt_nonneg _) hκ₀_pos.le
          have h2 := mul_le_mul_of_nonneg_left h1 hlam_pos.le
          have h3 := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ lam * (κ₀ * √κ₀)) hrt_lam
          linarith
        have hdiv := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 3 * k * M₂ / 2)
          (by positivity) hden
        exact hdiv.trans_eq (by rw [mul_comm lam, ← div_div])
      have ht3 : (2 / (lam * κ₀ * τ θ)) * Real.exp (-(lam * κ₀ / 2) * τ θ ^ 2) ≤
          (2 / (κ_min * τ_min)) / lam := by
        have hexp_le1 : Real.exp (-(lam * κ₀ / 2) * τ θ ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.2 (by
            have hnn := mul_nonneg (mul_pos hlam_pos hκ₀_pos).le (sq_nonneg (τ θ))
            linarith only [hnn])
        have hden : lam * (κ_min * τ_min) ≤ lam * κ₀ * τ θ := by
          have h1 := mul_le_mul hκ₀_ge hτ_ge hτ_min.le hκ₀_pos.le
          have h2 := mul_le_mul_of_nonneg_left h1 hlam_pos.le
          linarith
        have hdiv := div_le_div_of_nonneg_left zero_le_two (by positivity) hden
        have hm := mul_le_mul hdiv hexp_le1 (Real.exp_pos _).le (by positivity)
        exact hm.trans_eq (by rw [mul_one, mul_comm lam, ← div_div])
      dsimp only [E_coeff]
      have ht1 : 4 * 1 * (C₃ / 6) / (lam * κ_min ^ 2) =
          (4 * (C₃ / 6) / κ_min ^ 2) / lam := by
        rw [mul_one, mul_comm lam, ← div_div]
      have hsum : (4 * (C₃ / 6) / κ_min ^ 2 + (3 * k * M₂ / 2) / (κ_min * √κ_min) +
            2 / (κ_min * τ_min)) / lam = (4 * (C₃ / 6) / κ_min ^ 2) / lam +
            ((3 * k * M₂ / 2) / (κ_min * √κ_min)) / lam + (2 / (κ_min * τ_min)) / lam := by
        ring
      linarith only [htri, ht1, ht2, ht3, hsum]
    -- Apply `(1/2) B² - (A - B)² ≤ A²` to both `cos` and `sin` and lower-bound the main term!
    have hq_c := half_sq_sub_err_sq_le
      (conjugatedGrazingXRay3D lam (fun t => Real.cos (k * inner ℝ e₁ (γ θ t))) (γ θ) (τ θ))
      (Real.cos α * (√(2 * π / (lam * κ₀)) * Real.exp (-ω ^ 2 / (2 * (lam * κ₀)))))
    have hq_s := half_sq_sub_err_sq_le
      (conjugatedGrazingXRay3D lam (fun t => Real.sin (k * inner ℝ e₁ (γ θ t))) (γ θ) (τ θ))
      (Real.sin α * (√(2 * π / (lam * κ₀)) * Real.exp (-ω ^ 2 / (2 * (lam * κ₀)))))
    have hsq_c : (conjugatedGrazingXRay3D lam
          (fun t => Real.cos (k * inner ℝ e₁ (γ θ t))) (γ θ) (τ θ) -
        Real.cos α * (√(2 * π / (lam * κ₀)) * Real.exp (-ω ^ 2 / (2 * (lam * κ₀))))) ^ 2 ≤
        (E_coeff / lam) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) herr_cos 2
    have hsq_s : (conjugatedGrazingXRay3D lam
          (fun t => Real.sin (k * inner ℝ e₁ (γ θ t))) (γ θ) (τ θ) -
        Real.sin α * (√(2 * π / (lam * κ₀)) * Real.exp (-ω ^ 2 / (2 * (lam * κ₀))))) ^ 2 ≤
        (E_coeff / lam) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) herr_sin 2
    have hmain_eq :
        (Real.cos α * (√(2 * π / (lam * κ₀)) * Real.exp (-ω ^ 2 / (2 * (lam * κ₀))))) ^ 2 +
        (Real.sin α * (√(2 * π / (lam * κ₀)) * Real.exp (-ω ^ 2 / (2 * (lam * κ₀))))) ^ 2 =
        (2 * π / (lam * κ₀)) * Real.exp (-ω ^ 2 / (lam * κ₀)) := by
      have hrt : √(2 * π / (lam * κ₀)) ^ 2 = 2 * π / (lam * κ₀) := Real.sq_sqrt (by positivity)
      have hexp : Real.exp (-ω ^ 2 / (2 * (lam * κ₀))) ^ 2 = Real.exp (-ω ^ 2 / (lam * κ₀)) := by
        rw [sq, ← Real.exp_add]; congr 1; field_simp [hlam_pos.ne', hκ₀_pos.ne']; ring
      calc _ = (Real.cos α ^ 2 + Real.sin α ^ 2) *
              (√(2 * π / (lam * κ₀)) ^ 2 * Real.exp (-ω ^ 2 / (2 * (lam * κ₀))) ^ 2) := by ring
        _ = 1 * ((2 * π / (lam * κ₀)) * Real.exp (-ω ^ 2 / (lam * κ₀))) := by
              rw [Real.cos_sq_add_sin_sq α, hrt, hexp]
        _ = (2 * π / (lam * κ₀)) * Real.exp (-ω ^ 2 / (lam * κ₀)) := one_mul _
    have hmain_ge : (2 * π / (lam * K_hi)) * Real.exp (-(k ^ 2 / (lam * (c₀ * κ_min))) *
          Real.cos θ ^ 2) ≤ (2 * π / (lam * κ₀)) * Real.exp (-ω ^ 2 / (lam * κ₀)) := by
      have hfac1 : 2 * π / (lam * K_hi) ≤ 2 * π / (lam * κ₀) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hlam_pos hκ₀_pos)
          (mul_le_mul_of_nonneg_left hκ₀_le hlam_pos.le)
      have hfac2 : Real.exp (-(k ^ 2 / (lam * (c₀ * κ_min))) * Real.cos θ ^ 2) ≤
          Real.exp (-ω ^ 2 / (lam * κ₀)) := by
        refine Real.exp_le_exp.2 ?_
        have hω2 : ω ^ 2 = (k ^ 2 * Real.cos θ ^ 2) / g₀ x v v := by
          rw [hω_eq, mul_pow, div_pow, Real.sq_sqrt hgv_pos.le]; ring
        rw [hω2]
        have hden : lam * (c₀ * κ_min) ≤ g₀ x v v * (lam * κ₀) := by
          have h1 := mul_le_mul hgv_lo hκ₀_ge hκ_min_pos.le hgv_pos.le
          have h2 := mul_le_mul_of_nonneg_left h1 hlam_pos.le
          linarith
        have hdiv := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ k ^ 2 * Real.cos θ ^ 2)
          (by positivity : 0 < lam * (c₀ * κ_min)) hden
        linarith [show -(k ^ 2 * Real.cos θ ^ 2 / g₀ x v v) / (lam * κ₀) =
          -(k ^ 2 * Real.cos θ ^ 2 / (g₀ x v v * (lam * κ₀))) by field_simp [hgv_pos.ne',
            hlam_pos.ne', hκ₀_pos.ne'],
          show -(k ^ 2 / (lam * (c₀ * κ_min))) * Real.cos θ ^ 2 =
            -(k ^ 2 * Real.cos θ ^ 2 / (lam * (c₀ * κ_min))) by ring]
      exact mul_le_mul hfac1 hfac2 (Real.exp_pos _).le (by positivity)
    linarith [show (1 / 2) * ((2 * π / (lam * K_hi)) *
      Real.exp (-(k ^ 2 / (lam * (c₀ * κ_min))) * Real.cos θ ^ 2)) =
      (π / (lam * K_hi)) * Real.exp (-(k ^ 2 / (lam * (c₀ * κ_min))) * Real.cos θ ^ 2) by ring]
  -- Integrate `hpt` over `θ ∈ 0..2π` and apply `uv_scalar_symbol_elliptic_lower_3D`!
  have hc_main : Continuous (fun θ : ℝ =>
      (π / (lam * K_hi)) * Real.exp (-(k ^ 2 / (lam * (c₀ * κ_min))) * Real.cos θ ^ 2)) :=
    continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (Real.continuous_cos.pow 2)))
  have hc_lhs : Continuous (fun θ : ℝ =>
      (π / (lam * K_hi)) * Real.exp (-(k ^ 2 / (lam * (c₀ * κ_min))) * Real.cos θ ^ 2) -
        2 * (E_coeff / lam) ^ 2) := hc_main.sub continuous_const
  have hmono := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
    (hc_lhs.intervalIntegrable (μ := volume) 0 (2 * π)) hint hpt
  rw [intervalIntegral.integral_sub (hc_main.intervalIntegrable (μ := volume) 0 (2 * π))
      (intervalIntegrable_const (μ := volume) (c := 2 * (E_coeff / lam) ^ 2)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hsym := uv_scalar_symbol_elliptic_lower_3D
    (by positivity : (0 : ℝ) ≤ k ^ 2 / (lam * (c₀ * κ_min)))
  have hmain_int : π ^ 2 / (2 * Real.exp 1 * lam * K_hi *
      √(1 + k ^ 2 / (lam * (c₀ * κ_min)))) ≤
      (π / (lam * K_hi)) * uvScalarSymbol3D (k ^ 2 / (lam * (c₀ * κ_min))) := by
    have hm := mul_le_mul_of_nonneg_left hsym (by positivity : (0 : ℝ) ≤ π / (lam * K_hi))
    have hrew : π / (lam * K_hi) *
        (π / (2 * Real.exp 1 * √(1 + k ^ 2 / (lam * (c₀ * κ_min))))) =
        π ^ 2 / (2 * Real.exp 1 * lam * K_hi * √(1 + k ^ 2 / (lam * (c₀ * κ_min)))) := by
      rw [div_mul_div_comm]; congr 1 <;> ring
    linarith
  -- Show `2π * 2 * (E_coeff / lam)² ≤ π² / (4 * exp 1 * lam * K_hi * √(1 + a))` from `lam ≥ lam₀`!
  have herr_small : (2 * π - 0) * (2 * (E_coeff / lam) ^ 2) ≤
      π ^ 2 / (4 * Real.exp 1 * lam * K_hi * √(1 + k ^ 2 / (lam * (c₀ * κ_min)))) := by
    have ha_le1 : k ^ 2 / (lam * (c₀ * κ_min)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h1 := mul_le_mul_of_nonneg_right hlam_freq (by positivity : (0 : ℝ) ≤ c₀ * κ_min)
      have h2 : k ^ 2 / (c₀ * κ_min) * (c₀ * κ_min) = k ^ 2 := by
        field_simp [hc₀.ne', hκ_min_pos.ne']
      linarith
    have hrt_le : √(1 + k ^ 2 / (lam * (c₀ * κ_min))) ≤ √2 :=
      Real.sqrt_le_sqrt (by linarith)
    have h1 : 4 * π * E_coeff ^ 2 / lam ^ 2 ≤ π ^ 2 / (4 * Real.exp 1 * lam * K_hi * √2) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hlam_pos) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hlam_err (by positivity : (0 : ℝ) ≤ π ^ 2 * lam)
      have hlhs : 16 * Real.exp 1 * K_hi * √2 * E_coeff ^ 2 / π * (π ^ 2 * lam) =
          4 * π * E_coeff ^ 2 * (4 * Real.exp 1 * lam * K_hi * √2) := by
        field_simp [Real.pi_pos.ne']; ring
      have hrhs : lam * (π ^ 2 * lam) = π ^ 2 * lam ^ 2 := by ring
      linarith only [hmul, hlhs, hrhs]
    have h2 : π ^ 2 / (4 * Real.exp 1 * lam * K_hi * √2) ≤
        π ^ 2 / (4 * Real.exp 1 * lam * K_hi * √(1 + k ^ 2 / (lam * (c₀ * κ_min)))) :=
      div_le_div_of_nonneg_left (sq_nonneg π) (by positivity)
        (mul_le_mul_of_nonneg_left hrt_le (by positivity))
    have h3 : (2 * π - 0) * (2 * (E_coeff / lam) ^ 2) = 4 * π * E_coeff ^ 2 / lam ^ 2 := by ring
    rw [h3]; exact h1.trans h2
  have hhalf : π ^ 2 / (2 * Real.exp 1 * lam * K_hi * √(1 + k ^ 2 / (lam * (c₀ * κ_min)))) -
      π ^ 2 / (4 * Real.exp 1 * lam * K_hi * √(1 + k ^ 2 / (lam * (c₀ * κ_min)))) =
      π ^ 2 / (4 * Real.exp 1 * lam * K_hi * √(1 + k ^ 2 / (lam * (c₀ * κ_min)))) := by
    have hrt_p : 0 < √(1 + k ^ 2 / (lam * (c₀ * κ_min))) := Real.sqrt_pos.2 (by positivity)
    field_simp [Real.exp_ne_zero, hlam_pos.ne', hK_hi_pos.ne', hrt_p.ne']; ring
  have huv_eq : (∫ θ in (0 : ℝ)..(2 * π),
      Real.exp (-(k ^ 2 / (lam * (c₀ * κ_min))) * Real.cos θ ^ 2)) =
      uvScalarSymbol3D (k ^ 2 / (lam * (c₀ * κ_min))) := rfl
  rw [huv_eq] at hmono
  linarith only [hmono, hmain_int, herr_small, hhalf]

/-- **Tangential Symmetric 2-Tensor Mode Constructor** in an orthonormal tangent frame `(e₁, e₂)`:
`tangentialSym2Mode3D e₁ e₂ h₁₁ h₁₂ h₂₂ u w =
  h₁₁ ⟨e₁, u⟩ ⟨e₁, w⟩ + h₁₂ (⟨e₁, u⟩ ⟨e₂, w⟩ + ⟨e₂, u⟩ ⟨e₁, w⟩) + h₂₂ ⟨e₂, u⟩ ⟨e₂, w⟩`. -/
noncomputable def tangentialSym2Mode3D (e₁ e₂ : EuclideanSpace ℝ (Fin 3))
    (h₁₁ h₁₂ h₂₂ : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  h₁₁ • (innerSL ℝ e₁).smulRight (innerSL ℝ e₁) +
  h₁₂ • ((innerSL ℝ e₁).smulRight (innerSL ℝ e₂) + (innerSL ℝ e₂).smulRight (innerSL ℝ e₁)) +
  h₂₂ • (innerSL ℝ e₂).smulRight (innerSL ℝ e₂)

theorem tangentialSym2Mode3D_apply (e₁ e₂ : EuclideanSpace ℝ (Fin 3))
    (h₁₁ h₁₂ h₂₂ : ℝ) (u w : EuclideanSpace ℝ (Fin 3)) :
    tangentialSym2Mode3D e₁ e₂ h₁₁ h₁₂ h₂₂ u w =
      h₁₁ * (inner ℝ e₁ u * inner ℝ e₁ w) +
      h₁₂ * (inner ℝ e₁ u * inner ℝ e₂ w + inner ℝ e₂ u * inner ℝ e₁ w) +
      h₂₂ * (inner ℝ e₂ u * inner ℝ e₂ w) := by
  simp only [tangentialSym2Mode3D, add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

theorem tangentialSym2Mode3D_symm (e₁ e₂ : EuclideanSpace ℝ (Fin 3))
    (h₁₁ h₁₂ h₂₂ : ℝ) (u w : EuclideanSpace ℝ (Fin 3)) :
    tangentialSym2Mode3D e₁ e₂ h₁₁ h₁₂ h₂₂ u w =
      tangentialSym2Mode3D e₁ e₂ h₁₁ h₁₂ h₂₂ w u := by
  rw [tangentialSym2Mode3D_apply, tangentialSym2Mode3D_apply]; ring

/-- Operator-norm bound of `tangentialSym2Mode3D` strictly linear in the Frobenius norm
`√(h₁₁² + 2 h₁₂² + h₂₂²)`! -/
theorem tangentialSym2Mode3D_abs_le {e₁ e₂ : EuclideanSpace ℝ (Fin 3)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₁ h₁₂ h₂₂ : ℝ)
    (u w : EuclideanSpace ℝ (Fin 3)) :
    |tangentialSym2Mode3D e₁ e₂ h₁₁ h₁₂ h₂₂ u w| ≤
      4 * √(h₁₁ ^ 2 + 2 * h₁₂ ^ 2 + h₂₂ ^ 2) * ‖u‖ * ‖w‖ := by
  rw [tangentialSym2Mode3D_apply]
  have h1u : |inner ℝ e₁ u| ≤ ‖u‖ := by
    have := abs_real_inner_le_norm e₁ u; rwa [he₁, one_mul] at this
  have h1w : |inner ℝ e₁ w| ≤ ‖w‖ := by
    have := abs_real_inner_le_norm e₁ w; rwa [he₁, one_mul] at this
  have h2u : |inner ℝ e₂ u| ≤ ‖u‖ := by
    have := abs_real_inner_le_norm e₂ u; rwa [he₂, one_mul] at this
  have h2w : |inner ℝ e₂ w| ≤ ‖w‖ := by
    have := abs_real_inner_le_norm e₂ w; rwa [he₂, one_mul] at this
  have hF : |h₁₁| + 2 * |h₁₂| + |h₂₂| ≤ 4 * √(h₁₁ ^ 2 + 2 * h₁₂ ^ 2 + h₂₂ ^ 2) := by
    have h1 : |h₁₁| ≤ √(h₁₁ ^ 2 + 2 * h₁₂ ^ 2 + h₂₂ ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg h₁₂, sq_nonneg h₂₂])
    have h2 : |h₁₂| ≤ √(h₁₁ ^ 2 + 2 * h₁₂ ^ 2 + h₂₂ ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg h₁₁, sq_nonneg h₁₂, sq_nonneg h₂₂])
    have h3 : |h₂₂| ≤ √(h₁₁ ^ 2 + 2 * h₁₂ ^ 2 + h₂₂ ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg h₁₁, sq_nonneg h₁₂])
    linarith
  have ht1 : |h₁₁ * (inner ℝ e₁ u * inner ℝ e₁ w)| ≤ |h₁₁| * (‖u‖ * ‖w‖) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul h1u h1w (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
  have ht2 : |h₁₂ * (inner ℝ e₁ u * inner ℝ e₂ w + inner ℝ e₂ u * inner ℝ e₁ w)| ≤
      2 * |h₁₂| * (‖u‖ * ‖w‖) := by
    rw [abs_mul]
    have ha : |inner ℝ e₁ u * inner ℝ e₂ w| ≤ ‖u‖ * ‖w‖ := by
      rw [abs_mul]; exact mul_le_mul h1u h2w (abs_nonneg _) (norm_nonneg _)
    have hb : |inner ℝ e₂ u * inner ℝ e₁ w| ≤ ‖u‖ * ‖w‖ := by
      rw [abs_mul]; exact mul_le_mul h2u h1w (abs_nonneg _) (norm_nonneg _)
    have hsum : |inner ℝ e₁ u * inner ℝ e₂ w + inner ℝ e₂ u * inner ℝ e₁ w| ≤ 2 * (‖u‖ * ‖w‖) :=
      (abs_add_le _ _).trans (by linarith)
    have hm := mul_le_mul_of_nonneg_left hsum (abs_nonneg h₁₂)
    linarith
  have ht3 : |h₂₂ * (inner ℝ e₂ u * inner ℝ e₂ w)| ≤ |h₂₂| * (‖u‖ * ‖w‖) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul h2u h2w (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
  have htr := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ht1 ht2)) ht3)
  have hm := mul_le_mul_of_nonneg_right hF (mul_nonneg (norm_nonneg u) (norm_nonneg w))
  linarith [show (|h₁₁| + 2 * |h₁₂| + |h₂₂|) * (‖u‖ * ‖w‖) =
    |h₁₁| * (‖u‖ * ‖w‖) + 2 * |h₁₂| * (‖u‖ * ‖w‖) + |h₂₂| * (‖u‖ * ‖w‖) by ring,
    show 4 * √(h₁₁ ^ 2 + 2 * h₁₂ ^ 2 + h₂₂ ^ 2) * (‖u‖ * ‖w‖) =
      4 * √(h₁₁ ^ 2 + 2 * h₁₂ ^ 2 + h₂₂ ^ 2) * ‖u‖ * ‖w‖ by ring]

/-- Single-geodesic curved-vs-full-line 2-tensor oscillatory X-ray approximation error for any
`1`-Lipschitz, `1`-bounded trigger `trig` (instantiated for both `Real.cos` and `Real.sin`). -/
private theorem curved_sym2_trig_err_3D
    {r₀ R c₀ C₀ M_Dg₀ L_g L_Dg τ_min k lam h₁₁ h₁₂ h₂₂ τ : ℝ}
    {g₀ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {x e₁ e₂ : EuclideanSpace ℝ (Fin 3)}
    {γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)}
    (trig : ℝ → ℝ)
    (hr₀ : 0 < r₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hMDg₀_nn : 0 ≤ M_Dg₀)
    (hLg_nn : 0 ≤ L_g) (hLDg_nn : 0 ≤ L_Dg) (hτ_min : 0 < τ_min) (hk : 0 ≤ k)
    (hlam_ge1 : 1 ≤ lam)
    (hconv₀ : (3 / (2 * c₀)) * M_Dg₀ * R < 1)
    (hg₀_symm : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), g₀ y a b = g₀ y b a)
    (hg₀_c : ContinuousOn g₀ (Metric.closedBall 0 R))
    (hg₀_d : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun z => g₀ z a b) (Dg₀ y a b) (Metric.closedBall 0 R) y)
    (hg₀_lo : ∀ y ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), c₀ * ‖w‖ ^ 2 ≤ g₀ y w w)
    (hg₀_hi : ∀ y ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), g₀ y w w ≤ C₀ * ‖w‖ ^ 2)
    (hDg₀_bd : ∀ y ∈ outerShell3D r₀ R, ∀ a b w : EuclideanSpace ℝ (Fin 3),
      |Dg₀ y a b w| ≤ M_Dg₀ * ‖a‖ * ‖b‖ * ‖w‖)
    (hg₀_lip : ∀ y ∈ outerShell3D r₀ R, ∀ z ∈ outerShell3D r₀ R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), |g₀ y a b - g₀ z a b| ≤ L_g * ‖y - z‖ * ‖a‖ * ‖b‖)
    (hDg₀_lip : ∀ y ∈ outerShell3D r₀ R, ∀ z ∈ outerShell3D r₀ R,
      ∀ a b w : EuclideanSpace ℝ (Fin 3),
        |Dg₀ y a b w - Dg₀ z a b w| ≤ L_Dg * ‖y - z‖ * ‖a‖ * ‖b‖ * ‖w‖)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (hτ_ge : τ_min ≤ τ) (hgeo : IsNonRadialGrazingGeodesic3D g₀ Dg₀ γ γ' γ'' r₀ R τ)
    (hγ0 : γ 0 = x) (hunit : g₀ (γ 0) (γ' 0) (γ' 0) = 1)
    (hκ₀_ge : (1 - (3 / (2 * c₀)) * M_Dg₀ * R) / C₀ ≤ ‖γ' 0‖ ^ 2 + inner ℝ (γ 0) (γ'' 0))
    (htrig_c : Continuous trig) (htrig_bd : ∀ u, |trig u| ≤ 1)
    (htrig_lip : ∀ u v, |trig u - trig v| ≤ |u - v|)
    (htail : |(∫ t in (-τ)..τ,
        Real.exp (-(lam * (‖γ' 0‖ ^ 2 + inner ℝ (γ 0) (γ'' 0)) / 2) * t ^ 2) *
          trig (k * inner ℝ e₁ x + k * inner ℝ e₁ (γ' 0) * t)) -
      trig (k * inner ℝ e₁ x) *
        (√(2 * π / (lam * (‖γ' 0‖ ^ 2 + inner ℝ (γ 0) (γ'' 0)))) *
          Real.exp (-(k * inner ℝ e₁ (γ' 0)) ^ 2 /
            (2 * (lam * (‖γ' 0‖ ^ 2 + inner ℝ (γ 0) (γ'' 0))))))| ≤
      (2 / (lam * (‖γ' 0‖ ^ 2 + inner ℝ (γ 0) (γ'' 0)) * τ)) *
        Real.exp (-(lam * (‖γ' 0‖ ^ 2 + inner ℝ (γ 0) (γ'' 0)) / 2) * τ ^ 2)) :
    let κ_min : ℝ := (1 - (3 / (2 * c₀)) * M_Dg₀ * R) / C₀
    let κ₀ : ℝ := ‖γ' 0‖ ^ 2 + inner ℝ (γ 0) (γ'' 0)
    let M₂ : ℝ := (3 / (2 * c₀ ^ 2)) * M_Dg₀
    let L_acc : ℝ := (L_g * M₂ / √c₀ + (3 / 2) * L_Dg / (c₀ * √c₀) +
        3 * M_Dg₀ * M₂ / √c₀) / c₀
    let C₃ : ℝ := (2 / √c₀) * M₂ + (1 / √c₀) * M₂ + R * L_acc
    let E_sym : ℝ := 16 * M₂ / (√c₀ * κ_min) +
        (4 / c₀) * (4 * (C₃ / 6) / κ_min ^ 2 +
          (3 * k * M₂ / 2) / (κ_min * √κ_min) + 2 / (κ_min * τ_min))
    let H := tangentialSym2Mode3D e₁ e₂ h₁₁ h₁₂ h₂₂
    let F : ℝ := √(h₁₁ ^ 2 + 2 * h₁₂ ^ 2 + h₂₂ ^ 2)
    |conjugatedGrazingTensorXRay3D lam (fun z => trig (k * inner ℝ e₁ z) • H) γ γ' τ -
      H (γ' 0) (γ' 0) * (trig (k * inner ℝ e₁ x) *
        (√(2 * π / (lam * κ₀)) *
          Real.exp (-(k * inner ℝ e₁ (γ' 0)) ^ 2 / (2 * (lam * κ₀)))))| ≤
      E_sym * F / lam := by
  dsimp only
  set κ_min : ℝ := (1 - (3 / (2 * c₀)) * M_Dg₀ * R) / C₀
  set κ₀ : ℝ := ‖γ' 0‖ ^ 2 + inner ℝ (γ 0) (γ'' 0)
  set M₂ : ℝ := (3 / (2 * c₀ ^ 2)) * M_Dg₀
  set L_acc : ℝ := (L_g * M₂ / √c₀ + (3 / 2) * L_Dg / (c₀ * √c₀) +
      3 * M_Dg₀ * M₂ / √c₀) / c₀
  set C₃ : ℝ := (2 / √c₀) * M₂ + (1 / √c₀) * M₂ + R * L_acc
  set E_sym : ℝ := 16 * M₂ / (√c₀ * κ_min) +
      (4 / c₀) * (4 * (C₃ / 6) / κ_min ^ 2 +
        (3 * k * M₂ / 2) / (κ_min * √κ_min) + 2 / (κ_min * τ_min))
  set H := tangentialSym2Mode3D e₁ e₂ h₁₁ h₁₂ h₂₂
  set F : ℝ := √(h₁₁ ^ 2 + 2 * h₁₂ ^ 2 + h₂₂ ^ 2)
  set α : ℝ := k * inner ℝ e₁ x
  set ω : ℝ := k * inner ℝ e₁ (γ' 0)
  have hκ_min_pos : 0 < κ_min := div_pos (by linarith) hC₀
  have hκ₀_pos : 0 < κ₀ := hκ_min_pos.trans_le hκ₀_ge
  have hM₂_nn : 0 ≤ M₂ := by positivity
  have hF_nn : 0 ≤ F := Real.sqrt_nonneg _
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam_ge1
  have hrt_lam : 1 ≤ √lam := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlam_ge1
  have h0_mem : (0 : ℝ) ∈ Icc (-τ) τ := ⟨by linarith [hgeo.hτ], hgeo.hτ.le⟩
  have hH0_le : |H (γ' 0) (γ' 0)| ≤ 4 * F / c₀ := by
    have h1 := tangentialSym2Mode3D_abs_le he₁ he₂ h₁₁ h₁₂ h₂₂ (γ' 0) (γ' 0)
    have hv0_sq : ‖γ' 0‖ ^ 2 ≤ 1 / c₀ := by
      have hlo0 := hg₀_lo (γ 0) (hgeo.in_shell 0 h0_mem) (γ' 0)
      rw [hunit] at hlo0; rw [le_div_iff₀ hc₀]; linarith
    have hm := mul_le_mul_of_nonneg_left hv0_sq (by positivity : (0 : ℝ) ≤ 4 * F)
    change |H (γ' 0) (γ' 0)| ≤ 4 * F / c₀
    linarith [show 4 * F * ‖γ' 0‖ * ‖γ' 0‖ = 4 * F * ‖γ' 0‖ ^ 2 by ring,
      show 4 * F * (1 / c₀) = 4 * F / c₀ by ring]
  have hlin_eq : ∀ t : ℝ, k * inner ℝ e₁ (γ 0 + t • γ' 0) = α + ω * t := fun t => by
    rw [hγ0, inner_add_right, inner_smul_right]; dsimp only [α, ω]; ring
  have hf_c : Continuous (fun z : EuclideanSpace ℝ (Fin 3) => trig (k * inner ℝ e₁ z)) :=
    htrig_c.comp (continuous_const.mul (innerSL ℝ e₁).continuous)
  have hsp := nonradial_curved_tensor_xray_stationary_phase_3D
    (f := fun z => trig (k * inner ℝ e₁ z)) (M_H := 4 * F) hr₀ hc₀ hC₀
    hMDg₀_nn hLg_nn hLDg_nn hlam_pos hk zero_le_one (by positivity) hconv₀ hg₀_symm hg₀_c hg₀_d
    hg₀_lo hg₀_hi hDg₀_bd hg₀_lip hDg₀_lip
    (tangentialSym2Mode3D_abs_le he₁ he₂ h₁₁ h₁₂ h₂₂) hgeo hunit
    (hf_c.comp_continuousOn (fun t ht => (hgeo.hasDeriv_γ t ht).continuousWithinAt))
    (hf_c.comp_continuousOn
      ((continuous_const.add (continuous_id.smul continuous_const)).continuousOn))
    (fun t _ => htrig_bd _)
    (fun t _ => by
      have h1 := htrig_lip (k * inner ℝ e₁ (γ t)) (k * inner ℝ e₁ (γ 0 + t • γ' 0))
      rw [← mul_sub, ← inner_sub_right, abs_mul, abs_of_nonneg hk] at h1
      have hi := abs_real_inner_le_norm e₁ (γ t - (γ 0 + t • γ' 0))
      rw [he₁, one_mul] at hi
      exact h1.trans (mul_le_mul_of_nonneg_left hi hk))
  have htailH : |H (γ' 0) (γ' 0) *
        (∫ t in (-τ)..τ, Real.exp (-(lam * κ₀ / 2) * t ^ 2) * trig (α + ω * t)) -
      H (γ' 0) (γ' 0) * (trig α *
        (√(2 * π / (lam * κ₀)) * Real.exp (-ω ^ 2 / (2 * (lam * κ₀)))))| ≤
      (4 * F / c₀) * ((2 / (lam * κ₀ * τ)) * Real.exp (-(lam * κ₀ / 2) * τ ^ 2)) := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul hH0_le htail (abs_nonneg _) (by positivity)
  have hcongr : (∫ t in (-τ)..τ,
        Real.exp (-(lam * κ₀ / 2) * t ^ 2) * trig (k * inner ℝ e₁ (γ 0 + t • γ' 0))) =
      ∫ t in (-τ)..τ, Real.exp (-(lam * κ₀ / 2) * t ^ 2) * trig (α + ω * t) :=
    intervalIntegral.integral_congr fun t _ => by rw [hlin_eq t]
  dsimp only at hsp
  rw [hcongr] at hsp
  have htri := (abs_sub_le _ (H (γ' 0) (γ' 0) *
    (∫ t in (-τ)..τ, Real.exp (-(lam * κ₀ / 2) * t ^ 2) * trig (α + ω * t))) _).trans
    (add_le_add hsp htailH)
  have ht2 : (3 * k * M₂ / 2) / ((lam * κ₀) * √(lam * κ₀)) ≤
      ((3 * k * M₂ / 2) / (κ_min * √κ_min)) / lam := by
    have hden : lam * (κ_min * √κ_min) ≤ (lam * κ₀) * √(lam * κ₀) := by
      rw [Real.sqrt_mul hlam_pos.le]
      have h1 := mul_le_mul hκ₀_ge (Real.sqrt_le_sqrt hκ₀_ge) (Real.sqrt_nonneg _) hκ₀_pos.le
      have h2 := mul_le_mul_of_nonneg_left h1 hlam_pos.le
      have h3 := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ lam * (κ₀ * √κ₀)) hrt_lam
      linarith only [h2, h3]
    have hdiv := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 3 * k * M₂ / 2)
      (by positivity) hden
    exact hdiv.trans_eq (by rw [mul_comm lam, ← div_div])
  have ht3 : (2 / (lam * κ₀ * τ)) * Real.exp (-(lam * κ₀ / 2) * τ ^ 2) ≤
      (2 / (κ_min * τ_min)) / lam := by
    have hexp_le1 : Real.exp (-(lam * κ₀ / 2) * τ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.2 (by
        have hnn := mul_nonneg (mul_pos hlam_pos hκ₀_pos).le (sq_nonneg τ)
        linarith only [hnn])
    have hden : lam * (κ_min * τ_min) ≤ lam * κ₀ * τ := by
      have h1 := mul_le_mul hκ₀_ge hτ_ge hτ_min.le hκ₀_pos.le
      have h2 := mul_le_mul_of_nonneg_left h1 hlam_pos.le
      linarith only [h2]
    have hdiv := div_le_div_of_nonneg_left zero_le_two (by positivity) hden
    have hm := mul_le_mul hdiv hexp_le1 (Real.exp_pos _).le (by positivity)
    exact hm.trans_eq (by rw [mul_one, mul_comm lam, ← div_div])
  have hcomb := mul_le_mul_of_nonneg_left (add_le_add ht2 ht3)
    (by positivity : (0 : ℝ) ≤ 4 * F / c₀)
  dsimp only [E_sym]
  have ht0 : 4 * 1 * (4 * F) * M₂ / (√c₀ * lam * κ_min) =
      16 * M₂ / (√c₀ * κ_min) * F / lam := by
    have hrt : 0 < √c₀ := Real.sqrt_pos.2 hc₀
    field_simp [hrt.ne', hlam_pos.ne', hκ_min_pos.ne']; ring
  have ht1 : 4 * 1 * (C₃ / 6) / (lam * κ_min ^ 2) =
      (4 * (C₃ / 6) / κ_min ^ 2) / lam := by
    rw [mul_one, mul_comm lam, ← div_div]
  have hdist : 4 * F / c₀ * (4 * 1 * (C₃ / 6) / (lam * κ_min ^ 2) +
        (3 * k * M₂ / 2) / ((lam * κ₀) * √(lam * κ₀))) +
        4 * F / c₀ * (2 / (lam * κ₀ * τ) * Real.exp (-(lam * κ₀ / 2) * τ ^ 2)) =
      4 * F / c₀ * ((4 * (C₃ / 6) / κ_min ^ 2) / lam) +
      4 * F / c₀ * ((3 * k * M₂ / 2) / ((lam * κ₀) * √(lam * κ₀)) +
        2 / (lam * κ₀ * τ) * Real.exp (-(lam * κ₀ / 2) * τ ^ 2)) := by
    rw [ht1]; ring
  have hsum : 16 * M₂ / (√c₀ * κ_min) * F / lam +
        4 * F / c₀ * ((4 * (C₃ / 6) / κ_min ^ 2) / lam) +
        4 * F / c₀ * (((3 * k * M₂ / 2) / (κ_min * √κ_min)) / lam +
          (2 / (κ_min * τ_min)) / lam) =
      (16 * M₂ / (√c₀ * κ_min) + 4 / c₀ * (4 * (C₃ / 6) / κ_min ^ 2 +
        (3 * k * M₂ / 2) / (κ_min * √κ_min) + 2 / (κ_min * τ_min))) * F / lam := by
    ring
  linarith only [htri, hcomb, ht0, hdist, hsum]

/-- Single-angle pointwise lower bound for the curved-metric conjugated 2-tensor normal
operator, split out for modular proof checking. -/
private theorem curved_normal_op_sym2_pointwise_lower_3D
    {r₀ R c₀ C₀ M_Dg₀ L_g L_Dg τ_min k lam h₁₁ h₁₂ h₂₂ θ τ : ℝ}
    {g₀ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {x e₁ e₂ : EuclideanSpace ℝ (Fin 3)}
    {γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hr₀ : 0 < r₀) (hr₀R : r₀ ≤ R) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hMDg₀_nn : 0 ≤ M_Dg₀)
    (hLg_nn : 0 ≤ L_g) (hLDg_nn : 0 ≤ L_Dg) (hτ_min : 0 < τ_min) (hk : 0 ≤ k)
    (hlam_ge1 : 1 ≤ lam)
    (hconv₀ : (3 / (2 * c₀)) * M_Dg₀ * R < 1)
    (hg₀_symm : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), g₀ y a b = g₀ y b a)
    (hg₀_c : ContinuousOn g₀ (Metric.closedBall 0 R))
    (hg₀_d : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun z => g₀ z a b) (Dg₀ y a b) (Metric.closedBall 0 R) y)
    (hg₀_lo : ∀ y ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), c₀ * ‖w‖ ^ 2 ≤ g₀ y w w)
    (hg₀_hi : ∀ y ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), g₀ y w w ≤ C₀ * ‖w‖ ^ 2)
    (hDg₀_bd : ∀ y ∈ outerShell3D r₀ R, ∀ a b w : EuclideanSpace ℝ (Fin 3),
      |Dg₀ y a b w| ≤ M_Dg₀ * ‖a‖ * ‖b‖ * ‖w‖)
    (hg₀_lip : ∀ y ∈ outerShell3D r₀ R, ∀ z ∈ outerShell3D r₀ R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), |g₀ y a b - g₀ z a b| ≤ L_g * ‖y - z‖ * ‖a‖ * ‖b‖)
    (hDg₀_lip : ∀ y ∈ outerShell3D r₀ R, ∀ z ∈ outerShell3D r₀ R,
      ∀ a b w : EuclideanSpace ℝ (Fin 3),
        |Dg₀ y a b w - Dg₀ z a b w| ≤ L_Dg * ‖y - z‖ * ‖a‖ * ‖b‖ * ‖w‖)
    (hx : x ∈ outerShell3D r₀ R) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he12 : inner ℝ e₁ e₂ = 0)
    (hτ_ge : τ_min ≤ τ) (hgeo : IsNonRadialGrazingGeodesic3D g₀ Dg₀ γ γ' γ'' r₀ R τ)
    (hγ0 : γ 0 = x)
    (hγ'0 : γ' 0 = (1 / √(g₀ x (Real.cos θ • e₁ + Real.sin θ • e₂)
        (Real.cos θ • e₁ + Real.sin θ • e₂))) • (Real.cos θ • e₁ + Real.sin θ • e₂)) :
    let κ_min : ℝ := (1 - (3 / (2 * c₀)) * M_Dg₀ * R) / C₀
    let K_hi : ℝ := (1 + (3 / (2 * c₀)) * M_Dg₀ * R) / c₀
    let M₂ : ℝ := (3 / (2 * c₀ ^ 2)) * M_Dg₀
    let L_acc : ℝ := (L_g * M₂ / √c₀ + (3 / 2) * L_Dg / (c₀ * √c₀) +
        3 * M_Dg₀ * M₂ / √c₀) / c₀
    let C₃ : ℝ := (2 / √c₀) * M₂ + (1 / √c₀) * M₂ + R * L_acc
    let E_sym : ℝ := 16 * M₂ / (√c₀ * κ_min) +
        (4 / c₀) * (4 * (C₃ / 6) / κ_min ^ 2 +
          (3 * k * M₂ / 2) / (κ_min * √κ_min) + 2 / (κ_min * τ_min))
    let H := tangentialSym2Mode3D e₁ e₂ h₁₁ h₁₂ h₂₂
    let F : ℝ := √(h₁₁ ^ 2 + 2 * h₁₂ ^ 2 + h₂₂ ^ 2)
    let q : ℝ := h₁₁ * Real.cos θ ^ 2 + 2 * h₁₂ * Real.cos θ * Real.sin θ +
        h₂₂ * Real.sin θ ^ 2
    (π / (C₀ ^ 2 * lam * K_hi)) *
        (Real.exp (-(k ^ 2 / (lam * (c₀ * κ_min))) * Real.cos θ ^ 2) * q ^ 2) -
      2 * (E_sym * F / lam) ^ 2 ≤
      conjugatedGrazingTensorXRay3D lam (fun z => Real.cos (k * inner ℝ e₁ z) • H) γ γ' τ ^ 2 +
      conjugatedGrazingTensorXRay3D lam (fun z => Real.sin (k * inner ℝ e₁ z) • H) γ γ' τ ^ 2 := by
  dsimp only
  set κ_min : ℝ := (1 - (3 / (2 * c₀)) * M_Dg₀ * R) / C₀
  set K_hi : ℝ := (1 + (3 / (2 * c₀)) * M_Dg₀ * R) / c₀
  set M₂ : ℝ := (3 / (2 * c₀ ^ 2)) * M_Dg₀
  set L_acc : ℝ := (L_g * M₂ / √c₀ + (3 / 2) * L_Dg / (c₀ * √c₀) +
      3 * M_Dg₀ * M₂ / √c₀) / c₀
  set C₃ : ℝ := (2 / √c₀) * M₂ + (1 / √c₀) * M₂ + R * L_acc
  have hR_pos : 0 < R := hr₀.trans_le hr₀R
  have hκ_min_pos : 0 < κ_min := div_pos (by linarith) hC₀
  have hK_hi_pos : 0 < K_hi := div_pos (by positivity) hc₀
  set E_sym : ℝ := 16 * M₂ / (√c₀ * κ_min) +
      (4 / c₀) * (4 * (C₃ / 6) / κ_min ^ 2 +
        (3 * k * M₂ / 2) / (κ_min * √κ_min) + 2 / (κ_min * τ_min))
  set H := tangentialSym2Mode3D e₁ e₂ h₁₁ h₁₂ h₂₂
  set F : ℝ := √(h₁₁ ^ 2 + 2 * h₁₂ ^ 2 + h₂₂ ^ 2)
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam_ge1
  set q : ℝ := h₁₁ * Real.cos θ ^ 2 + 2 * h₁₂ * Real.cos θ * Real.sin θ +
      h₂₂ * Real.sin θ ^ 2
  set v : EuclideanSpace ℝ (Fin 3) := Real.cos θ • e₁ + Real.sin θ • e₂
  have he11 : inner ℝ e₁ e₁ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
  have he22 : inner ℝ e₂ e₂ = 1 := by rw [real_inner_self_eq_norm_sq, he₂, one_pow]
  have he21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm, he12]
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [v, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, he11, he22, he12, he21]
      linarith [Real.cos_sq_add_sin_sq θ]
    have h1 : ‖v‖ = √1 := by rw [← hsq, Real.sqrt_sq (norm_nonneg v)]
    rwa [Real.sqrt_one] at h1
  have hgv_lo : c₀ ≤ g₀ x v v := by
    have h1 := hg₀_lo x hx v; rwa [hv_norm, one_pow, mul_one] at h1
  have hgv_hi : g₀ x v v ≤ C₀ := by
    have h1 := hg₀_hi x hx v; rwa [hv_norm, one_pow, mul_one] at h1
  have hgv_pos : 0 < g₀ x v v := hc₀.trans_le hgv_lo
  have hunit : g₀ (γ 0) (γ' 0) (γ' 0) = 1 := by
    rw [hγ0, hγ'0, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
    have hsq : √(g₀ x v v) ^ 2 = g₀ x v v := Real.sq_sqrt hgv_pos.le
    calc (1 / √(g₀ x v v)) * ((1 / √(g₀ x v v)) * g₀ x v v)
        = g₀ x v v / √(g₀ x v v) ^ 2 := by ring
      _ = g₀ x v v / g₀ x v v := by rw [hsq]
      _ = 1 := div_self hgv_pos.ne'
  have hHv : H (γ' 0) (γ' 0) = q / g₀ x v v := by
    rw [hγ'0, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
    have hHvv : H v v = q := by
      dsimp only [H, q]
      rw [tangentialSym2Mode3D_apply]
      have hv1 : inner ℝ e₁ v = Real.cos θ := by
        simp only [v, inner_add_right, inner_smul_right, he11, he12]; ring
      have hv2 : inner ℝ e₂ v = Real.sin θ := by
        simp only [v, inner_add_right, inner_smul_right, he22, he21]; ring
      rw [hv1, hv2]; ring
    rw [hHvv]
    have hsq : √(g₀ x v v) ^ 2 = g₀ x v v := Real.sq_sqrt hgv_pos.le
    calc (1 / √(g₀ x v v)) * ((1 / √(g₀ x v v)) * q)
        = q / √(g₀ x v v) ^ 2 := by ring
      _ = q / g₀ x v v := by rw [hsq]
  obtain ⟨-, -, -, -, hφ''_bd, -⟩ :=
    nonradial_grazing_geodesic_bounds_3D hc₀ hC₀ hMDg₀_nn hconv₀ hg₀_symm hg₀_c hg₀_d
      hg₀_lo hg₀_hi hDg₀_bd hgeo hunit
  have h0_mem : (0 : ℝ) ∈ Icc (-τ) τ := ⟨by linarith [hgeo.hτ], hgeo.hτ.le⟩
  set κ₀ : ℝ := ‖γ' 0‖ ^ 2 + inner ℝ (γ 0) (γ'' 0)
  have hκ₀_ge : κ_min ≤ κ₀ := (hφ''_bd 0 h0_mem).1
  have hκ₀_le : κ₀ ≤ K_hi := (hφ''_bd 0 h0_mem).2
  have hκ₀_pos : 0 < κ₀ := hκ_min_pos.trans_le hκ₀_ge
  set α : ℝ := k * inner ℝ e₁ x
  set ω : ℝ := k * inner ℝ e₁ (γ' 0)
  have hω_eq : ω = (k / √(g₀ x v v)) * Real.cos θ := by
    dsimp only [ω]; rw [hγ'0, inner_smul_right]
    have hv1 : inner ℝ e₁ v = Real.cos θ := by
      simp only [v, inner_add_right, inner_smul_right, he11, he12]; ring
    rw [hv1]; ring
  -- Bound curved-vs-full-line 2-tensor error for `cos` & `sin` via `curved_sym2_trig_err_3D`!
  have htail_both := truncated_vs_full_gaussian_trig_error (mul_pos hlam_pos hκ₀_pos) hgeo.hτ α ω
  have herr_cos : |conjugatedGrazingTensorXRay3D lam
        (fun z => Real.cos (k * inner ℝ e₁ z) • H) γ γ' τ -
      H (γ' 0) (γ' 0) * (Real.cos α *
        (√(2 * π / (lam * κ₀)) * Real.exp (-ω ^ 2 / (2 * (lam * κ₀)))))| ≤
      E_sym * F / lam :=
    curved_sym2_trig_err_3D Real.cos hr₀ hc₀ hC₀ hMDg₀_nn hLg_nn hLDg_nn hτ_min hk hlam_ge1
      hconv₀ hg₀_symm hg₀_c hg₀_d hg₀_lo hg₀_hi hDg₀_bd hg₀_lip hDg₀_lip he₁ he₂ hτ_ge hgeo hγ0
      hunit hκ₀_ge Real.continuous_cos Real.abs_cos_le_one Real.abs_cos_sub_cos_le htail_both.1
  have herr_sin : |conjugatedGrazingTensorXRay3D lam
        (fun z => Real.sin (k * inner ℝ e₁ z) • H) γ γ' τ -
      H (γ' 0) (γ' 0) * (Real.sin α *
        (√(2 * π / (lam * κ₀)) * Real.exp (-ω ^ 2 / (2 * (lam * κ₀)))))| ≤
      E_sym * F / lam :=
    curved_sym2_trig_err_3D Real.sin hr₀ hc₀ hC₀ hMDg₀_nn hLg_nn hLDg_nn hτ_min hk hlam_ge1
      hconv₀ hg₀_symm hg₀_c hg₀_d hg₀_lo hg₀_hi hDg₀_bd hg₀_lip hDg₀_lip he₁ he₂ hτ_ge hgeo hγ0
      hunit hκ₀_ge Real.continuous_sin Real.abs_sin_le_one Real.abs_sin_sub_sin_le htail_both.2
  -- Apply `(1/2) B² - (A - B)² ≤ A²` to both `cos` and `sin` and lower-bound the main term!
  have hq_c := half_sq_sub_err_sq_le
    (conjugatedGrazingTensorXRay3D lam
      (fun z => Real.cos (k * inner ℝ e₁ z) • H) γ γ' τ)
    (H (γ' 0) (γ' 0) * (Real.cos α *
      (√(2 * π / (lam * κ₀)) * Real.exp (-ω ^ 2 / (2 * (lam * κ₀))))))
  have hq_s := half_sq_sub_err_sq_le
    (conjugatedGrazingTensorXRay3D lam
      (fun z => Real.sin (k * inner ℝ e₁ z) • H) γ γ' τ)
    (H (γ' 0) (γ' 0) * (Real.sin α *
      (√(2 * π / (lam * κ₀)) * Real.exp (-ω ^ 2 / (2 * (lam * κ₀))))))
  have hsq_c : (conjugatedGrazingTensorXRay3D lam
        (fun z => Real.cos (k * inner ℝ e₁ z) • H) γ γ' τ -
      H (γ' 0) (γ' 0) * (Real.cos α *
        (√(2 * π / (lam * κ₀)) * Real.exp (-ω ^ 2 / (2 * (lam * κ₀)))))) ^ 2 ≤
      (E_sym * F / lam) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) herr_cos 2
  have hsq_s : (conjugatedGrazingTensorXRay3D lam
        (fun z => Real.sin (k * inner ℝ e₁ z) • H) γ γ' τ -
      H (γ' 0) (γ' 0) * (Real.sin α *
        (√(2 * π / (lam * κ₀)) * Real.exp (-ω ^ 2 / (2 * (lam * κ₀)))))) ^ 2 ≤
      (E_sym * F / lam) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) herr_sin 2
  have hmain_eq :
      (H (γ' 0) (γ' 0) * (Real.cos α *
        (√(2 * π / (lam * κ₀)) * Real.exp (-ω ^ 2 / (2 * (lam * κ₀)))))) ^ 2 +
      (H (γ' 0) (γ' 0) * (Real.sin α *
        (√(2 * π / (lam * κ₀)) * Real.exp (-ω ^ 2 / (2 * (lam * κ₀)))))) ^ 2 =
      (2 * π / (lam * κ₀)) * Real.exp (-ω ^ 2 / (lam * κ₀)) * (q ^ 2 / g₀ x v v ^ 2) := by
    have hrt : √(2 * π / (lam * κ₀)) ^ 2 = 2 * π / (lam * κ₀) := Real.sq_sqrt (by positivity)
    have hexp : Real.exp (-ω ^ 2 / (2 * (lam * κ₀))) ^ 2 = Real.exp (-ω ^ 2 / (lam * κ₀)) := by
      rw [sq, ← Real.exp_add]; congr 1; field_simp [hlam_pos.ne', hκ₀_pos.ne']; ring
    rw [hHv]
    calc _ = (Real.cos α ^ 2 + Real.sin α ^ 2) *
            (√(2 * π / (lam * κ₀)) ^ 2 * Real.exp (-ω ^ 2 / (2 * (lam * κ₀))) ^ 2) *
            (q ^ 2 / g₀ x v v ^ 2) := by ring
      _ = 1 * ((2 * π / (lam * κ₀)) * Real.exp (-ω ^ 2 / (lam * κ₀))) *
            (q ^ 2 / g₀ x v v ^ 2) := by rw [Real.cos_sq_add_sin_sq α, hrt, hexp]
      _ = (2 * π / (lam * κ₀)) * Real.exp (-ω ^ 2 / (lam * κ₀)) *
            (q ^ 2 / g₀ x v v ^ 2) := by ring
  have hmain_ge : (2 * π / (C₀ ^ 2 * lam * K_hi)) *
        (Real.exp (-(k ^ 2 / (lam * (c₀ * κ_min))) * Real.cos θ ^ 2) * q ^ 2) ≤
      (2 * π / (lam * κ₀)) * Real.exp (-ω ^ 2 / (lam * κ₀)) * (q ^ 2 / g₀ x v v ^ 2) := by
    have hfac1 : 2 * π / (lam * K_hi) ≤ 2 * π / (lam * κ₀) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hlam_pos hκ₀_pos)
        (mul_le_mul_of_nonneg_left hκ₀_le hlam_pos.le)
    have hfac2 : Real.exp (-(k ^ 2 / (lam * (c₀ * κ_min))) * Real.cos θ ^ 2) ≤
        Real.exp (-ω ^ 2 / (lam * κ₀)) := by
      refine Real.exp_le_exp.2 ?_
      have hω2 : ω ^ 2 = (k ^ 2 * Real.cos θ ^ 2) / g₀ x v v := by
        rw [hω_eq, mul_pow, div_pow, Real.sq_sqrt hgv_pos.le]; ring
      rw [hω2]
      have hden : lam * (c₀ * κ_min) ≤ g₀ x v v * (lam * κ₀) := by
        have h1 := mul_le_mul hgv_lo hκ₀_ge hκ_min_pos.le hgv_pos.le
        have h2 := mul_le_mul_of_nonneg_left h1 hlam_pos.le
        linarith
      have hdiv := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ k ^ 2 * Real.cos θ ^ 2)
        (by positivity : 0 < lam * (c₀ * κ_min)) hden
      linarith [show -(k ^ 2 * Real.cos θ ^ 2 / g₀ x v v) / (lam * κ₀) =
        -(k ^ 2 * Real.cos θ ^ 2 / (g₀ x v v * (lam * κ₀))) by field_simp [hgv_pos.ne',
          hlam_pos.ne', hκ₀_pos.ne'],
        show -(k ^ 2 / (lam * (c₀ * κ_min))) * Real.cos θ ^ 2 =
          -(k ^ 2 * Real.cos θ ^ 2 / (lam * (c₀ * κ_min))) by ring]
    have hfac3 : q ^ 2 / C₀ ^ 2 ≤ q ^ 2 / g₀ x v v ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hgv_pos)
        (pow_le_pow_left₀ hgv_pos.le hgv_hi 2)
    have hm1 := mul_le_mul hfac1 hfac2 (Real.exp_pos _).le (by positivity)
    have hm2 := mul_le_mul hm1 hfac3 (by positivity) (by positivity)
    have hrew : (2 * π / (lam * K_hi)) *
          Real.exp (-(k ^ 2 / (lam * (c₀ * κ_min))) * Real.cos θ ^ 2) * (q ^ 2 / C₀ ^ 2) =
        (2 * π / (C₀ ^ 2 * lam * K_hi)) *
          (Real.exp (-(k ^ 2 / (lam * (c₀ * κ_min))) * Real.cos θ ^ 2) * q ^ 2) := by
      field_simp [hC₀.ne', hlam_pos.ne', hK_hi_pos.ne']
    linarith only [hm2, hrew]
  have hhalf_pt : (1 / 2) * ((2 * π / (C₀ ^ 2 * lam * K_hi)) *
      (Real.exp (-(k ^ 2 / (lam * (c₀ * κ_min))) * Real.cos θ ^ 2) * q ^ 2)) =
      (π / (C₀ ^ 2 * lam * K_hi)) *
        (Real.exp (-(k ^ 2 / (lam * (c₀ * κ_min))) * Real.cos θ ^ 2) * q ^ 2) := by ring
  linarith only [hq_c, hq_s, hsq_c, hsq_s, hmain_eq, hmain_ge, hhalf_pt]


/-- **True Curved-Metric Full 3-Component Symmetric-2-Tensor Normal-Operator Quantization on One
Plane-Wave Mode (No Assumed Operator Remainder):** single-mode scope: one frequency `k`, constant
amplitude, one base point, `λ₀` depending on `k`, along a given family of grazing geodesics.
for ANY strictly radial-foliation convex non-radial Lipschitz-`C¹` 3D SPD metric `(g₀, Dg₀)` and
ANY tangential frequency `k ≥ 0`, there exists an explicit Carleman threshold `λ₀ > 0`
(INDEPENDENT of the tensor amplitudes `(h₁₁, h₁₂, h₂₂)`!) such that for EVERY `lam ≥ λ₀`, the
**TRUE CURVED-METRIC CONJUGATED 2-TENSOR NORMAL OPERATOR** evaluated on the plane-wave 2-tensor
`H = tangentialSym2Mode3D e₁ e₂ h₁₁ h₁₂ h₂₂` satisfies:
`(π / (200000 * exp 1 * C₀² * lam * K_hi)) / (1 + k² / (lam * c₀ * κ_min))^(5/2) *
    (h₁₁² + 2 h₁₂² + h₂₂²) ≤
  ∫ θ in 0..2π, (I_λ^{(2)}(cos • H; γ θ, γ' θ, τ θ)² + I_λ^{(2)}(sin • H; γ θ, γ' θ, τ θ)²)`
and hence vanishing of the curved normal operator forces **`h₁₁ = 0 ∧ h₁₂ = 0 ∧ h₂₂ = 0`**! -/
theorem curved_normal_op_sym2_quantization_3D {r₀ R c₀ C₀ M_Dg₀ L_g L_Dg τ_min k : ℝ}
    {g₀ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hr₀ : 0 < r₀) (hr₀R : r₀ ≤ R) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hMDg₀_nn : 0 ≤ M_Dg₀)
    (hLg_nn : 0 ≤ L_g) (hLDg_nn : 0 ≤ L_Dg) (hτ_min : 0 < τ_min) (hk : 0 ≤ k)
    (hconv₀ : (3 / (2 * c₀)) * M_Dg₀ * R < 1)
    (hg₀_symm : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), g₀ x a b = g₀ x b a)
    (hg₀_c : ContinuousOn g₀ (Metric.closedBall 0 R))
    (hg₀_d : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun y => g₀ y a b) (Dg₀ x a b) (Metric.closedBall 0 R) x)
    (hg₀_lo : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), c₀ * ‖w‖ ^ 2 ≤ g₀ x w w)
    (hg₀_hi : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), g₀ x w w ≤ C₀ * ‖w‖ ^ 2)
    (hDg₀_bd : ∀ x ∈ outerShell3D r₀ R, ∀ a b w : EuclideanSpace ℝ (Fin 3),
      |Dg₀ x a b w| ≤ M_Dg₀ * ‖a‖ * ‖b‖ * ‖w‖)
    (hg₀_lip : ∀ x ∈ outerShell3D r₀ R, ∀ y ∈ outerShell3D r₀ R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), |g₀ x a b - g₀ y a b| ≤ L_g * ‖x - y‖ * ‖a‖ * ‖b‖)
    (hDg₀_lip : ∀ x ∈ outerShell3D r₀ R, ∀ y ∈ outerShell3D r₀ R,
      ∀ a b w : EuclideanSpace ℝ (Fin 3),
        |Dg₀ x a b w - Dg₀ y a b w| ≤ L_Dg * ‖x - y‖ * ‖a‖ * ‖b‖ * ‖w‖) :
    let κ_min : ℝ := (1 - (3 / (2 * c₀)) * M_Dg₀ * R) / C₀
    let K_hi : ℝ := (1 + (3 / (2 * c₀)) * M_Dg₀ * R) / c₀
    ∃ lam₀ > 0, ∀ (lam h₁₁ h₁₂ h₂₂ : ℝ) (x e₁ e₂ : EuclideanSpace ℝ (Fin 3))
      (τ : ℝ → ℝ) (γ γ' γ'' : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)),
      lam₀ ≤ lam →
      x ∈ outerShell3D r₀ R → ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
      (∀ θ ∈ Icc (0 : ℝ) (2 * π),
        τ_min ≤ τ θ ∧
        IsNonRadialGrazingGeodesic3D g₀ Dg₀ (γ θ) (γ' θ) (γ'' θ) r₀ R (τ θ) ∧
        γ θ 0 = x ∧
        let v : EuclideanSpace ℝ (Fin 3) := Real.cos θ • e₁ + Real.sin θ • e₂
        γ' θ 0 = (1 / √(g₀ x v v)) • v) →
      let H := tangentialSym2Mode3D e₁ e₂ h₁₁ h₁₂ h₂₂
      let N : ℝ := ∫ θ in (0 : ℝ)..(2 * π),
        (conjugatedGrazingTensorXRay3D lam
            (fun z => Real.cos (k * inner ℝ e₁ z) • H) (γ θ) (γ' θ) (τ θ) ^ 2 +
         conjugatedGrazingTensorXRay3D lam
            (fun z => Real.sin (k * inner ℝ e₁ z) • H) (γ θ) (γ' θ) (τ θ) ^ 2)
      IntervalIntegrable (fun θ =>
        conjugatedGrazingTensorXRay3D lam
            (fun z => Real.cos (k * inner ℝ e₁ z) • H) (γ θ) (γ' θ) (τ θ) ^ 2 +
        conjugatedGrazingTensorXRay3D lam
            (fun z => Real.sin (k * inner ℝ e₁ z) • H) (γ θ) (γ' θ) (τ θ) ^ 2)
        volume 0 (2 * π) →
      ((π / (200000 * Real.exp 1 * C₀ ^ 2 * lam * K_hi)) /
          (1 + k ^ 2 / (lam * (c₀ * κ_min))) ^ (5 / 2 : ℝ) *
          (h₁₁ ^ 2 + 2 * h₁₂ ^ 2 + h₂₂ ^ 2) ≤ N) ∧
      (N ≤ 0 → h₁₁ = 0 ∧ h₁₂ = 0 ∧ h₂₂ = 0) := by
  dsimp only
  set κ_min : ℝ := (1 - (3 / (2 * c₀)) * M_Dg₀ * R) / C₀
  set K_hi : ℝ := (1 + (3 / (2 * c₀)) * M_Dg₀ * R) / c₀
  set M₂ : ℝ := (3 / (2 * c₀ ^ 2)) * M_Dg₀
  set L_acc : ℝ := (L_g * M₂ / √c₀ + (3 / 2) * L_Dg / (c₀ * √c₀) +
      3 * M_Dg₀ * M₂ / √c₀) / c₀
  set C₃ : ℝ := (2 / √c₀) * M₂ + (1 / √c₀) * M₂ + R * L_acc
  have hR_pos : 0 < R := hr₀.trans_le hr₀R
  have hκ_min_pos : 0 < κ_min := div_pos (by linarith) hC₀
  have hK_hi_pos : 0 < K_hi := div_pos (by positivity) hc₀
  have hM₂_nn : 0 ≤ M₂ := by positivity
  have hC₃_nn : 0 ≤ C₃ := by positivity
  -- Unit-Frobenius error constant `E_sym`: actual error for `(h₁₁, h₁₂, h₂₂)` is
  -- `≤ E_sym * F / lam`!
  set E_sym : ℝ := 16 * M₂ / (√c₀ * κ_min) +
      (4 / c₀) * (4 * (C₃ / 6) / κ_min ^ 2 +
        (3 * k * M₂ / 2) / (κ_min * √κ_min) + 2 / (κ_min * τ_min))
  have hEsym_nn : 0 ≤ E_sym := by positivity
  -- Notice `2 ^ (5 / 2 : ℝ) ≤ 8`! Use `8` cleanly so zero `rpow` headaches in `lam₀`!
  set lam₀ : ℝ := max 1 (max (k ^ 2 / (c₀ * κ_min))
      (6400000 * Real.exp 1 * C₀ ^ 2 * K_hi * E_sym ^ 2))
  have hlam₀_pos : 0 < lam₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨lam₀, hlam₀_pos, fun lam h₁₁ h₁₂ h₂₂ x e₁ e₂ τ γ γ' γ'' hlam_ge hx he₁ he₂ he12
    hfam hint => ?_⟩
  set H := tangentialSym2Mode3D e₁ e₂ h₁₁ h₁₂ h₂₂
  set F : ℝ := √(h₁₁ ^ 2 + 2 * h₁₂ ^ 2 + h₂₂ ^ 2)
  have hF_nn : 0 ≤ F := Real.sqrt_nonneg _
  have hF_sq : F ^ 2 = h₁₁ ^ 2 + 2 * h₁₂ ^ 2 + h₂₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hlam_pos : 0 < lam := hlam₀_pos.trans_le hlam_ge
  have hlam_ge1 : 1 ≤ lam := (le_max_left _ _).trans hlam_ge
  have hrt_lam : 1 ≤ √lam := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlam_ge1
  have hlam_freq : k ^ 2 / (c₀ * κ_min) ≤ lam :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hlam_ge)
  have hlam_err : 6400000 * Real.exp 1 * C₀ ^ 2 * K_hi * E_sym ^ 2 ≤ lam :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hlam_ge)
  set q : ℝ → ℝ := fun θ =>
    h₁₁ * Real.cos θ ^ 2 + 2 * h₁₂ * Real.cos θ * Real.sin θ + h₂₂ * Real.sin θ ^ 2
  -- Pointwise lower bound at each `θ ∈ Icc 0 (2 * π)` via helper!
  have hpt : ∀ θ ∈ Icc (0 : ℝ) (2 * π),
      (π / (C₀ ^ 2 * lam * K_hi)) *
          (Real.exp (-(k ^ 2 / (lam * (c₀ * κ_min))) * Real.cos θ ^ 2) * q θ ^ 2) -
        2 * (E_sym * F / lam) ^ 2 ≤
        conjugatedGrazingTensorXRay3D lam
            (fun z => Real.cos (k * inner ℝ e₁ z) • H) (γ θ) (γ' θ) (τ θ) ^ 2 +
        conjugatedGrazingTensorXRay3D lam
            (fun z => Real.sin (k * inner ℝ e₁ z) • H) (γ θ) (γ' θ) (τ θ) ^ 2 := by
    intro θ hθ
    obtain ⟨hτ_ge, hgeo, hγ0, hγ'0⟩ := hfam θ hθ
    exact curved_normal_op_sym2_pointwise_lower_3D hr₀ hr₀R hc₀ hC₀ hMDg₀_nn hLg_nn hLDg_nn
      hτ_min hk hlam_ge1 hconv₀ hg₀_symm hg₀_c hg₀_d hg₀_lo hg₀_hi hDg₀_bd hg₀_lip hDg₀_lip
      hx he₁ he₂ he12 hτ_ge hgeo hγ0 hγ'0
  -- Integrate `hpt` over `θ ∈ 0..2π` and apply `uv_full_sym2_symbol_elliptic_lower_3D`!
  have hqc : Continuous q :=
    ((continuous_const.mul (Real.continuous_cos.pow 2)).add
      ((continuous_const.mul Real.continuous_cos).mul Real.continuous_sin)).add
      (continuous_const.mul (Real.continuous_sin.pow 2))
  have hmain_c : Continuous (fun θ : ℝ =>
      (π / (C₀ ^ 2 * lam * K_hi)) *
        (Real.exp (-(k ^ 2 / (lam * (c₀ * κ_min))) * Real.cos θ ^ 2) * q θ ^ 2)) :=
    continuous_const.mul ((Real.continuous_exp.comp
      (continuous_const.mul (Real.continuous_cos.pow 2))).mul (hqc.pow 2))
  have hc_lhs : Continuous (fun θ : ℝ =>
      (π / (C₀ ^ 2 * lam * K_hi)) *
        (Real.exp (-(k ^ 2 / (lam * (c₀ * κ_min))) * Real.cos θ ^ 2) * q θ ^ 2) -
        2 * (E_sym * F / lam) ^ 2) := hmain_c.sub continuous_const
  have hmono := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
    (hc_lhs.intervalIntegrable (μ := volume) 0 (2 * π)) hint hpt
  rw [intervalIntegral.integral_sub
      (hmain_c.intervalIntegrable (μ := volume) 0 (2 * π))
      (intervalIntegrable_const (μ := volume) (c := 2 * (E_sym * F / lam) ^ 2)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hsym := uv_full_sym2_symbol_elliptic_lower_3D
    (by positivity : (0 : ℝ) ≤ k ^ 2 / (lam * (c₀ * κ_min))) h₁₁ h₁₂ h₂₂
  have huv_eq : (∫ θ in (0 : ℝ)..(2 * π),
      Real.exp (-(k ^ 2 / (lam * (c₀ * κ_min))) * Real.cos θ ^ 2) * q θ ^ 2) =
      uvSym2Symbol3D (k ^ 2 / (lam * (c₀ * κ_min))) h₁₁ h₁₂ h₂₂ := rfl
  rw [huv_eq] at hmono
  have hmain_int : (π / (100000 * Real.exp 1 * C₀ ^ 2 * lam * K_hi)) /
        (1 + k ^ 2 / (lam * (c₀ * κ_min))) ^ (5 / 2 : ℝ) * (h₁₁ ^ 2 + 2 * h₁₂ ^ 2 + h₂₂ ^ 2) ≤
      (π / (C₀ ^ 2 * lam * K_hi)) * uvSym2Symbol3D (k ^ 2 / (lam * (c₀ * κ_min))) h₁₁ h₁₂ h₂₂ := by
    have hm := mul_le_mul_of_nonneg_left hsym (by positivity : (0 : ℝ) ≤ π / (C₀ ^ 2 * lam * K_hi))
    have hrew : π / (C₀ ^ 2 * lam * K_hi) *
          ((1 / (100000 * Real.exp 1)) / (1 + k ^ 2 / (lam * (c₀ * κ_min))) ^ (5 / 2 : ℝ) *
            (h₁₁ ^ 2 + 2 * h₁₂ ^ 2 + h₂₂ ^ 2)) =
        (π / (100000 * Real.exp 1 * C₀ ^ 2 * lam * K_hi)) /
          (1 + k ^ 2 / (lam * (c₀ * κ_min))) ^ (5 / 2 : ℝ) *
            (h₁₁ ^ 2 + 2 * h₁₂ ^ 2 + h₂₂ ^ 2) := by
      have hrp : (0 : ℝ) < (1 + k ^ 2 / (lam * (c₀ * κ_min))) ^ (5 / 2 : ℝ) :=
        Real.rpow_pos_of_pos (by positivity) _
      field_simp [Real.exp_ne_zero, hC₀.ne', hlam_pos.ne', hK_hi_pos.ne', hrp.ne']
    linarith only [hm, hrew]
  -- Show `4π * E_sym² * F² / lam² ≤ half of main_int` using `(1 + a)^(5/2) ≤ 2^(5/2) ≤ 8`!
  have herr_small : (2 * π - 0) * (2 * (E_sym * F / lam) ^ 2) ≤
      (π / (200000 * Real.exp 1 * C₀ ^ 2 * lam * K_hi)) /
        (1 + k ^ 2 / (lam * (c₀ * κ_min))) ^ (5 / 2 : ℝ) * (h₁₁ ^ 2 + 2 * h₁₂ ^ 2 + h₂₂ ^ 2) := by
    have ha_le1 : k ^ 2 / (lam * (c₀ * κ_min)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h1 := mul_le_mul_of_nonneg_right hlam_freq (by positivity : (0 : ℝ) ≤ c₀ * κ_min)
      have h2 : k ^ 2 / (c₀ * κ_min) * (c₀ * κ_min) = k ^ 2 := by
        field_simp [hc₀.ne', hκ_min_pos.ne']
      linarith
    have hrpow_le8 : (1 + k ^ 2 / (lam * (c₀ * κ_min))) ^ (5 / 2 : ℝ) ≤ 8 := by
      have h1 : (1 + k ^ 2 / (lam * (c₀ * κ_min))) ^ (5 / 2 : ℝ) ≤ (2 : ℝ) ^ (5 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      have h2 : (2 : ℝ) ^ (5 / 2 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have h3 : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
      linarith
    have h1 : 4 * π * E_sym ^ 2 / lam ^ 2 ≤
        (π / (200000 * Real.exp 1 * C₀ ^ 2 * lam * K_hi)) / 8 := by
      rw [div_div,
        show 200000 * Real.exp 1 * C₀ ^ 2 * lam * K_hi * 8 =
          1600000 * Real.exp 1 * C₀ ^ 2 * lam * K_hi by ring,
        div_le_div_iff₀ (sq_pos_of_pos hlam_pos) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hlam_err (by positivity : (0 : ℝ) ≤ π * lam)
      linarith [show 6400000 * Real.exp 1 * C₀ ^ 2 * K_hi * E_sym ^ 2 * (π * lam) =
          4 * π * E_sym ^ 2 * (1600000 * Real.exp 1 * C₀ ^ 2 * lam * K_hi) by ring,
        show lam * (π * lam) = π * lam ^ 2 by ring]
    have h2 : (π / (200000 * Real.exp 1 * C₀ ^ 2 * lam * K_hi)) / 8 ≤
        (π / (200000 * Real.exp 1 * C₀ ^ 2 * lam * K_hi)) /
          (1 + k ^ 2 / (lam * (c₀ * κ_min))) ^ (5 / 2 : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (by positivity) _) hrpow_le8
    have h3 := mul_le_mul_of_nonneg_right (h1.trans h2)
      (by positivity : (0 : ℝ) ≤ h₁₁ ^ 2 + 2 * h₁₂ ^ 2 + h₂₂ ^ 2)
    have hrew : (2 * π - 0) * (2 * (E_sym * F / lam) ^ 2) =
        4 * π * E_sym ^ 2 / lam ^ 2 * (h₁₁ ^ 2 + 2 * h₁₂ ^ 2 + h₂₂ ^ 2) := by
      rw [div_pow, mul_pow, hF_sq]; ring
    rw [hrew]; exact h3
  have hcoer_final : (π / (200000 * Real.exp 1 * C₀ ^ 2 * lam * K_hi)) /
        (1 + k ^ 2 / (lam * (c₀ * κ_min))) ^ (5 / 2 : ℝ) * (h₁₁ ^ 2 + 2 * h₁₂ ^ 2 + h₂₂ ^ 2) ≤
      ∫ θ in (0 : ℝ)..(2 * π),
        (conjugatedGrazingTensorXRay3D lam
            (fun z => Real.cos (k * inner ℝ e₁ z) • H) (γ θ) (γ' θ) (τ θ) ^ 2 +
         conjugatedGrazingTensorXRay3D lam
            (fun z => Real.sin (k * inner ℝ e₁ z) • H) (γ θ) (γ' θ) (τ θ) ^ 2) := by
    have hhalf : (π / (100000 * Real.exp 1 * C₀ ^ 2 * lam * K_hi)) /
          (1 + k ^ 2 / (lam * (c₀ * κ_min))) ^ (5 / 2 : ℝ) * (h₁₁ ^ 2 + 2 * h₁₂ ^ 2 + h₂₂ ^ 2) -
        (π / (200000 * Real.exp 1 * C₀ ^ 2 * lam * K_hi)) /
          (1 + k ^ 2 / (lam * (c₀ * κ_min))) ^ (5 / 2 : ℝ) * (h₁₁ ^ 2 + 2 * h₁₂ ^ 2 + h₂₂ ^ 2) =
        (π / (200000 * Real.exp 1 * C₀ ^ 2 * lam * K_hi)) /
          (1 + k ^ 2 / (lam * (c₀ * κ_min))) ^ (5 / 2 : ℝ) *
          (h₁₁ ^ 2 + 2 * h₁₂ ^ 2 + h₂₂ ^ 2) := by
      have hrp : (0 : ℝ) < (1 + k ^ 2 / (lam * (c₀ * κ_min))) ^ (5 / 2 : ℝ) :=
        Real.rpow_pos_of_pos (by positivity) _
      field_simp [Real.exp_ne_zero, hC₀.ne', hlam_pos.ne', hK_hi_pos.ne', hrp.ne']; ring
    linarith only [hmono, hmain_int, herr_small, hhalf]
  refine ⟨hcoer_final, fun hnp => ?_⟩
  have hpos_coef : 0 < (π / (200000 * Real.exp 1 * C₀ ^ 2 * lam * K_hi)) /
      (1 + k ^ 2 / (lam * (c₀ * κ_min))) ^ (5 / 2 : ℝ) :=
    div_pos (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
  have hsum_le0 : h₁₁ ^ 2 + 2 * h₁₂ ^ 2 + h₂₂ ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right (hcoer_final.trans hnp) hpos_coef
  refine ⟨sq_eq_zero_iff.1
      (by linarith only [hsum_le0, sq_nonneg h₁₁, sq_nonneg h₁₂, sq_nonneg h₂₂]),
    sq_eq_zero_iff.1
      (by linarith only [hsum_le0, sq_nonneg h₁₁, sq_nonneg h₁₂, sq_nonneg h₂₂]),
    sq_eq_zero_iff.1
      (by linarith only [hsum_le0, sq_nonneg h₁₁, sq_nonneg h₁₂, sq_nonneg h₂₂])⟩

/-! ## Section 4: Concrete Non-Radial Curved-Metric Normal-Operator Quantization Witness -/

/-- **Concrete Non-Radial Off-Diagonal Curved 3D Normal-Operator Quantization Witness:**
instantiates `curved_normal_op_sym2_quantization_3D` directly on
`g₀ = nonRadialAnisoCurvedMetric3D ε` (`|ε| ≤ 1 / 10`) on `outerShell3D (1 / 2) 1`
(`c₀ = 1/2, C₀ = 2, M_Dg₀ = 1/4, L_g = 1/4, L_Dg = 1/20,
κ_min = 1/8, K_hi = 7/2`): for EVERY tangential frequency `k ≥ 0` (NO bandlimit!), there exists an
explicit Carleman threshold `lam₀ > 0` (independent of `(h₁₁, h₁₂, h₂₂)`!) such that for EVERY
`lam ≥ lam₀`, the **TRUE CURVED-METRIC CONJUGATED 2-TENSOR NORMAL OPERATOR** satisfies an explicit
strictly positive coercive lower bound across all 3 tangential symmetric 2-tensor components and
vanishes ONLY when **`h₁₁ = 0 ∧ h₁₂ = 0 ∧ h₂₂ = 0`**! -/
theorem nonRadialAnisoCurvedMetric3D_normal_op_quantization_witness_3D
    {ε k : ℝ} (hε : |ε| ≤ 1 / 10) (hk : 0 ≤ k) :
    let g₀ := nonRadialAnisoCurvedMetric3D ε
    let Dg₀ := nonRadialAnisoCurvedMetric3DDeriv ε
    ∃ lam₀ > 0, ∀ (lam h₁₁ h₁₂ h₂₂ : ℝ) (x e₁ e₂ : EuclideanSpace ℝ (Fin 3))
      (τ : ℝ → ℝ) (γ γ' γ'' : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)),
      lam₀ ≤ lam →
      x ∈ outerShell3D (1 / 2) 1 → ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
      (∀ θ ∈ Icc (0 : ℝ) (2 * π),
        (1 / 4 : ℝ) ≤ τ θ ∧
        IsNonRadialGrazingGeodesic3D g₀ Dg₀ (γ θ) (γ' θ) (γ'' θ) (1 / 2) 1 (τ θ) ∧
        γ θ 0 = x ∧
        let v : EuclideanSpace ℝ (Fin 3) := Real.cos θ • e₁ + Real.sin θ • e₂
        γ' θ 0 = (1 / √(g₀ x v v)) • v) →
      let H := tangentialSym2Mode3D e₁ e₂ h₁₁ h₁₂ h₂₂
      let N : ℝ := ∫ θ in (0 : ℝ)..(2 * π),
        (conjugatedGrazingTensorXRay3D lam
            (fun z => Real.cos (k * inner ℝ e₁ z) • H) (γ θ) (γ' θ) (τ θ) ^ 2 +
         conjugatedGrazingTensorXRay3D lam
            (fun z => Real.sin (k * inner ℝ e₁ z) • H) (γ θ) (γ' θ) (τ θ) ^ 2)
      IntervalIntegrable (fun θ =>
        conjugatedGrazingTensorXRay3D lam
            (fun z => Real.cos (k * inner ℝ e₁ z) • H) (γ θ) (γ' θ) (τ θ) ^ 2 +
        conjugatedGrazingTensorXRay3D lam
            (fun z => Real.sin (k * inner ℝ e₁ z) • H) (γ θ) (γ' θ) (τ θ) ^ 2)
        volume 0 (2 * π) →
      ((π / (2800000 * Real.exp 1 * lam)) /
          (1 + 16 * k ^ 2 / lam) ^ (5 / 2 : ℝ) * (h₁₁ ^ 2 + 2 * h₁₂ ^ 2 + h₂₂ ^ 2) ≤ N) ∧
      (N ≤ 0 → h₁₁ = 0 ∧ h₁₂ = 0 ∧ h₂₂ = 0) := by
  dsimp only
  obtain ⟨hs0, hc0, hd0, hlo0, hhi0, hDg0, hconv0, -, -⟩ :=
    quadIndex_nonradial_aniso_convex_foliation_witness_3D hε
  obtain ⟨hLg0, hLDg0⟩ := nonRadialAnisoCurvedMetric3D_lipschitz_bounds_3D hε
  obtain ⟨lam₀, hlam₀_pos, hmain⟩ := curved_normal_op_sym2_quantization_3D
    (r₀ := 1 / 2) (R := 1) (c₀ := 1 / 2) (C₀ := 2) (M_Dg₀ := 1 / 4)
    (L_g := 1 / 4) (L_Dg := 1 / 20) (τ_min := 1 / 4) (k := k)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hk hconv0 hs0 hc0 hd0 hlo0 hhi0 hDg0 hLg0 hLDg0
  refine ⟨lam₀, hlam₀_pos,
    fun lam h₁₁ h₁₂ h₂₂ x e₁ e₂ τ γ γ' γ'' hlam hx he₁ he₂ he12 hfam hint => ?_⟩
  obtain ⟨hcoer, hzero⟩ := hmain lam h₁₁ h₁₂ h₂₂ x e₁ e₂ τ γ γ' γ'' hlam hx he₁ he₂ he12 hfam hint
  have hnorm1 : (π / (200000 * Real.exp 1 * (2 : ℝ) ^ 2 * lam *
      ((1 + 3 / (2 * (1 / 2 : ℝ)) * (1 / 4) * 1) / (1 / 2 : ℝ)))) =
      π / (2800000 * Real.exp 1 * lam) := by ring
  have hnorm2 : (1 + k ^ 2 / (lam * ((1 / 2 : ℝ) *
      ((1 - 3 / (2 * (1 / 2 : ℝ)) * (1 / 4) * 1) / 2)))) =
      1 + 16 * k ^ 2 / lam := by ring
  rw [hnorm1, hnorm2] at hcoer
  exact ⟨hcoer, hzero⟩

end

end MathlibExt.Analysis.Scattering.NonRadialNormalKernelQuantization3D
