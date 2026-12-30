/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib

/-!
# Fixed-`λ` frozen scalar normal operator: `H^{-1/2}` ellipticity in 3D (BR-9a)

Uhlmann–Vasy (Invent. Math. 205 (2016) 83–120, arXiv 1210.2084) prove local injectivity of
the geodesic X-ray transform near a strictly convex boundary point by showing that the
exponentially conjugated, localized normal operator is elliptic of order `-1`. This file proves
the frozen-coefficient (translation-invariant, Euclidean) stage of that argument at ONE fixed
`λ`, with no pseudodifferential calculus, by Plancherel.

The frozen operator is the front-face kernel of UV §3, Lemma 3.5, for `n = 3`, Gaussian cut-off
`χ = e^{-s²/(2ν)}` with `ν = α/z = 1/2`, and ISOTROPIC `α`, with `λ = α²`. It integrates over the
lines `z + t (cos θ, sin θ, s)` with the cut-off `e^{-s²}` in the normal slope `s` and the weight
`e^{-λ t²}` along the line. That weight is not the conjugation weight alone: it is what remains
after `e^{-zX}` cancels the curvature shift inside the Gaussian cut-off:
`N_λ f (z) = ∫_0^{2π} ∫_ℝ ∫_ℝ e^{-s²} e^{-λ t²} f (z + t (cos θ, sin θ, s)) dt ds dθ`.

* `integral_weight_phase`: its Fourier multiplier is the closed form `frozenSymbol λ ξ`.
* `frozenSymbol_lower`: `2π / (e √(λ + π² ‖ξ‖²)) ≤ σ_λ(ξ)` for EVERY `ξ ∈ ℝ³`.
* `frozen_quadratic_form_eq`: `⟨f, N_λ f⟩ = ∫ σ_λ(ξ) ‖𝓕 f ξ‖² dξ` for Schwartz `f`.
* `frozen_normal_op_elliptic` (headline): `⟨f, N_λ f⟩` is real and
  `(2π/e) ∫ ‖𝓕 f ξ‖² / √(λ + π² ‖ξ‖²) ≤ ⟨f, N_λ f⟩`.
* `frozen_normal_op_Hminushalf`: the same with weight `(λ² + ‖2πξ‖²)^{-1/2}` for `λ ≥ 1`.
* `frozen_normal_op_injective`: `⟨f, N_λ f⟩ ≤ 0` forces `f = 0`.

Mathlib's convention `𝓕 f ξ = ∫ e^{-2πi⟪x,ξ⟫} f x dx` is used, so `‖2πξ‖` is the physical
frequency.

## Scope

This is a MODEL operator: flat metric, straight lines, frozen quadratic weight, Gaussian (not
compactly supported) cut-off in `s`, and ISOTROPIC `α` only. UV's `α(y, Ŷ)` is a general
quadratic form in `Ŷ`; a linear change of `Y` does not reduce it to this case, because
`|Y|^{-2}` is not invariant. The compact cut-off step (UV Lemma 3.6) is not taken here.
Comparing the true curved, conjugated UV operator with this model
(the Schur/commutator step, BR-9b) and the layer-stripping use (BR-9c) are not here. The angular
bound `angular_gaussian_lower` is the same kind of estimate as `uv_scalar_symbol_elliptic_lower_3D`
in the NC-8 development (atlas-lean #1521), proved here independently with constant `2/e`; #1521
states symbol inequalities only and has no operator or Plancherel step.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D

open MeasureTheory Real intervalIntegral
open scoped FourierTransform SchwartzMap ComplexConjugate

/-! ## Part 1: the angular integral -/

/-- On `[0, 2π]`, the angular Gaussian `∫ exp (-a cos² θ)` is at least `2 / (e √(1 + a))`. -/
theorem angular_gaussian_lower {a : ℝ} (ha : 0 ≤ a) :
    2 / (Real.exp 1 * √(1 + a)) ≤ ∫ θ in (0 : ℝ)..(2 * π), Real.exp (-a * Real.cos θ ^ 2) := by
  set δ : ℝ := 1 / √(1 + a) with hδ
  have hs : 0 < √(1 + a) := Real.sqrt_pos.2 (by linarith)
  have hs1 : 1 ≤ √(1 + a) := Real.one_le_sqrt.mpr (by linarith)
  have hδpos : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one hs]; exact hs1
  have hδsq : δ ^ 2 = 1 / (1 + a) := by
    rw [hδ, div_pow, Real.sq_sqrt (by linarith)]; simp
  have hpi : (3 : ℝ) < π := Real.pi_gt_three
  have hf_c : Continuous fun θ : ℝ => Real.exp (-a * Real.cos θ ^ 2) := by fun_prop
  have hlow : ∀ θ ∈ Set.Icc (π / 2 - δ) (π / 2 + δ),
      Real.exp (-1) ≤ Real.exp (-a * Real.cos θ ^ 2) := by
    intro θ hθ
    apply Real.exp_le_exp.2
    have hc : |Real.cos θ| ≤ |θ - π / 2| := by
      have : Real.cos θ = Real.sin (π / 2 - θ) := by rw [Real.sin_pi_div_two_sub]
      rw [this, abs_sub_comm]; exact Real.abs_sin_le_abs
    have hab : |θ - π / 2| ≤ δ := abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have h2 : Real.cos θ ^ 2 ≤ δ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hc.trans hab) 2
    have h3 : a * Real.cos θ ^ 2 ≤ 1 := by
      calc a * Real.cos θ ^ 2 ≤ a * δ ^ 2 := mul_le_mul_of_nonneg_left h2 ha
        _ = a / (1 + a) := by rw [hδsq]; ring
        _ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith
  have hsub : (∫ θ in (π / 2 - δ)..(π / 2 + δ), Real.exp (-a * Real.cos θ ^ 2)) ≤
      ∫ θ in (0 : ℝ)..(2 * π), Real.exp (-a * Real.cos θ ^ 2) := by
    have hi1 := hf_c.intervalIntegrable (μ := volume) 0 (π / 2 - δ)
    have hi2 := hf_c.intervalIntegrable (μ := volume) (π / 2 - δ) (π / 2 + δ)
    have hi3 := hf_c.intervalIntegrable (μ := volume) (π / 2 + δ) (2 * π)
    rw [← integral_add_adjacent_intervals hi1 (hi2.trans hi3),
      ← integral_add_adjacent_intervals hi2 hi3]
    have h1 : 0 ≤ ∫ θ in (0 : ℝ)..(π / 2 - δ), Real.exp (-a * Real.cos θ ^ 2) :=
      integral_nonneg (by linarith) fun θ _ => (Real.exp_pos _).le
    have h3 : 0 ≤ ∫ θ in (π / 2 + δ)..(2 * π), Real.exp (-a * Real.cos θ ^ 2) :=
      integral_nonneg (by linarith) fun θ _ => (Real.exp_pos _).le
    linarith
  have hmain : (π / 2 + δ - (π / 2 - δ)) * Real.exp (-1) ≤
      ∫ θ in (π / 2 - δ)..(π / 2 + δ), Real.exp (-a * Real.cos θ ^ 2) := by
    have := integral_mono_on (a := π / 2 - δ) (b := π / 2 + δ) (by linarith)
      (f := fun _ => Real.exp (-1)) (g := fun θ => Real.exp (-a * Real.cos θ ^ 2))
      intervalIntegrable_const (hf_c.intervalIntegrable (μ := volume) _ _) hlow
    simpa using this
  have heq : 2 / (Real.exp 1 * √(1 + a)) = (π / 2 + δ - (π / 2 - δ)) * Real.exp (-1) := by
    rw [hδ, Real.exp_neg]; field_simp; ring
  linarith

/-- Rotated form: for every `(x, y)`,
`∫_0^{2π} exp (-B (x cos θ + y sin θ)²) ≥ 2 / (e √(1 + B (x² + y²)))`. -/
theorem angular_gaussian_rotated_lower {B : ℝ} (hB : 0 ≤ B) (x y : ℝ) :
    2 / (Real.exp 1 * √(1 + B * (x ^ 2 + y ^ 2))) ≤
      ∫ θ in (0 : ℝ)..(2 * π), Real.exp (-B * (x * Real.cos θ + y * Real.sin θ) ^ 2) := by
  set z : ℂ := ⟨x, y⟩ with hz
  set r : ℝ := ‖z‖
  set φ : ℝ := Complex.arg z
  have hr2 : r ^ 2 = x ^ 2 + y ^ 2 := by
    simp only [r, Complex.sq_norm, Complex.normSq_apply, hz]; ring
  have hrot : ∀ θ : ℝ, x * Real.cos θ + y * Real.sin θ = r * Real.cos (θ - φ) := by
    intro θ
    by_cases h0 : z = 0
    · have hx : x = 0 := by simpa [hz] using congrArg Complex.re h0
      have hy : y = 0 := by simpa [hz] using congrArg Complex.im h0
      simp [r, h0, hx, hy]
    · have hr0 : r ≠ 0 := norm_ne_zero_iff.2 h0
      have hc : Real.cos φ = x / r := by simpa [hz] using Complex.cos_arg h0
      have hs : Real.sin φ = y / r := by simpa [hz] using Complex.sin_arg z
      rw [Real.cos_sub, hc, hs]; field_simp
  have hfun : (fun θ : ℝ => Real.exp (-B * (x * Real.cos θ + y * Real.sin θ) ^ 2)) =
      fun θ => (fun u : ℝ => Real.exp (-(B * r ^ 2) * Real.cos u ^ 2)) (θ - φ) := by
    funext θ; rw [hrot θ]; ring_nf
  have hper :
      Function.Periodic (fun u : ℝ => Real.exp (-(B * r ^ 2) * Real.cos u ^ 2)) (2 * π) := by
    intro u; simp [Real.cos_add_two_pi]
  rw [hfun, intervalIntegral.integral_comp_sub_right
    (fun u : ℝ => Real.exp (-(B * r ^ 2) * Real.cos u ^ 2)) φ]
  have hshift := hper.intervalIntegral_add_eq (-φ) 0
  rw [show (0 : ℝ) - φ = -φ by ring, show 2 * π - φ = -φ + 2 * π by ring, hshift, zero_add]
  have := angular_gaussian_lower (a := B * r ^ 2) (by positivity)
  rw [hr2] at this ⊢; exact this

/-! ## Part 2: Gaussian integrals in the line parameter `t` and the normal slope `s` -/

/-- The `t`-integral: `∫ exp (-λ t²) e^{2π i t b} dt = √(π/λ) exp (-π² b² / λ)`. -/
theorem gaussian_t_integral {lam : ℝ} (hlam : 0 < lam) (b : ℝ) :
    ∫ t : ℝ, ((Real.exp (-lam * t ^ 2) : ℝ) : ℂ) * Complex.exp (2 * π * Complex.I * (t * b)) =
      ((√(π / lam) * Real.exp (-π ^ 2 * b ^ 2 / lam) : ℝ) : ℂ) := by
  have h := fourierIntegral_gaussian (b := (lam : ℂ)) (by simpa using hlam) ((2 * π * b : ℝ) : ℂ)
  have hcp : ((π : ℂ) / (lam : ℂ)) ^ (1 / 2 : ℂ) = ((√(π / lam) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]; push_cast; ring_nf
  calc ∫ t : ℝ, ((Real.exp (-lam * t ^ 2) : ℝ) : ℂ) * Complex.exp (2 * π * Complex.I * (t * b))
      = ∫ t : ℝ, Complex.exp (Complex.I * ((2 * π * b : ℝ) : ℂ) * t) *
          Complex.exp (-(lam : ℂ) * t ^ 2) := by
        congr 1; funext t; rw [mul_comm]; push_cast; congr 1; ring_nf
    _ = ((π : ℂ) / (lam : ℂ)) ^ (1 / 2 : ℂ) *
          Complex.exp (-((2 * π * b : ℝ) : ℂ) ^ 2 / (4 * (lam : ℂ))) := h
    _ = _ := by
        rw [hcp]; push_cast; congr 1; congr 1; field_simp; ring

/-- The `s`-integral:
`∫ exp (-s²) exp (-π² (a + s c)² / λ) ds = √(πλ/(λ+π²c²)) exp (-π² a²/(λ+π²c²))`. -/
theorem gaussian_s_integral {lam : ℝ} (hlam : 0 < lam) (a c : ℝ) :
    ∫ s : ℝ, Real.exp (-s ^ 2) * Real.exp (-π ^ 2 * (a + s * c) ^ 2 / lam) =
      √(π * lam / (lam + π ^ 2 * c ^ 2)) * Real.exp (-π ^ 2 * a ^ 2 / (lam + π ^ 2 * c ^ 2)) := by
  set D : ℝ := lam + π ^ 2 * c ^ 2 with hD
  have hDpos : 0 < D := by positivity
  set p : ℝ := D / lam with hp
  have hppos : 0 < p := by positivity
  set q : ℝ := π ^ 2 * a * c / D with hq
  have hpt : ∀ s : ℝ, Real.exp (-s ^ 2) * Real.exp (-π ^ 2 * (a + s * c) ^ 2 / lam) =
      Real.exp (-π ^ 2 * a ^ 2 / D) * Real.exp (-p * (s + q) ^ 2) := by
    intro s
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    rw [hp, hq, hD]; field_simp; ring
  simp_rw [hpt]
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add_right_eq_self (fun s : ℝ => Real.exp (-p * s ^ 2)) q,
    integral_gaussian, mul_comm]
  congr 2
  rw [hp]; field_simp

/-! ## Part 3: the frozen symbol and its ellipticity for every `ξ ∈ ℝ³` -/

/-- Euclidean 3-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Direction of the frozen line with horizontal angle `θ` and normal slope `s`:
`(cos θ, sin θ, s)`. -/
def lineDir (θ s : ℝ) : E3 := !₂[Real.cos θ, Real.sin θ, s]

theorem inner_lineDir (θ s : ℝ) (ξ : E3) :
    inner ℝ (lineDir θ s) ξ = (ξ 0 * Real.cos θ + ξ 1 * Real.sin θ) + s * ξ 2 := by
  simp [lineDir, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem norm_sq_E3 (ξ : E3) : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

/-- Closed-form Fourier multiplier of the frozen operator at fixed `λ`:
`σ_λ(ξ) = π/√(λ+π²ξ₃²) ∫_0^{2π} exp (-π² (ξ₁ cos θ + ξ₂ sin θ)² / (λ+π²ξ₃²)) dθ`. -/
def frozenSymbol (lam : ℝ) (ξ : E3) : ℝ :=
  π / √(lam + π ^ 2 * ξ 2 ^ 2) *
    ∫ θ in (0 : ℝ)..(2 * π),
      Real.exp (-(π ^ 2 / (lam + π ^ 2 * ξ 2 ^ 2)) * (ξ 0 * Real.cos θ + ξ 1 * Real.sin θ) ^ 2)

/-- **Ellipticity of order `-1`, uniform over all of `ℝ³`:**
`2π / (e √(λ + π² ‖ξ‖²)) ≤ σ_λ(ξ)` for every `ξ`, at any fixed `λ > 0`. -/
theorem frozenSymbol_lower {lam : ℝ} (hlam : 0 < lam) (ξ : E3) :
    2 * π / (Real.exp 1 * √(lam + π ^ 2 * ‖ξ‖ ^ 2)) ≤ frozenSymbol lam ξ := by
  set D : ℝ := lam + π ^ 2 * ξ 2 ^ 2 with hD
  have hDpos : 0 < D := by positivity
  have hB : 0 ≤ π ^ 2 / D := by positivity
  have hang := angular_gaussian_rotated_lower hB (ξ 0) (ξ 1)
  have hsq : √D * √(1 + π ^ 2 / D * (ξ 0 ^ 2 + ξ 1 ^ 2)) = √(lam + π ^ 2 * ‖ξ‖ ^ 2) := by
    rw [← Real.sqrt_mul hDpos.le, norm_sq_E3]; congr 1; rw [hD]; field_simp; ring
  have hpos : 0 < π / √D := by positivity
  unfold frozenSymbol
  rw [← hD]
  calc 2 * π / (Real.exp 1 * √(lam + π ^ 2 * ‖ξ‖ ^ 2))
      = π / √D * (2 / (Real.exp 1 * √(1 + π ^ 2 / D * (ξ 0 ^ 2 + ξ 1 ^ 2)))) := by
        rw [← hsq]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hang hpos.le

/-! ## Part 4: the line family and its parameter integral -/

/-- Measure on the line parameters `(θ, s, t)`: `θ ∈ (0, 2π]`, slope `s ∈ ℝ`, arclength `t ∈ ℝ`. -/
def paramMeasure : Measure (ℝ × ℝ × ℝ) :=
  (volume.restrict (Set.Ioc (0 : ℝ) (2 * π))).prod volume

instance : SigmaFinite paramMeasure := by unfold paramMeasure; infer_instance

/-- Frozen weight: UV's Gaussian cut-off `exp (-s²)` in the normal slope times the frozen
conjugation weight `exp (-λ t²)` along the line. -/
def lineWeight (lam : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  Real.exp (-p.2.1 ^ 2) * Real.exp (-lam * p.2.2 ^ 2)

theorem lineWeight_nonneg (lam : ℝ) (p : ℝ × ℝ × ℝ) : 0 ≤ lineWeight lam p := by
  unfold lineWeight; positivity

theorem continuous_lineWeight (lam : ℝ) : Continuous (lineWeight lam) := by
  unfold lineWeight; fun_prop

theorem integrable_lineWeight {lam : ℝ} (hlam : 0 < lam) :
    Integrable (lineWeight lam) paramMeasure := by
  have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.Ioc (0 : ℝ) (2 * π))) :=
    integrable_const _
  have hs : Integrable (fun s : ℝ => Real.exp (-s ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
  have ht : Integrable (fun t : ℝ => Real.exp (-lam * t ^ 2)) := integrable_exp_neg_mul_sq hlam
  have h2 : Integrable (fun q : ℝ × ℝ => Real.exp (-q.1 ^ 2) * Real.exp (-lam * q.2 ^ 2))
      (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]; exact hs.mul_prod ht
  unfold paramMeasure
  refine (h1.mul_prod h2).congr (Filter.Eventually.of_forall fun p => ?_)
  simp only [lineWeight, one_mul]

/-- The phase of the line `(θ, s, t)` at frequency `ξ`. -/
def linePhase (ξ : E3) (p : ℝ × ℝ × ℝ) : ℂ :=
  Complex.exp (2 * π * Complex.I * (p.2.2 * inner ℝ (lineDir p.1 p.2.1) ξ))

theorem norm_linePhase (ξ : E3) (p : ℝ × ℝ × ℝ) : ‖linePhase ξ p‖ = 1 := by
  unfold linePhase
  rw [Complex.norm_exp]
  simp

theorem continuous_lineDir : Continuous fun q : ℝ × ℝ => lineDir q.1 q.2 := by
  unfold lineDir
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun i => ?_
  fin_cases i
  · simpa using (by fun_prop : Continuous fun q : ℝ × ℝ => Real.cos q.1)
  · simpa using (by fun_prop : Continuous fun q : ℝ × ℝ => Real.sin q.1)
  · simpa using (continuous_snd : Continuous fun q : ℝ × ℝ => q.2)

theorem continuous_linePhase (ξ : E3) : Continuous (linePhase ξ) := by
  unfold linePhase
  have : Continuous fun p : ℝ × ℝ × ℝ => inner ℝ (lineDir p.1 p.2.1) ξ :=
    (continuous_lineDir.comp (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => (p.1, p.2.1))).inner
      continuous_const
  fun_prop

theorem integrable_weight_phase {lam : ℝ} (hlam : 0 < lam) (ξ : E3) :
    Integrable (fun p => (lineWeight lam p : ℂ) * linePhase ξ p) paramMeasure := by
  refine (integrable_lineWeight hlam).mono' ?_ ?_
  · exact ((Complex.continuous_ofReal.comp (continuous_lineWeight lam)).mul
      (continuous_linePhase ξ)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun p => by
      rw [norm_mul, norm_linePhase, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (lineWeight_nonneg lam p)]

/-- **The parameter integral is the frozen symbol.** -/
theorem integral_weight_phase {lam : ℝ} (hlam : 0 < lam) (ξ : E3) :
    ∫ p, (lineWeight lam p : ℂ) * linePhase ξ p ∂paramMeasure = (frozenSymbol lam ξ : ℂ) := by
  set D : ℝ := lam + π ^ 2 * ξ 2 ^ 2 with hD
  have hDpos : 0 < D := by positivity
  -- innermost: for fixed θ, s
  have hinner : ∀ θ s : ℝ, ∫ t : ℝ, (lineWeight lam (θ, s, t) : ℂ) * linePhase ξ (θ, s, t) =
      ((Real.exp (-s ^ 2) * (√(π / lam) *
        Real.exp (-π ^ 2 * ((ξ 0 * Real.cos θ + ξ 1 * Real.sin θ) + s * ξ 2) ^ 2 / lam)) : ℝ)
          : ℂ) := by
    intro θ s
    have h := gaussian_t_integral hlam ((ξ 0 * Real.cos θ + ξ 1 * Real.sin θ) + s * ξ 2)
    simp only [lineWeight, linePhase, inner_lineDir]
    rw [Complex.ofReal_mul, ← h, ← MeasureTheory.integral_const_mul]
    congr 1; funext t; push_cast; ring
  have hmid : ∀ θ : ℝ, ∫ q : ℝ × ℝ, (lineWeight lam (θ, q) : ℂ) * linePhase ξ (θ, q) =
      ((π / √D * Real.exp (-(π ^ 2 / D) * (ξ 0 * Real.cos θ + ξ 1 * Real.sin θ) ^ 2) : ℝ) : ℂ) := by
    intro θ
    have hint : Integrable (fun q : ℝ × ℝ => (lineWeight lam (θ, q) : ℂ) * linePhase ξ (θ, q))
        (volume.prod volume) := by
      have hw : Integrable (fun q : ℝ × ℝ => lineWeight lam (θ, q)) (volume.prod volume) := by
        have hs : Integrable (fun s : ℝ => Real.exp (-s ^ 2)) := by
          simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
        exact hs.mul_prod (integrable_exp_neg_mul_sq hlam)
      refine hw.mono' ?_ ?_
      · exact ((Complex.continuous_ofReal.comp ((continuous_lineWeight lam).comp
          (Continuous.prodMk continuous_const continuous_id))).mul
          ((continuous_linePhase ξ).comp
          (Continuous.prodMk continuous_const continuous_id))).aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun q => by
          rw [norm_mul, norm_linePhase, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (lineWeight_nonneg lam _)]
    rw [Measure.volume_eq_prod, integral_prod _ hint]
    simp only [hinner]
    rw [integral_complex_ofReal]
    congr 1
    have hs := gaussian_s_integral hlam (ξ 0 * Real.cos θ + ξ 1 * Real.sin θ) (ξ 2)
    simp_rw [mul_left_comm (Real.exp (-_ ^ 2)) (√(π / lam))]
    rw [MeasureTheory.integral_const_mul, hs, ← hD]
    have hsq : √(π / lam) * √(π * lam / D) = π / √D := by
      rw [← Real.sqrt_mul (by positivity)]
      rw [show π / lam * (π * lam / D) = π ^ 2 / D by field_simp]
      rw [Real.sqrt_div (by positivity), Real.sqrt_sq Real.pi_pos.le]
    rw [← mul_assoc, hsq]; congr 2; ring
  unfold paramMeasure
  rw [integral_prod _ (integrable_weight_phase hlam ξ)]
  simp only [hmid]
  rw [integral_complex_ofReal, ← intervalIntegral.integral_of_le (by positivity),
    intervalIntegral.integral_const_mul]
  rfl

/-! ## Part 5: translation form of Plancherel for Schwartz functions -/

/-- `∫ conj (f z) f (z + w) dz = ∫ e^{2π i ⟪w, ξ⟫} ‖𝓕 f ξ‖² dξ` for a Schwartz `f` on `ℝ³`. -/
theorem shift_parseval (f : 𝓢(E3, ℂ)) (w : E3) :
    ∫ z, conj (f z) * f (z + w) =
      ∫ ξ, Complex.exp (2 * π * Complex.I * inner ℝ w ξ) * ((‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 : ℝ) : ℂ) := by
  set g : E3 → ℂ := fun ξ => Complex.exp (2 * π * Complex.I * inner ℝ w ξ) * 𝓕 (f : E3 → ℂ) ξ
    with hg_def
  have hF : Integrable (𝓕 (f : E3 → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]; exact (𝓕 f).integrable
  have hFc : Continuous (𝓕 (f : E3 → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]; exact (𝓕 f).continuous
  have hg : Integrable g := by
    refine hF.norm.mono' ?_ (Filter.Eventually.of_forall fun ξ => ?_)
    · exact (Continuous.mul (by fun_prop) hFc).aestronglyMeasurable
    · simp only [hg_def, norm_mul, Complex.norm_exp]
      simp
  have key := VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip (innerSL ℂ)
    Real.continuous_fourierChar (L := innerₗ E3) (μ := volume) (ν := volume)
    continuous_inner f.integrable hg
  have hinv : ∀ x : E3,
      VectorFourier.fourierIntegral 𝐞 volume (-(innerₗ E3).flip) g x = f (x + w) := by
    intro x
    have h1 : f (x + w) = 𝓕⁻ (𝓕 (f : E3 → ℂ)) (x + w) := by
      rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe,
        FourierTransform.fourierInv_fourier_eq]
    rw [h1, Real.fourierInv_eq]
    simp only [VectorFourier.fourierIntegral, hg_def]
    congr 1; funext ξ
    simp only [LinearMap.neg_apply, LinearMap.flip_apply, innerₗ_apply_apply, neg_neg,
      Circle.smul_def,
      Real.fourierChar_apply, smul_eq_mul, inner_add_right]
    rw [← mul_assoc, ← Complex.exp_add, real_inner_comm ξ x, real_inner_comm ξ w]
    congr 2; push_cast; ring
  have hfour : ∀ ξ : E3, VectorFourier.fourierIntegral 𝐞 volume (innerₗ E3) (f : E3 → ℂ) ξ =
      𝓕 (f : E3 → ℂ) ξ := fun ξ => rfl
  simp only [hinv, hfour, innerSL_apply_apply] at key
  rw [show (fun z => conj (f z) * f (z + w)) = fun z => inner ℂ (f z) (f (z + w)) by
    funext z; simp [mul_comm]]
  rw [← key]
  congr 1; funext ξ
  simp only [hg_def, RCLike.inner_apply]
  rw [Complex.ofReal_pow, ← Complex.mul_conj']
  ring

/-! ## Part 6: the frozen normal operator and its quadratic form -/

/-- **Frozen fixed-`λ` localized scalar normal operator** on `ℝ³`:
`N_λ f (z) = ∫_0^{2π} ∫_ℝ ∫_ℝ e^{-s²} e^{-λ t²} f (z + t (cos θ, sin θ, s)) dt ds dθ`. -/
def frozenNormalOp (lam : ℝ) (f : E3 → ℂ) (z : E3) : ℂ :=
  ∫ p, (lineWeight lam p : ℂ) * f (z + p.2.2 • lineDir p.1 p.2.1) ∂paramMeasure

theorem continuous_lineShift :
    Continuous fun q : E3 × (ℝ × ℝ × ℝ) => q.1 + q.2.2.2 • lineDir q.2.1 q.2.2.1 := by
  have hd : Continuous fun q : E3 × (ℝ × ℝ × ℝ) => lineDir q.2.1 q.2.2.1 :=
    continuous_lineDir.comp (by fun_prop : Continuous fun q : E3 × (ℝ × ℝ × ℝ) => (q.2.1, q.2.2.1))
  fun_prop

theorem integrable_norm_sq_fourier (f : 𝓢(E3, ℂ)) :
    Integrable fun ξ => ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 := by
  obtain ⟨C', hC'⟩ : ∃ C', ∀ x, ‖𝓕 f x‖ ≤ C' :=
    ⟨‖(𝓕 f).toBoundedContinuousFunction‖, fun x => by
      simpa using (𝓕 f).toBoundedContinuousFunction.norm_coe_le_norm x⟩
  have hFi : Integrable (𝓕 (f : E3 → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]; exact (𝓕 f).integrable
  have hFc : Continuous (𝓕 (f : E3 → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]; exact (𝓕 f).continuous
  refine (hFi.norm.mul_const C').mono' (by fun_prop) (Filter.Eventually.of_forall fun ξ => ?_)
  have h := hC' ξ
  rw [SchwartzMap.fourier_coe] at h
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), sq]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

theorem integrable_weight_phase_fourier {lam : ℝ} (hlam : 0 < lam) (f : 𝓢(E3, ℂ)) :
    Integrable (fun q : (ℝ × ℝ × ℝ) × E3 =>
      (lineWeight lam q.1 : ℂ) * (linePhase q.2 q.1 * ((‖𝓕 (f : E3 → ℂ) q.2‖ ^ 2 : ℝ) : ℂ)))
      (paramMeasure.prod volume) := by
  have hw := integrable_lineWeight hlam
  have hFsq := integrable_norm_sq_fourier f
  refine (hw.mul_prod hFsq).mono' ?_ ?_
  · refine Continuous.aestronglyMeasurable ?_
    have hFc : Continuous (𝓕 (f : E3 → ℂ)) := by
      rw [← SchwartzMap.fourier_coe]; exact (𝓕 f).continuous
    have hph : Continuous fun q : (ℝ × ℝ × ℝ) × E3 => linePhase q.2 q.1 := by
      unfold linePhase
      have : Continuous fun q : (ℝ × ℝ × ℝ) × E3 => inner ℝ (lineDir q.1.1 q.1.2.1) q.2 :=
        (continuous_lineDir.comp (by fun_prop :
          Continuous fun q : (ℝ × ℝ × ℝ) × E3 => (q.1.1, q.1.2.1))).inner continuous_snd
      fun_prop
    have hw' : Continuous fun q : (ℝ × ℝ × ℝ) × E3 => lineWeight lam q.1 :=
      (continuous_lineWeight lam).comp continuous_fst
    have hF' : Continuous fun q : (ℝ × ℝ × ℝ) × E3 => 𝓕 (f : E3 → ℂ) q.2 :=
      hFc.comp continuous_snd
    fun_prop
  · refine Filter.Eventually.of_forall fun q => ?_
    rw [norm_mul, norm_mul, norm_linePhase, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (lineWeight_nonneg lam _),
      abs_of_nonneg (by positivity)]
    ring_nf; rfl

/-- **Plancherel form of the frozen operator:** `⟨f, N_λ f⟩ = ∫ σ_λ(ξ) ‖𝓕 f ξ‖² dξ`. -/
theorem frozen_quadratic_form_eq {lam : ℝ} (hlam : 0 < lam) (f : 𝓢(E3, ℂ)) :
    ∫ z, conj (f z) * frozenNormalOp lam f z =
      ((∫ ξ, frozenSymbol lam ξ * ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, ‖f x‖ ≤ C :=
    ⟨‖f.toBoundedContinuousFunction‖, fun x => by
      simpa using f.toBoundedContinuousFunction.norm_coe_le_norm x⟩
  have hw := integrable_lineWeight hlam
  -- first swap: `z` and the line parameters
  have hint1 : Integrable (fun q : E3 × (ℝ × ℝ × ℝ) =>
      (lineWeight lam q.2 : ℂ) * (conj (f q.1) * f (q.1 + q.2.2.2 • lineDir q.2.1 q.2.2.1)))
      (volume.prod paramMeasure) := by
    refine ((f.integrable.norm.mul_const C).mul_prod hw).mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      have : Continuous fun q : E3 × (ℝ × ℝ × ℝ) => f (q.1 + q.2.2.2 • lineDir q.2.1 q.2.2.1) :=
        f.continuous.comp continuous_lineShift
      have hw' : Continuous fun q : E3 × (ℝ × ℝ × ℝ) => lineWeight lam q.2 :=
        (continuous_lineWeight lam).comp continuous_snd
      have hf' : Continuous fun q : E3 × (ℝ × ℝ × ℝ) => f q.1 := f.continuous.comp continuous_fst
      exact (Complex.continuous_ofReal.comp hw').mul ((Complex.continuous_conj.comp hf').mul this)
    · refine Filter.Eventually.of_forall fun q => ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (lineWeight_nonneg lam _), RCLike.norm_conj]
      have h1 := hC (q.1 + q.2.2.2 • lineDir q.2.1 q.2.2.1)
      have h2 := norm_nonneg (f q.1)
      have h3 := lineWeight_nonneg lam q.2
      calc lineWeight lam q.2 * (‖f q.1‖ * ‖f (q.1 + q.2.2.2 • lineDir q.2.1 q.2.2.1)‖)
          ≤ lineWeight lam q.2 * (‖f q.1‖ * C) := by gcongr
        _ = ‖f q.1‖ * C * lineWeight lam q.2 := by ring
  have hstep1 : ∫ z, conj (f z) * frozenNormalOp lam f z =
      ∫ p, (lineWeight lam p : ℂ) *
        ∫ z, conj (f z) * f (z + p.2.2 • lineDir p.1 p.2.1) ∂volume ∂paramMeasure := by
    unfold frozenNormalOp
    have hswap := integral_integral_swap (f := fun z p =>
      (lineWeight lam p : ℂ) * (conj (f z) * f (z + p.2.2 • lineDir p.1 p.2.1))) hint1
    simp_rw [← MeasureTheory.integral_const_mul] at hswap ⊢
    convert hswap using 3 with z p
    ring_nf
  -- Plancherel along each line
  have hstep2 : ∀ p : ℝ × ℝ × ℝ,
      ∫ z, conj (f z) * f (z + p.2.2 • lineDir p.1 p.2.1) =
        ∫ ξ, linePhase ξ p * ((‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 : ℝ) : ℂ) := by
    intro p
    rw [shift_parseval]
    congr 1; funext ξ
    simp only [linePhase, real_inner_smul_left]
    push_cast; ring_nf
  have hint2 := integrable_weight_phase_fourier hlam f
  rw [hstep1]
  simp_rw [hstep2]
  simp_rw [← MeasureTheory.integral_const_mul]
  rw [integral_integral_swap (f := fun p ξ =>
    (lineWeight lam p : ℂ) * (linePhase ξ p * ((‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 : ℝ) : ℂ))) hint2]
  rw [← integral_complex_ofReal]
  congr 1; funext ξ
  simp_rw [← mul_assoc]
  rw [MeasureTheory.integral_mul_const, integral_weight_phase hlam ξ]
  push_cast; ring

/-! ## Part 7: the headline -/

theorem integrable_frozenSymbol_mul {lam : ℝ} (hlam : 0 < lam) (f : 𝓢(E3, ℂ)) :
    Integrable fun ξ => frozenSymbol lam ξ * ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 := by
  have h := (integrable_weight_phase_fourier hlam f).integral_prod_right
  have heq : (fun ξ => ∫ p, (lineWeight lam p : ℂ) *
      (linePhase ξ p * ((‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 : ℝ) : ℂ)) ∂paramMeasure) =
      fun ξ => ((frozenSymbol lam ξ * ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 : ℝ) : ℂ) := by
    funext ξ
    simp_rw [← mul_assoc]
    rw [MeasureTheory.integral_mul_const, integral_weight_phase hlam ξ]
    push_cast; ring
  have h2 : Integrable fun ξ => ((frozenSymbol lam ξ * ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← heq]; exact h
  exact h2.re.congr (Filter.Eventually.of_forall fun ξ => RCLike.ofReal_re _)

/-- **BR-9a: fixed-`λ` `H^{-1/2}` ellipticity of the frozen scalar normal operator.**
For one fixed `λ > 0` and every Schwartz `f` on `ℝ³`, the quadratic form `⟨f, N_λ f⟩` is real and
`(2π/e) ∫ ‖𝓕 f ξ‖² / √(λ + π² ‖ξ‖²) dξ ≤ ⟨f, N_λ f⟩`, with no restriction on the frequency `ξ`. -/
theorem frozen_normal_op_elliptic {lam : ℝ} (hlam : 0 < lam) (f : 𝓢(E3, ℂ)) :
    (∫ z, conj (f z) * frozenNormalOp lam f z).im = 0 ∧
    2 * π / Real.exp 1 * ∫ ξ, ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / √(lam + π ^ 2 * ‖ξ‖ ^ 2) ≤
      (∫ z, conj (f z) * frozenNormalOp lam f z).re := by
  rw [frozen_quadratic_form_eq hlam f, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, ?_⟩
  rw [← MeasureTheory.integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ξ => by positivity)
    (integrable_frozenSymbol_mul hlam f) (Filter.Eventually.of_forall fun ξ => ?_)
  have h := frozenSymbol_lower hlam ξ
  have hn : 0 ≤ ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 := by positivity
  calc 2 * π / Real.exp 1 * (‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / √(lam + π ^ 2 * ‖ξ‖ ^ 2))
      = 2 * π / (Real.exp 1 * √(lam + π ^ 2 * ‖ξ‖ ^ 2)) * ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 := by
        field_simp
    _ ≤ frozenSymbol lam ξ * ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 := mul_le_mul_of_nonneg_right h hn

/-- The frozen operator's integrand is integrable for every base point `z`, so `N_λ f z` is a
genuine (absolutely convergent) integral. -/
theorem integrable_frozenNormalOp_integrand {lam : ℝ} (hlam : 0 < lam) (f : 𝓢(E3, ℂ)) (z : E3) :
    Integrable (fun p => (lineWeight lam p : ℂ) * f (z + p.2.2 • lineDir p.1 p.2.1))
      paramMeasure := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, ‖f x‖ ≤ C :=
    ⟨‖f.toBoundedContinuousFunction‖, fun x => by
      simpa using f.toBoundedContinuousFunction.norm_coe_le_norm x⟩
  refine ((integrable_lineWeight hlam).mul_const C).mono' ?_
    (Filter.Eventually.of_forall fun p => ?_)
  · have : Continuous fun p : ℝ × ℝ × ℝ => f (z + p.2.2 • lineDir p.1 p.2.1) :=
      f.continuous.comp
        (continuous_lineShift.comp (Continuous.prodMk continuous_const continuous_id))
    exact ((Complex.continuous_ofReal.comp (continuous_lineWeight lam)).mul
      this).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (lineWeight_nonneg lam p)]
    exact mul_le_mul_of_nonneg_left (hC _) (lineWeight_nonneg lam p)

/-- **`H^{-1/2}_λ` form** (Mathlib's Fourier convention, physical frequency `2πξ`): for `λ ≥ 1`,
`(2π/e) ∫ ‖𝓕 f ξ‖² / √(λ² + ‖2πξ‖²) dξ ≤ ⟨f, N_λ f⟩`. -/
theorem frozen_normal_op_Hminushalf {lam : ℝ} (hlam : 1 ≤ lam) (f : 𝓢(E3, ℂ)) :
    2 * π / Real.exp 1 * ∫ ξ, ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / √(lam ^ 2 + ‖(2 * π) • ξ‖ ^ 2) ≤
      (∫ z, conj (f z) * frozenNormalOp lam f z).re := by
  have hlam0 : 0 < lam := by linarith
  refine le_trans ?_ (frozen_normal_op_elliptic hlam0 f).2
  have hint : Integrable fun ξ => ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / √(lam + π ^ 2 * ‖ξ‖ ^ 2) := by
    refine ((integrable_norm_sq_fourier f).div_const (√lam)).mono' ?_ ?_
    · have hFc : Continuous (𝓕 (f : E3 → ℂ)) := by
        rw [← SchwartzMap.fourier_coe]; exact (𝓕 f).continuous
      exact (Continuous.div (by fun_prop) (by fun_prop) fun ξ => by positivity).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun ξ => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 hlam0)
        (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖ξ‖, Real.pi_pos]))
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ξ => by positivity) hint
    (Filter.Eventually.of_forall fun ξ => ?_)
  have hD : lam + π ^ 2 * ‖ξ‖ ^ 2 ≤ lam ^ 2 + ‖(2 * π) • ξ‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow]
    nlinarith [sq_nonneg ‖ξ‖, Real.pi_pos]
  have hpos : 0 < √(lam + π ^ 2 * ‖ξ‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  exact div_le_div_of_nonneg_left (by positivity) hpos (Real.sqrt_le_sqrt hD)

/-- **Injectivity at fixed `λ`:** if `⟨f, N_λ f⟩ ≤ 0` for a Schwartz `f`, then `f = 0`. -/
theorem frozen_normal_op_injective {lam : ℝ} (hlam : 0 < lam) (f : 𝓢(E3, ℂ))
    (h : (∫ z, conj (f z) * frozenNormalOp lam f z).re ≤ 0) : f = 0 := by
  have hFc : Continuous (𝓕 (f : E3 → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]; exact (𝓕 f).continuous
  set g : E3 → ℝ := fun ξ => ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / √(lam + π ^ 2 * ‖ξ‖ ^ 2) with hg
  have hgc : Continuous g :=
    Continuous.div (by fun_prop) (by fun_prop) fun ξ => (Real.sqrt_pos.2 (by positivity)).ne'
  have hint : Integrable g := by
    refine ((integrable_norm_sq_fourier f).div_const (√lam)).mono' hgc.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun ξ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 hlam)
      (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖ξ‖, Real.pi_pos]))
  have hle := (frozen_normal_op_elliptic hlam f).2
  have hnn : 0 ≤ ∫ ξ, g ξ := integral_nonneg fun ξ => by positivity
  have hzero : ∫ ξ, g ξ = 0 := by
    have hc : 0 < 2 * π / Real.exp 1 := by positivity
    nlinarith
  have hae := (integral_eq_zero_iff_of_nonneg (fun ξ => by positivity) hint).1 hzero
  have hg0 : g = 0 := (hgc.ae_eq_iff_eq volume continuous_const).1 hae
  have hF0 : 𝓕 f = 0 := by
    ext ξ
    have h1 := congrFun hg0 ξ
    simp only [hg, Pi.zero_apply] at h1
    have hpos : 0 < √(lam + π ^ 2 * ‖ξ‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
    have h2 : ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 = 0 := by
      rcases div_eq_zero_iff.1 h1 with h | h
      · exact h
      · exact absurd h hpos.ne'
    have h3 : 𝓕 (f : E3 → ℂ) ξ = 0 := by simpa using h2
    rw [SchwartzMap.fourier_coe]; simpa using h3
  have := congrArg (fun φ => 𝓕⁻ φ) hF0
  simpa [FourierTransform.fourierInv_fourier_eq] using this

end MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
