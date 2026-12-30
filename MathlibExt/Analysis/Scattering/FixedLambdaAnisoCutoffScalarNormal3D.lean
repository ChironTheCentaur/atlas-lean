/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D

/-!
# Anisotropic frozen scalar normal operator with a compact slope cut-off (BR-9b-1)

Second stage of the Uhlmann–Vasy (Invent. Math. 205 (2016) 83–120, arXiv 1210.2084, §3,
Lemmas 3.5–3.6) scalar argument, after the isotropic Gaussian model of
`FixedLambdaFrozenScalarNormalEllipticity3D` (BR-9a). At ONE fixed `λ > 0` we consider
`N f (z) = ∫_0^{2π} ∫_ℝ ∫_ℝ χ(s) e^{-λ κ(θ) t²} f (z + t (A (cos θ, sin θ), s)) dt ds dθ`
with
* a general horizontal frame `A (cos θ, sin θ)`, `A` any real `2 × 2` matrix. UV's anisotropic
  front face (`ν = α / z`, quadratic `α(Y) = (z / 2) |A⁻¹ Y|²`) is the case `A` invertible and `κ`
  constant with `λ κ = z² / 4`: the UV anisotropy is carried by `A`. A degenerate `A` is outside
  UV's setting; the constant below has no `det A`, so the bound holds for it too;
* an angular weight `κ(θ)`, any continuous function with `0 < κ_min ≤ κ ≤ K`. A non-constant `κ`
  with a `θ`-independent `χ` is NOT a UV front face for any `z`; it is an extra generalization;
* a slope cut-off `χ`, any continuous `χ` with `0 ≤ χ ≤ e^{-s²}` and `χ = e^{-s²}` on `|s| ≤ S`,
  in particular the `C_c^∞` cut-off `gaussCutoff` supported in `[-2S, 2S]`.

Results, all for every `ξ ∈ ℝ³`, no pseudodifferential calculus:
* `AnisoAdm.genSymbol_eq`: the Fourier multiplier is the real symbol `anisoSymbol`
  (Gaussian Fourier transform in `t`).
* `angular_gaussian_upper`: `∫_0^{2π} e^{-b cos² θ} ≤ 3π / √(1 + b)` (Jordan's inequality).
* `AnisoAdm.inner_lower`: per angle, the cut-off profile is at least its Gaussian part minus
  `e^{-S²/2}` times a closed-form Gaussian, by completing the square (`gaussian_s_integral_coef`).
* `AnisoAdm.symbol_lower`: if `6 π e K e^{-S²/2} ≤ κ_min`,
  `π / (e √(K (κ_min + 1 + ‖A‖²_F)/κ_min · (λ + π² ‖ξ‖²))) ≤ σ(ξ)`.
* `AnisoAdm.aniso_normal_op_elliptic` (headline) and `AnisoAdm.aniso_normal_op_Hminushalf`:
  `⟨f, N f⟩` is real and bounded below by that constant times `∫ ‖𝓕 f‖² / √(λ + π² ‖ξ‖²)`
  (resp. `(λ² + ‖2πξ‖²)^{-1/2}` for `λ ≥ 1`), for every Schwartz `f`.
* `cutoff_threshold`: `S ≥ √(2 log (6 π e K / κ_min))` suffices; `aniso_cutoff_normal_op_elliptic`
  is the headline for the explicit `C_c^∞` cut-off `gaussCutoff`.
* `gen_quadratic_form_eq`: the Plancherel step for any continuous, nonnegative, integrable weight
  `W(θ, s, t)` and continuous direction field `D(θ, s)` (reusable for the curved comparison).

## Scope

Still a FROZEN (translation-invariant, flat, straight-line) operator: `κ` and `A` are constants
of the base point, as in UV's front-face model. The comparison with the true curved, conjugated
operator (BR-9b-2) and the rigidity use (BR-9c) are not here. The cut-off error is controlled by
comparison with the Gaussian model, so `χ` must agree with `e^{-s²}` on `|s| ≤ S`. UV's Lemma 3.6
argument is different and is not reproduced: the Fourier transform of their cut-offs `χ_n` is not
pointwise positive, and they conclude by convergence `χ_n → e^{-s²}` in Schwartz space. The class
here is another neighbourhood of the Gaussian. `aniso_cutoff_normal_op_elliptic` does prove the
existence statement of Lemma 3.6 for the frozen model: some `χ ∈ C_c^∞` with `χ ≥ 0`, `χ(0) = 1`
(`gaussCutoff`) gives an elliptic operator. Mathematics known (UV 2016); first formalization of this
stage.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D

open MeasureTheory Real intervalIntegral
open scoped FourierTransform SchwartzMap ComplexConjugate
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D

/-! ## Angular integrals -/

theorem integral_rotate (h : ℝ → ℝ) (x y : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π), h (x * Real.cos θ + y * Real.sin θ) =
      ∫ θ in (0 : ℝ)..(2 * π), h (√(x ^ 2 + y ^ 2) * Real.cos θ) := by
  set z : ℂ := ⟨x, y⟩ with hz
  set r : ℝ := ‖z‖
  set φ : ℝ := Complex.arg z
  have hr2 : r ^ 2 = x ^ 2 + y ^ 2 := by
    simp only [r, Complex.sq_norm, Complex.normSq_apply, hz]; ring
  have hr : √(x ^ 2 + y ^ 2) = r := by rw [← hr2, Real.sqrt_sq (norm_nonneg _)]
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
  have hfun : (fun θ : ℝ => h (x * Real.cos θ + y * Real.sin θ)) =
      fun θ => (fun u : ℝ => h (r * Real.cos u)) (θ - φ) := by
    funext θ; rw [hrot θ]
  have hper : Function.Periodic (fun u : ℝ => h (r * Real.cos u)) (2 * π) := by
    intro u; simp [Real.cos_add_two_pi]
  rw [hfun, intervalIntegral.integral_comp_sub_right (fun u : ℝ => h (r * Real.cos u)) φ]
  have hshift := hper.intervalIntegral_add_eq (-φ) 0
  rw [show (0 : ℝ) - φ = -φ by ring, show 2 * π - φ = -φ + 2 * π by ring, hshift, zero_add, hr]

theorem sq_sin_lower {u : ℝ} (h1 : -(π / 2) ≤ u) (h2 : u ≤ π / 2) :
    4 / π ^ 2 * u ^ 2 ≤ Real.sin u ^ 2 := by
  have hpi := Real.pi_pos
  have key : 2 / π * |u| ≤ |Real.sin u| := by
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu (by linarith))]
      exact Real.mul_le_sin hu h2
    · rw [abs_of_nonpos hu, abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le hu (by linarith))]
      have := Real.mul_le_sin (x := -u) (by linarith) (by linarith)
      rw [Real.sin_neg] at this; linarith
  have h0 : 0 ≤ 2 / π * |u| := by positivity
  have := pow_le_pow_left₀ h0 key 2
  rw [mul_pow, sq_abs, sq_abs, div_pow] at this
  linarith [show (2:ℝ) ^ 2 = 4 by norm_num]

/-- Angular Gaussian UPPER bound: `∫_0^{2π} exp (-b cos² θ) ≤ 3π / √(1 + b)`. -/
theorem angular_gaussian_upper {b : ℝ} (hb : 0 ≤ b) :
    ∫ θ in (0 : ℝ)..(2 * π), Real.exp (-b * Real.cos θ ^ 2) ≤ 3 * π / √(1 + b) := by
  have hpi := Real.pi_pos
  set f : ℝ → ℝ := fun θ => Real.exp (-b * Real.cos θ ^ 2) with hf
  have hfc : Continuous f := by fun_prop
  have hper : Function.Periodic f π := by intro θ; simp [hf, Real.cos_add_pi]
  have hsplit : ∫ θ in (0 : ℝ)..(2 * π), f θ =
      2 * ∫ u in (-(π / 2))..(π / 2), Real.exp (-b * Real.sin u ^ 2) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := π)
      (hfc.intervalIntegrable (μ := volume) _ _) (hfc.intervalIntegrable (μ := volume) _ _)]
    have h2 := hper.intervalIntegral_add_eq π 0
    rw [show 2 * π = π + π by ring, h2, zero_add]
    have h3 := intervalIntegral.integral_comp_add_right f (a := -(π / 2)) (b := π / 2) (π / 2)
    rw [show -(π / 2) + π / 2 = 0 by ring, show π / 2 + π / 2 = π by ring] at h3
    rw [← h3]
    have : (fun u => f (u + π / 2)) = fun u => Real.exp (-b * Real.sin u ^ 2) := by
      funext u; simp [hf, Real.cos_add_pi_div_two]
    rw [this]; ring
  -- trivial bound
  have htriv : ∫ θ in (0 : ℝ)..(2 * π), f θ ≤ 2 * π := by
    have := intervalIntegral.integral_mono_on (a := 0) (b := 2 * π) (by positivity)
      (hfc.intervalIntegrable (μ := volume) _ _) (intervalIntegrable_const (c := (1:ℝ)))
      (fun θ _ => by
        change Real.exp (-b * Real.cos θ ^ 2) ≤ 1
        exact Real.exp_le_one_iff.2 (by have := sq_nonneg (Real.cos θ); nlinarith))
    simpa using this
  rcases le_total b 1 with hb1 | hb1
  · refine htriv.trans ?_
    rw [le_div_iff₀ (by positivity)]
    have : √(1 + b) ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; nlinarith
    nlinarith
  · have hbpos : 0 < b := by linarith
    set c : ℝ := 4 * b / π ^ 2 with hc
    have hcpos : 0 < c := by positivity
    have hmono : ∫ u in (-(π / 2))..(π / 2), Real.exp (-b * Real.sin u ^ 2) ≤
        ∫ u in (-(π / 2))..(π / 2), Real.exp (-c * u ^ 2) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        ((by fun_prop : Continuous fun u : ℝ => Real.exp (-b * Real.sin u ^ 2)).intervalIntegrable
          (μ := volume) _ _)
        ((by fun_prop : Continuous fun u : ℝ => Real.exp (-c * u ^ 2)).intervalIntegrable
          (μ := volume) _ _)
        (fun u hu => Real.exp_le_exp.2 ?_)
      have := sq_sin_lower hu.1 hu.2
      rw [hc]
      have : b * (4 / π ^ 2 * u ^ 2) ≤ b * Real.sin u ^ 2 := mul_le_mul_of_nonneg_left this hb
      have e : 4 * b / π ^ 2 * u ^ 2 = b * (4 / π ^ 2 * u ^ 2) := by ring
      nlinarith [e]
    have hline : ∫ u in (-(π / 2))..(π / 2), Real.exp (-c * u ^ 2) ≤ √(π / c) := by
      rw [intervalIntegral.integral_of_le (by linarith), ← integral_gaussian]
      exact setIntegral_le_integral (integrable_exp_neg_mul_sq hcpos)
        (Filter.Eventually.of_forall fun u => (Real.exp_pos _).le)
    have hval : √(π / c) = π * √π / (2 * √b) := by
      rw [hc, show π / (4 * b / π ^ 2) = (π / 2) ^ 2 * (π / b) by field_simp; ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_div hpi.le]
      field_simp
    rw [hsplit]
    have hI : 2 * ∫ u in (-(π / 2))..(π / 2), Real.exp (-b * Real.sin u ^ 2) ≤ π * √π / √b := by
      have := hmono.trans (hline.trans hval.le)
      have hsb : 0 < √b := Real.sqrt_pos.2 hbpos
      calc _ ≤ 2 * (π * √π / (2 * √b)) := by linarith
        _ = π * √π / √b := by field_simp
    refine hI.trans ?_
    rw [div_le_div_iff₀ (Real.sqrt_pos.2 hbpos) (by positivity)]
    have h9 : (3 : ℝ) * √b = √(9 * b) := by
      rw [Real.sqrt_mul (by norm_num), show (9:ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hk : √π * √(1 + b) ≤ 3 * √b := by
      rw [← Real.sqrt_mul hpi.le, h9]
      exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_lt_d2])
    nlinarith [hk, hpi]

/-- Gaussian `s`-integral with a general coefficient `p > 0`. -/
theorem gaussian_s_integral_coef {p L : ℝ} (hp : 0 < p) (hL : 0 < L) (a c : ℝ) :
    ∫ s : ℝ, Real.exp (-p * s ^ 2) * Real.exp (-π ^ 2 * (a + s * c) ^ 2 / L) =
      √(π * L / (p * L + π ^ 2 * c ^ 2)) *
        Real.exp (-p * π ^ 2 * a ^ 2 / (p * L + π ^ 2 * c ^ 2)) := by
  set D : ℝ := p * L + π ^ 2 * c ^ 2 with hD
  have hDpos : 0 < D := by positivity
  set P : ℝ := D / L with hP
  have hPpos : 0 < P := by positivity
  set q : ℝ := π ^ 2 * a * c / D with hq
  have hpt : ∀ s : ℝ, Real.exp (-p * s ^ 2) * Real.exp (-π ^ 2 * (a + s * c) ^ 2 / L) =
      Real.exp (-p * π ^ 2 * a ^ 2 / D) * Real.exp (-P * (s + q) ^ 2) := by
    intro s
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    rw [hP, hq, hD]; field_simp; ring
  simp_rw [hpt]
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add_right_eq_self (fun s : ℝ => Real.exp (-P * s ^ 2)) q,
    integral_gaussian, mul_comm]
  congr 2
  rw [hP]; field_simp


/-! ## Generic Plancherel step for a line family `z + t D(θ, s)` with weight `W(θ, s, t)` -/

section Generic

variable (W : ℝ × ℝ × ℝ → ℝ) (D : ℝ → ℝ → E3)

/-- Phase of the line `(θ, s, t)` with direction `D θ s` at frequency `ξ`. -/
def genPhase (ξ : E3) (p : ℝ × ℝ × ℝ) : ℂ :=
  Complex.exp (2 * π * Complex.I * (p.2.2 * inner ℝ (D p.1 p.2.1) ξ))

/-- Normal operator of the weighted line family. -/
def genOp (f : E3 → ℂ) (z : E3) : ℂ :=
  ∫ p, (W p : ℂ) * f (z + p.2.2 • D p.1 p.2.1) ∂paramMeasure

/-- Its (complex) Fourier multiplier. -/
def genSymbol (ξ : E3) : ℂ := ∫ p, (W p : ℂ) * genPhase D ξ p ∂paramMeasure

theorem norm_genPhase (ξ : E3) (p : ℝ × ℝ × ℝ) : ‖genPhase D ξ p‖ = 1 := by
  unfold genPhase; rw [Complex.norm_exp]; simp

variable {W D}

theorem continuous_genPhase_prod (hDc : Continuous fun q : ℝ × ℝ => D q.1 q.2) :
    Continuous fun q : (ℝ × ℝ × ℝ) × E3 => genPhase D q.2 q.1 := by
  have hi : Continuous fun q : (ℝ × ℝ × ℝ) × E3 => inner ℝ (D q.1.1 q.1.2.1) q.2 :=
    (hDc.comp (by fun_prop : Continuous fun q : (ℝ × ℝ × ℝ) × E3 => (q.1.1, q.1.2.1))).inner
      continuous_snd
  have ht : Continuous fun q : (ℝ × ℝ × ℝ) × E3 => q.1.2.2 := by fun_prop
  have h1 : Continuous fun q : (ℝ × ℝ × ℝ) × E3 => (q.1.2.2 : ℂ) :=
    Complex.continuous_ofReal.comp ht
  have h2 : Continuous fun q : (ℝ × ℝ × ℝ) × E3 => ((inner ℝ (D q.1.1 q.1.2.1) q.2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp hi
  exact Complex.continuous_exp.comp (continuous_const.mul (h1.mul h2))

theorem continuous_genPhase (hDc : Continuous fun q : ℝ × ℝ => D q.1 q.2) (ξ : E3) :
    Continuous (genPhase D ξ) := by
  have hi : Continuous fun p : ℝ × ℝ × ℝ => inner ℝ (D p.1 p.2.1) ξ :=
    (hDc.comp (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => (p.1, p.2.1))).inner continuous_const
  have h1 : Continuous fun p : ℝ × ℝ × ℝ => (p.2.2 : ℂ) :=
    Complex.continuous_ofReal.comp (by fun_prop)
  have h2 : Continuous fun p : ℝ × ℝ × ℝ => ((inner ℝ (D p.1 p.2.1) ξ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp hi
  exact Complex.continuous_exp.comp (continuous_const.mul (h1.mul h2))

theorem integrable_genWeight_phase (hW0 : ∀ p, 0 ≤ W p) (hWc : Continuous W)
    (hWi : Integrable W paramMeasure) (hDc : Continuous fun q : ℝ × ℝ => D q.1 q.2) (ξ : E3) :
    Integrable (fun p => (W p : ℂ) * genPhase D ξ p) paramMeasure := by
  refine hWi.mono' ?_ ?_
  · exact ((Complex.continuous_ofReal.comp hWc).mul
      (continuous_genPhase hDc ξ)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun p => by
      rw [norm_mul, norm_genPhase, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hW0 p)]

theorem integrable_genWeight_phase_fourier (hW0 : ∀ p, 0 ≤ W p) (hWc : Continuous W)
    (hWi : Integrable W paramMeasure) (hDc : Continuous fun q : ℝ × ℝ => D q.1 q.2)
    (f : 𝓢(E3, ℂ)) :
    Integrable (fun q : (ℝ × ℝ × ℝ) × E3 =>
      (W q.1 : ℂ) * (genPhase D q.2 q.1 * ((‖𝓕 (f : E3 → ℂ) q.2‖ ^ 2 : ℝ) : ℂ)))
      (paramMeasure.prod volume) := by
  have hFsq := integrable_norm_sq_fourier f
  refine (hWi.mul_prod hFsq).mono' ?_ ?_
  · refine Continuous.aestronglyMeasurable ?_
    have hFc : Continuous (𝓕 (f : E3 → ℂ)) := by
      rw [← SchwartzMap.fourier_coe]; exact (𝓕 f).continuous
    have hph := continuous_genPhase_prod hDc
    have hw' : Continuous fun q : (ℝ × ℝ × ℝ) × E3 => W q.1 := hWc.comp continuous_fst
    have hF' : Continuous fun q : (ℝ × ℝ × ℝ) × E3 => 𝓕 (f : E3 → ℂ) q.2 :=
      hFc.comp continuous_snd
    fun_prop
  · refine Filter.Eventually.of_forall fun q => ?_
    rw [norm_mul, norm_mul, norm_genPhase, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hW0 _),
      abs_of_nonneg (by positivity), one_mul]

/-- **Plancherel form of a weighted line-family normal operator:**
`⟨f, N f⟩ = ∫ σ(ξ) ‖𝓕 f ξ‖² dξ` with `σ(ξ) = ∫ W(p) e^{2πi t ⟪D(θ,s), ξ⟫} dp`. -/
theorem gen_quadratic_form_eq (hW0 : ∀ p, 0 ≤ W p) (hWc : Continuous W)
    (hWi : Integrable W paramMeasure) (hDc : Continuous fun q : ℝ × ℝ => D q.1 q.2)
    (f : 𝓢(E3, ℂ)) :
    ∫ z, conj (f z) * genOp W D f z =
      ∫ ξ, genSymbol W D ξ * ((‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, ‖f x‖ ≤ C :=
    ⟨‖f.toBoundedContinuousFunction‖, fun x => by
      simpa using f.toBoundedContinuousFunction.norm_coe_le_norm x⟩
  have hshift : Continuous fun q : E3 × (ℝ × ℝ × ℝ) => q.1 + q.2.2.2 • D q.2.1 q.2.2.1 := by
    have hd : Continuous fun q : E3 × (ℝ × ℝ × ℝ) => D q.2.1 q.2.2.1 :=
      hDc.comp (by fun_prop : Continuous fun q : E3 × (ℝ × ℝ × ℝ) => (q.2.1, q.2.2.1))
    fun_prop
  have hint1 : Integrable (fun q : E3 × (ℝ × ℝ × ℝ) =>
      (W q.2 : ℂ) * (conj (f q.1) * f (q.1 + q.2.2.2 • D q.2.1 q.2.2.1)))
      (volume.prod paramMeasure) := by
    refine ((f.integrable.norm.mul_const C).mul_prod hWi).mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      have : Continuous fun q : E3 × (ℝ × ℝ × ℝ) => f (q.1 + q.2.2.2 • D q.2.1 q.2.2.1) :=
        f.continuous.comp hshift
      have hw' : Continuous fun q : E3 × (ℝ × ℝ × ℝ) => W q.2 := hWc.comp continuous_snd
      have hf' : Continuous fun q : E3 × (ℝ × ℝ × ℝ) => f q.1 := f.continuous.comp continuous_fst
      exact (Complex.continuous_ofReal.comp hw').mul ((Complex.continuous_conj.comp hf').mul this)
    · refine Filter.Eventually.of_forall fun q => ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hW0 _), RCLike.norm_conj]
      have h1 := hC (q.1 + q.2.2.2 • D q.2.1 q.2.2.1)
      have h2 := norm_nonneg (f q.1)
      have h3 := hW0 q.2
      calc W q.2 * (‖f q.1‖ * ‖f (q.1 + q.2.2.2 • D q.2.1 q.2.2.1)‖)
          ≤ W q.2 * (‖f q.1‖ * C) := by gcongr
        _ = ‖f q.1‖ * C * W q.2 := by ring
  have hstep1 : ∫ z, conj (f z) * genOp W D f z =
      ∫ p, (W p : ℂ) *
        ∫ z, conj (f z) * f (z + p.2.2 • D p.1 p.2.1) ∂volume ∂paramMeasure := by
    unfold genOp
    have hswap := integral_integral_swap (f := fun z p =>
      (W p : ℂ) * (conj (f z) * f (z + p.2.2 • D p.1 p.2.1))) hint1
    simp_rw [← MeasureTheory.integral_const_mul] at hswap ⊢
    convert hswap using 3 with z p
    ring_nf
  have hstep2 : ∀ p : ℝ × ℝ × ℝ,
      ∫ z, conj (f z) * f (z + p.2.2 • D p.1 p.2.1) =
        ∫ ξ, genPhase D ξ p * ((‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 : ℝ) : ℂ) := by
    intro p
    rw [shift_parseval]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [genPhase, real_inner_smul_left]
    push_cast; ring_nf
  have hint2 := integrable_genWeight_phase_fourier hW0 hWc hWi hDc f
  rw [hstep1]
  simp_rw [hstep2]
  simp_rw [← MeasureTheory.integral_const_mul]
  rw [integral_integral_swap (f := fun p ξ =>
    (W p : ℂ) * (genPhase D ξ p * ((‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 : ℝ) : ℂ))) hint2]
  congr 1; funext ξ
  simp_rw [← mul_assoc]
  rw [MeasureTheory.integral_mul_const]
  rfl

theorem integrable_genSymbol_mul (hW0 : ∀ p, 0 ≤ W p) (hWc : Continuous W)
    (hWi : Integrable W paramMeasure) (hDc : Continuous fun q : ℝ × ℝ => D q.1 q.2)
    (f : 𝓢(E3, ℂ)) :
    Integrable fun ξ => genSymbol W D ξ * ((‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 : ℝ) : ℂ) := by
  have h := (integrable_genWeight_phase_fourier hW0 hWc hWi hDc f).integral_prod_right
  refine h.congr (Filter.Eventually.of_forall fun ξ => ?_)
  simp only
  simp_rw [← mul_assoc]
  rw [MeasureTheory.integral_mul_const]
  rfl

end Generic


/-! ## The anisotropic frozen family -/

/-- Horizontal frame `A (cos θ, sin θ)` plus normal slope `s`. -/
def anisoDir (A : Matrix (Fin 2) (Fin 2) ℝ) (θ s : ℝ) : E3 :=
  !₂[A 0 0 * Real.cos θ + A 0 1 * Real.sin θ, A 1 0 * Real.cos θ + A 1 1 * Real.sin θ, s]

/-- `Aᵀ ξ'`, first component. -/
def etaX (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) : ℝ := ξ 0 * A 0 0 + ξ 1 * A 1 0
/-- `Aᵀ ξ'`, second component. -/
def etaY (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) : ℝ := ξ 0 * A 0 1 + ξ 1 * A 1 1

/-- Squared Frobenius norm of `A`. -/
def frobSq (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2

theorem inner_anisoDir (A : Matrix (Fin 2) (Fin 2) ℝ) (θ s : ℝ) (ξ : E3) :
    inner ℝ (anisoDir A θ s) ξ =
      (etaX A ξ * Real.cos θ + etaY A ξ * Real.sin θ) + s * ξ 2 := by
  simp [anisoDir, etaX, etaY, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem eta_sq_le (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) :
    etaX A ξ ^ 2 + etaY A ξ ^ 2 ≤ frobSq A * (ξ 0 ^ 2 + ξ 1 ^ 2) := by
  unfold etaX etaY frobSq
  nlinarith [sq_nonneg (ξ 0 * A 1 0 - ξ 1 * A 0 0), sq_nonneg (ξ 0 * A 1 1 - ξ 1 * A 0 1),
    sq_nonneg (ξ 0 * A 0 0), sq_nonneg (ξ 1 * A 1 1), sq_nonneg (ξ 0 * A 0 1),
    sq_nonneg (ξ 1 * A 1 0)]

theorem continuous_anisoDir (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Continuous fun q : ℝ × ℝ => anisoDir A q.1 q.2 := by
  unfold anisoDir
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun i => ?_
  fin_cases i
  · simpa using (by fun_prop :
      Continuous fun q : ℝ × ℝ => A 0 0 * Real.cos q.1 + A 0 1 * Real.sin q.1)
  · simpa using (by fun_prop :
      Continuous fun q : ℝ × ℝ => A 1 0 * Real.cos q.1 + A 1 1 * Real.sin q.1)
  · simpa using (continuous_snd : Continuous fun q : ℝ × ℝ => q.2)

/-- Anisotropic weight: slope cut-off `χ(s)` times `exp (-λ κ(θ) t²)`. -/
def anisoWeight (lam : ℝ) (κ χ : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  χ p.2.1 * Real.exp (-(lam * κ p.1) * p.2.2 ^ 2)

/-- Standing hypotheses: `λ > 0`, `κ` continuous with `0 < κ_min ≤ κ ≤ K`, and `χ` continuous with
`0 ≤ χ(s) ≤ e^{-s²}`. -/
structure AnisoAdm (lam κm K : ℝ) (κ χ : ℝ → ℝ) : Prop where
  lam_pos : 0 < lam
  κ_cont : Continuous κ
  κm_pos : 0 < κm
  κ_lo : ∀ θ, κm ≤ κ θ
  κ_hi : ∀ θ, κ θ ≤ K
  χ_cont : Continuous χ
  χ_nonneg : ∀ s, 0 ≤ χ s
  χ_le : ∀ s, χ s ≤ Real.exp (-s ^ 2)

namespace AnisoAdm

variable {lam κm K : ℝ} {κ χ : ℝ → ℝ} (h : AnisoAdm lam κm K κ χ)
include h

theorem κ_pos (θ : ℝ) : 0 < κ θ := h.κm_pos.trans_le (h.κ_lo θ)
theorem κm_le_K : κm ≤ K := (h.κ_lo 0).trans (h.κ_hi 0)
theorem L_pos (θ : ℝ) : 0 < lam * κ θ := mul_pos h.lam_pos (h.κ_pos θ)

theorem weight_nonneg (p : ℝ × ℝ × ℝ) : 0 ≤ anisoWeight lam κ χ p :=
  mul_nonneg (h.χ_nonneg _) (Real.exp_pos _).le

theorem continuous_weight : Continuous (anisoWeight lam κ χ) := by
  unfold anisoWeight
  have hχ := h.χ_cont; have hκ := h.κ_cont
  fun_prop

theorem weight_le (p : ℝ × ℝ × ℝ) :
    anisoWeight lam κ χ p ≤ Real.exp (-p.2.1 ^ 2) * Real.exp (-(lam * κm) * p.2.2 ^ 2) := by
  unfold anisoWeight
  refine mul_le_mul (h.χ_le _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (Real.exp_pos _).le
  have := mul_le_mul_of_nonneg_left (h.κ_lo p.1) h.lam_pos.le
  nlinarith [sq_nonneg p.2.2]

theorem integrable_weight : Integrable (anisoWeight lam κ χ) paramMeasure := by
  refine (integrable_lineWeight (mul_pos h.lam_pos h.κm_pos)).mono'
    h.continuous_weight.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (h.weight_nonneg p)]
  exact h.weight_le p

end AnisoAdm

/-- The `s`-profile at angle `θ`: `√(π/(λκ)) exp (-π² ⟪v, ξ⟫² / (λκ))`. -/
def sProfile (lam : ℝ) (κ : ℝ → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) (θ s : ℝ) : ℝ :=
  √(π / (lam * κ θ)) *
    Real.exp (-π ^ 2 * ((etaX A ξ * Real.cos θ + etaY A ξ * Real.sin θ) + s * ξ 2) ^ 2 /
      (lam * κ θ))

/-- The (real) anisotropic cut-off symbol. -/
def anisoSymbol (lam : ℝ) (κ χ : ℝ → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * π), ∫ s : ℝ, χ s * sProfile lam κ A ξ θ s

theorem sProfile_nonneg (lam : ℝ) (κ : ℝ → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) (θ s : ℝ) :
    0 ≤ sProfile lam κ A ξ θ s := by unfold sProfile; positivity

theorem sProfile_le {lam : ℝ} {κ : ℝ → ℝ} (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) {θ : ℝ}
    (hL : 0 < lam * κ θ) (s : ℝ) :
    sProfile lam κ A ξ θ s ≤ √(π / (lam * κ θ)) := by
  unfold sProfile
  refine mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.exp_le_one_iff.2 ?_)
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg ((etaX A ξ * Real.cos θ +
      etaY A ξ * Real.sin θ) + s * ξ 2), Real.pi_pos]) hL.le

namespace AnisoAdm

variable {lam κm K : ℝ} {κ χ : ℝ → ℝ} (h : AnisoAdm lam κm K κ χ)
include h

/-- The inner `t`-integral, for fixed `(θ, s)`. -/
theorem integral_t (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) (θ s : ℝ) :
    ∫ t : ℝ, (anisoWeight lam κ χ (θ, s, t) : ℂ) * genPhase (anisoDir A) ξ (θ, s, t) =
      ((χ s * sProfile lam κ A ξ θ s : ℝ) : ℂ) := by
  have hg := gaussian_t_integral (h.L_pos θ)
    ((etaX A ξ * Real.cos θ + etaY A ξ * Real.sin θ) + s * ξ 2)
  simp only [anisoWeight, genPhase, inner_anisoDir, sProfile]
  rw [Complex.ofReal_mul, ← hg, ← MeasureTheory.integral_const_mul]
  congr 1; funext t; push_cast; ring

theorem integrable_section (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) (θ : ℝ) :
    Integrable (fun q : ℝ × ℝ => (anisoWeight lam κ χ (θ, q) : ℂ) *
      genPhase (anisoDir A) ξ (θ, q)) (volume.prod volume) := by
  have hw : Integrable (fun q : ℝ × ℝ => Real.exp (-q.1 ^ 2) * Real.exp (-(lam * κm) * q.2 ^ 2))
      (volume.prod volume) := by
    have hs : Integrable (fun s : ℝ => Real.exp (-s ^ 2)) := by
      simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
    exact hs.mul_prod (integrable_exp_neg_mul_sq (mul_pos h.lam_pos h.κm_pos))
  refine hw.mono' ?_ ?_
  · exact ((Complex.continuous_ofReal.comp (h.continuous_weight.comp
      (Continuous.prodMk continuous_const continuous_id))).mul
      ((continuous_genPhase (continuous_anisoDir A) ξ).comp
      (Continuous.prodMk continuous_const continuous_id))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun q => by
      rw [norm_mul, norm_genPhase, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (h.weight_nonneg _)]
      exact h.weight_le (θ, q)

/-- The `(s, t)`-integral, for fixed `θ`. -/
theorem integral_st (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) (θ : ℝ) :
    ∫ q : ℝ × ℝ, (anisoWeight lam κ χ (θ, q) : ℂ) * genPhase (anisoDir A) ξ (θ, q) =
      ((∫ s : ℝ, χ s * sProfile lam κ A ξ θ s : ℝ) : ℂ) := by
  rw [Measure.volume_eq_prod, integral_prod _ (h.integrable_section A ξ θ)]
  simp only [h.integral_t A ξ θ]
  rw [integral_complex_ofReal]

/-- **The Fourier multiplier of the anisotropic family is the real symbol `anisoSymbol`.** -/
theorem genSymbol_eq (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) :
    genSymbol (anisoWeight lam κ χ) (anisoDir A) ξ = (anisoSymbol lam κ χ A ξ : ℂ) := by
  unfold genSymbol paramMeasure
  rw [integral_prod _ (integrable_genWeight_phase h.weight_nonneg h.continuous_weight
    h.integrable_weight (continuous_anisoDir A) ξ)]
  simp only [h.integral_st A ξ]
  rw [integral_complex_ofReal, ← intervalIntegral.integral_of_le (by positivity)]
  rfl

/-- The `θ`-integrand of `anisoSymbol` is interval integrable (Fubini). -/
theorem intervalIntegrable_inner (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) :
    IntervalIntegrable (fun θ => ∫ s : ℝ, χ s * sProfile lam κ A ξ θ s) volume 0 (2 * π) := by
  have hi := (integrable_genWeight_phase h.weight_nonneg h.continuous_weight
    h.integrable_weight (continuous_anisoDir A) ξ)
  unfold paramMeasure at hi
  have h2 := hi.integral_prod_left
  have h3 : Integrable (fun θ => ((∫ s : ℝ, χ s * sProfile lam κ A ξ θ s : ℝ) : ℂ))
      (volume.restrict (Set.Ioc (0 : ℝ) (2 * π))) := by
    refine h2.congr (Filter.Eventually.of_forall fun θ => ?_)
    exact h.integral_st A ξ θ
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
  exact h3.re.congr (Filter.Eventually.of_forall fun θ => RCLike.ofReal_re _)

end AnisoAdm

/-! ## Algebra for the constants -/

theorem alg_err {lam κm K x r2 ε : ℝ} (hlam : 0 < lam) (hκm : 0 < κm) (hK : κm ≤ K)
    (hx : 0 ≤ x) (hr : 0 ≤ r2) (hε : 0 ≤ ε) (hε6 : 6 * π * Real.exp 1 * K * ε ≤ κm) :
    ε * (π / √(lam * κm / 2 + x) * (3 * π / √(1 + π ^ 2 / (lam * K + 2 * x) * r2))) ≤
      π / (Real.exp 1 * (√(lam * K + x) * √(1 + π ^ 2 / (lam * κm + x) * r2))) := by
  have hpi := Real.pi_pos
  have he := Real.exp_pos 1
  have hKpos : 0 < K := hκm.trans_le hK
  set t : ℝ := K / κm with ht
  have ht1 : 1 ≤ t := by rw [ht, le_div_iff₀ hκm]; linarith
  have hKt : K = t * κm := by rw [ht]; field_simp
  set B : ℝ := π ^ 2 / (lam * κm + x) with hB
  set B' : ℝ := π ^ 2 / (lam * K + 2 * x) with hB'
  have hBpos : 0 ≤ B := by positivity
  have hB'pos : 0 ≤ B' := by positivity
  set P1 : ℝ := (lam * K + x) * (1 + B * r2) with hP1
  set P2 : ℝ := (lam * κm / 2 + x) * (1 + B' * r2) with hP2
  have hP2pos : 0 < P2 := by positivity
  have hP1pos : 0 < P1 := by positivity
  have hBB : B ≤ 2 * t * B' := by
    have e : 2 * t * B' = 2 * t * π ^ 2 / (lam * K + 2 * x) := by rw [hB']; ring
    rw [e, hB, div_le_div_iff₀ (by positivity) (by positivity), hKt]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ t - 1) hx) (sq_nonneg π),
      mul_nonneg (mul_nonneg (mul_pos hlam hκm).le (by linarith : (0:ℝ) ≤ t)) (sq_nonneg π),
      mul_nonneg (mul_nonneg (mul_pos hlam hκm).le (by linarith : (0:ℝ) ≤ t - 1)) (sq_nonneg π),
      mul_nonneg (mul_nonneg (mul_pos hlam hκm).le (by linarith : (0:ℝ) ≤ t))
        (mul_nonneg (by linarith : (0:ℝ) ≤ t - 1) (sq_nonneg π))]
  have hP : P1 ≤ (2 * t) ^ 2 * P2 := by
    have h1 : lam * K + x ≤ 2 * t * (lam * κm / 2 + x) := by
      rw [hKt]; nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ t - 1) hx]
    have h2 : 1 + B * r2 ≤ 2 * t * (1 + B' * r2) := by
      nlinarith [mul_le_mul_of_nonneg_right hBB hr]
    calc P1 ≤ (2 * t * (lam * κm / 2 + x)) * (2 * t * (1 + B' * r2)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (2 * t) ^ 2 * P2 := by rw [hP2]; ring
  have hc : (3 * π * ε * Real.exp 1) * (2 * t) ≤ 1 := by
    rw [ht]; rw [show 3 * π * ε * Real.exp 1 * (2 * (K / κm)) = (6 * π * Real.exp 1 * K * ε) / κm by
      field_simp; ring]
    rw [div_le_one hκm]; exact hε6
  have hsq : (3 * π * ε * Real.exp 1) ^ 2 * P1 ≤ P2 := by
    have h0 : 0 ≤ 3 * π * ε * Real.exp 1 * (2 * t) := by positivity
    have hc2 : ((3 * π * ε * Real.exp 1) * (2 * t)) ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ h0 hc 2; simpa using this
    calc (3 * π * ε * Real.exp 1) ^ 2 * P1 ≤ (3 * π * ε * Real.exp 1) ^ 2 * ((2 * t) ^ 2 * P2) :=
          mul_le_mul_of_nonneg_left hP (by positivity)
      _ = ((3 * π * ε * Real.exp 1) * (2 * t)) ^ 2 * P2 := by ring
      _ ≤ 1 * P2 := mul_le_mul_of_nonneg_right hc2 hP2pos.le
      _ = P2 := one_mul _
  have hroot : 3 * π * ε * Real.exp 1 * √P1 ≤ √P2 := by
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at h
  rw [← Real.sqrt_mul (by positivity)]
  rw [← hP1]
  have hs1 : 0 < √P1 := Real.sqrt_pos.2 hP1pos
  have hs2 : 0 < √(lam * κm / 2 + x) := Real.sqrt_pos.2 (by positivity)
  have hs3 : 0 < √(1 + B' * r2) := Real.sqrt_pos.2 (by positivity)
  have hP2s : √P2 = √(lam * κm / 2 + x) * √(1 + B' * r2) := by
    rw [hP2, Real.sqrt_mul (by positivity)]
  have lhs : ε * (π / √(lam * κm / 2 + x) * (3 * π / √(1 + B' * r2))) =
      3 * π ^ 2 * ε / √P2 := by rw [hP2s]; field_simp
  rw [lhs, div_le_div_iff₀ (Real.sqrt_pos.2 hP2pos) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hroot hpi.le]

theorem alg_main {lam κm K x r2 F y0 y1 y2 : ℝ} (hlam : 0 < lam) (hκm : 0 < κm) (hK : κm ≤ K)
    (hy0 : 0 ≤ y0) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) (hx : x = π ^ 2 * y2) (hr : 0 ≤ r2)
    (hF : 0 ≤ F) (hrF : r2 ≤ F * (y0 + y1)) :
    √(lam * K + x) * √(1 + π ^ 2 / (lam * κm + x) * r2) ≤
      √(K * (κm + 1 + F) / κm * (lam + π ^ 2 * (y0 + y1 + y2))) := by
  have hpi := Real.pi_pos
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hKpos : 0 < K := hκm.trans_le hK
  rw [← Real.sqrt_mul (add_nonneg (mul_nonneg hlam.le hKpos.le) hx0)]
  refine Real.sqrt_le_sqrt ?_
  set D : ℝ := lam * κm + x with hD
  have hDpos : 0 < D := by positivity
  have e : (lam * K + x) * (1 + π ^ 2 / D * r2) = (lam * K + x) * (D + π ^ 2 * r2) / D := by
    field_simp
  rw [e, div_le_iff₀ hDpos]
  -- (λK + x)(D + π² r2) ≤ (K/κm)·Q·(λ + π² n)·D
  have h1 : (lam * K + x) * κm ≤ K * D := by rw [hD]; nlinarith [mul_le_mul_of_nonneg_right hK hx0]
  have h2 : D + π ^ 2 * r2 ≤ (κm + 1 + F) * (lam + π ^ 2 * (y0 + y1 + y2)) := by
    rw [hD, hx]
    nlinarith [mul_le_mul_of_nonneg_left hrF (sq_nonneg π), mul_nonneg hF hlam.le,
      mul_nonneg hlam.le hκm.le, mul_nonneg (sq_nonneg π) hy2, mul_nonneg (sq_nonneg π) hy0,
      mul_nonneg (sq_nonneg π) hy1,
      mul_nonneg hκm.le (mul_nonneg (sq_nonneg π) (add_nonneg (add_nonneg hy0 hy1) hy2)),
      mul_nonneg hF (mul_nonneg (sq_nonneg π) hy2),
      mul_nonneg hκm.le (mul_nonneg (sq_nonneg π) hy2)]
  have hD2 : 0 ≤ D + π ^ 2 * r2 := by positivity
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hκm]
  calc (lam * K + x) * (D + π ^ 2 * r2) * κm = ((lam * K + x) * κm) * (D + π ^ 2 * r2) := by ring
    _ ≤ (K * D) * (D + π ^ 2 * r2) := mul_le_mul_of_nonneg_right h1 hD2
    _ ≤ (K * D) * ((κm + 1 + F) * (lam + π ^ 2 * (y0 + y1 + y2))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = K * (κm + 1 + F) * (lam + π ^ 2 * (y0 + y1 + y2)) * D := by ring


/-! ## Bounds on the symbol -/

namespace AnisoAdm

variable {lam κm K : ℝ} {κ χ : ℝ → ℝ} (h : AnisoAdm lam κm K κ χ)
include h

/-- Per-angle lower bound for the cut-off profile: Gaussian part minus the cut-off error. -/
theorem inner_lower {S : ℝ} (hS : 0 ≤ S) (hχS : ∀ s, |s| ≤ S → χ s = Real.exp (-s ^ 2))
    (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) (θ : ℝ) :
    π / √(lam * K + π ^ 2 * ξ 2 ^ 2) *
        Real.exp (-(π ^ 2 / (lam * κm + π ^ 2 * ξ 2 ^ 2)) *
          (etaX A ξ * Real.cos θ + etaY A ξ * Real.sin θ) ^ 2) -
      Real.exp (-S ^ 2 / 2) * (π / √(lam * κm / 2 + π ^ 2 * ξ 2 ^ 2) *
        Real.exp (-(π ^ 2 / (lam * K + 2 * (π ^ 2 * ξ 2 ^ 2))) *
          (etaX A ξ * Real.cos θ + etaY A ξ * Real.sin θ) ^ 2)) ≤
      ∫ s : ℝ, χ s * sProfile lam κ A ξ θ s := by
  set a : ℝ := etaX A ξ * Real.cos θ + etaY A ξ * Real.sin θ with ha
  set x : ℝ := π ^ 2 * ξ 2 ^ 2 with hx
  set L : ℝ := lam * κ θ with hLdef
  have hL : 0 < L := h.L_pos θ
  have hx0 : 0 ≤ x := by positivity
  have hpi := Real.pi_pos
  set ε : ℝ := Real.exp (-S ^ 2 / 2) with hε
  have hG : ∀ s, sProfile lam κ A ξ θ s =
      √(π / L) * Real.exp (-π ^ 2 * (a + s * ξ 2) ^ 2 / L) := fun s => rfl
  have hGc : Continuous fun s => sProfile lam κ A ξ θ s := by
    unfold sProfile; fun_prop
  have hGb := sProfile_le (lam := lam) (κ := κ) A ξ hL
  -- integrability
  have hint : ∀ p : ℝ, 0 < p →
      Integrable fun s => Real.exp (-p * s ^ 2) * sProfile lam κ A ξ θ s := by
    intro p hp
    refine ((integrable_exp_neg_mul_sq hp).mul_const (√(π / L))).mono'
      ((by fun_prop : Continuous fun s : ℝ => Real.exp (-p * s ^ 2)).mul hGc).aestronglyMeasurable
      (Filter.Eventually.of_forall fun s => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (sProfile_nonneg _ _ _ _ _ _))]
    exact mul_le_mul_of_nonneg_left (hGb s) (Real.exp_pos _).le
  have hint1 := hint 1 one_pos
  have hint2 := hint (1 / 2) (by norm_num)
  have hintχ : Integrable fun s => χ s * sProfile lam κ A ξ θ s := by
    refine hint1.mono' (h.χ_cont.mul hGc).aestronglyMeasurable
      (Filter.Eventually.of_forall fun s => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h.χ_nonneg s)
      (sProfile_nonneg _ _ _ _ _ _))]
    have := h.χ_le s
    simpa using mul_le_mul_of_nonneg_right this (sProfile_nonneg lam κ A ξ θ s)
  -- pointwise
  have hpt : ∀ s, Real.exp (-1 * s ^ 2) * sProfile lam κ A ξ θ s -
      ε * (Real.exp (-(1 / 2) * s ^ 2) * sProfile lam κ A ξ θ s) ≤
      χ s * sProfile lam κ A ξ θ s := by
    intro s
    have hG0 := sProfile_nonneg lam κ A ξ θ s
    have key : Real.exp (-1 * s ^ 2) - ε * Real.exp (-(1 / 2) * s ^ 2) ≤ χ s := by
      by_cases hs : |s| ≤ S
      · rw [hχS s hs]
        have : 0 ≤ ε * Real.exp (-(1 / 2) * s ^ 2) := by positivity
        have e : Real.exp (-1 * s ^ 2) = Real.exp (-s ^ 2) := by ring_nf
        linarith
      · replace hs := not_le.mp hs
        have hss : S ^ 2 ≤ s ^ 2 := by
          rw [← sq_abs s]; exact pow_le_pow_left₀ hS hs.le 2
        have : Real.exp (-1 * s ^ 2) ≤ ε * Real.exp (-(1 / 2) * s ^ 2) := by
          rw [hε, ← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
        linarith [h.χ_nonneg s]
    nlinarith [mul_le_mul_of_nonneg_right key hG0]
  have hmono : ∫ s : ℝ, (Real.exp (-1 * s ^ 2) * sProfile lam κ A ξ θ s -
      ε * (Real.exp (-(1 / 2) * s ^ 2) * sProfile lam κ A ξ θ s)) ≤
      ∫ s : ℝ, χ s * sProfile lam κ A ξ θ s :=
    integral_mono (hint1.sub (hint2.const_mul ε)) hintχ hpt
  rw [integral_sub hint1 (hint2.const_mul ε), MeasureTheory.integral_const_mul] at hmono
  -- closed forms
  have hc1 : ∫ s : ℝ, Real.exp (-1 * s ^ 2) * sProfile lam κ A ξ θ s =
      π / √(L + x) * Real.exp (-π ^ 2 * a ^ 2 / (L + x)) := by
    have hs := gaussian_s_integral_coef one_pos hL a (ξ 2)
    simp_rw [hG, mul_left_comm (Real.exp (-1 * _ ^ 2)) (√(π / L))]
    rw [MeasureTheory.integral_const_mul, hs]
    have hsq : √(π / L) * √(π * L / (1 * L + π ^ 2 * ξ 2 ^ 2)) = π / √(L + x) := by
      rw [← Real.sqrt_mul (by positivity), hx, one_mul,
        show π / L * (π * L / (L + π ^ 2 * ξ 2 ^ 2)) = π ^ 2 / (L + π ^ 2 * ξ 2 ^ 2) by
          field_simp,
        Real.sqrt_div (by positivity), Real.sqrt_sq hpi.le]
    rw [← mul_assoc, hsq, hx, one_mul]; congr 2; ring
  have hc2 : ∫ s : ℝ, Real.exp (-(1 / 2) * s ^ 2) * sProfile lam κ A ξ θ s =
      π / √(L / 2 + x) * Real.exp (-π ^ 2 * a ^ 2 / (L + 2 * x)) := by
    have hs := gaussian_s_integral_coef (p := 1 / 2) (by norm_num) hL a (ξ 2)
    simp_rw [hG, mul_left_comm (Real.exp (-(1 / 2) * _ ^ 2)) (√(π / L))]
    rw [MeasureTheory.integral_const_mul, hs]
    have hsq : √(π / L) * √(π * L / (1 / 2 * L + π ^ 2 * ξ 2 ^ 2)) = π / √(L / 2 + x) := by
      rw [← Real.sqrt_mul (by positivity), hx,
        show π / L * (π * L / (1 / 2 * L + π ^ 2 * ξ 2 ^ 2)) = π ^ 2 / (L / 2 + π ^ 2 * ξ 2 ^ 2) by
          field_simp,
        Real.sqrt_div (by positivity), Real.sqrt_sq hpi.le]
    rw [← mul_assoc, hsq, hx]; congr 2; field_simp
  rw [hc1, hc2] at hmono
  refine le_trans ?_ hmono
  -- compare with the κ-free bounds
  have hKL : L ≤ lam * K := mul_le_mul_of_nonneg_left (h.κ_hi θ) h.lam_pos.le
  have hmL : lam * κm ≤ L := mul_le_mul_of_nonneg_left (h.κ_lo θ) h.lam_pos.le
  have hmpos : 0 < lam * κm := mul_pos h.lam_pos h.κm_pos
  have e1 : π / √(lam * K + x) ≤ π / √(L + x) :=
    div_le_div_of_nonneg_left hpi.le (Real.sqrt_pos.2 (by linarith))
      (Real.sqrt_le_sqrt (by linarith))
  have e2 : Real.exp (-(π ^ 2 / (lam * κm + x)) * a ^ 2) ≤ Real.exp (-π ^ 2 * a ^ 2 / (L + x)) := by
    refine Real.exp_le_exp.2 ?_
    have : π ^ 2 * a ^ 2 / (L + x) ≤ π ^ 2 / (lam * κm + x) * a ^ 2 := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    have e : -π ^ 2 * a ^ 2 / (L + x) = -(π ^ 2 * a ^ 2 / (L + x)) := by ring
    rw [e]; linarith
  have e3 : π / √(L / 2 + x) ≤ π / √(lam * κm / 2 + x) :=
    div_le_div_of_nonneg_left hpi.le (Real.sqrt_pos.2 (by linarith))
      (Real.sqrt_le_sqrt (by linarith))
  have e4 : Real.exp (-π ^ 2 * a ^ 2 / (L + 2 * x)) ≤
      Real.exp (-(π ^ 2 / (lam * K + 2 * x)) * a ^ 2) := by
    refine Real.exp_le_exp.2 ?_
    have : π ^ 2 / (lam * K + 2 * x) * a ^ 2 ≤ π ^ 2 * a ^ 2 / (L + 2 * x) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    have e : -π ^ 2 * a ^ 2 / (L + 2 * x) = -(π ^ 2 * a ^ 2 / (L + 2 * x)) := by ring
    rw [e]; linarith
  have hε0 : 0 ≤ ε := (Real.exp_pos _).le
  have p1 := mul_le_mul e1 e2 (Real.exp_pos _).le (by positivity)
  have p2 := mul_le_mul e3 e4 (Real.exp_pos _).le (by positivity)
  have p3 := mul_le_mul_of_nonneg_left p2 hε0
  linarith

/-- **Symbol lower bound for the cut-off anisotropic family**, uniform over every `ξ ∈ ℝ³`,
once the cut-off radius `S` satisfies `6 π e K e^{-S²/2} ≤ κ_min`. -/
theorem symbol_lower {S : ℝ} (hS : 0 ≤ S) (hχS : ∀ s, |s| ≤ S → χ s = Real.exp (-s ^ 2))
    (hSbig : 6 * π * Real.exp 1 * K * Real.exp (-S ^ 2 / 2) ≤ κm)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) :
    π / (Real.exp 1 * √(K * (κm + 1 + frobSq A) / κm * (lam + π ^ 2 * ‖ξ‖ ^ 2))) ≤
      anisoSymbol lam κ χ A ξ := by
  have hpi := Real.pi_pos
  have hlam := h.lam_pos
  have hκm := h.κm_pos
  have hK := h.κm_le_K
  have hKpos : 0 < K := hκm.trans_le hK
  set x : ℝ := π ^ 2 * ξ 2 ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  set ε : ℝ := Real.exp (-S ^ 2 / 2) with hε
  set B : ℝ := π ^ 2 / (lam * κm + x) with hB
  set B' : ℝ := π ^ 2 / (lam * K + 2 * x) with hB'
  have hBpos : 0 ≤ B := by positivity
  have hB'pos : 0 ≤ B' := by positivity
  set ex : ℝ := etaX A ξ
  set ey : ℝ := etaY A ξ
  set r2 : ℝ := ex ^ 2 + ey ^ 2 with hr2
  have hr0 : 0 ≤ r2 := by positivity
  set c1 : ℝ := π / √(lam * K + x) with hc1
  set c2 : ℝ := π / √(lam * κm / 2 + x) with hc2
  have hc10 : 0 ≤ c1 := by positivity
  have hc20 : 0 ≤ c2 := by positivity
  have hε0 : 0 ≤ ε := (Real.exp_pos _).le
  set g1 : ℝ → ℝ := fun θ => Real.exp (-B * (ex * Real.cos θ + ey * Real.sin θ) ^ 2) with hg1
  set g2 : ℝ → ℝ := fun θ => Real.exp (-B' * (ex * Real.cos θ + ey * Real.sin θ) ^ 2) with hg2
  have hg1c : Continuous g1 := by rw [hg1]; fun_prop
  have hg2c : Continuous g2 := by rw [hg2]; fun_prop
  -- integrate the per-angle bound
  have hmono : ∫ θ in (0 : ℝ)..(2 * π), (c1 * g1 θ - ε * (c2 * g2 θ)) ≤
      anisoSymbol lam κ χ A ξ := by
    refine intervalIntegral.integral_mono_on (by positivity)
      (((continuous_const.mul hg1c).sub (continuous_const.mul
        (continuous_const.mul hg2c))).intervalIntegrable (μ := volume) _ _)
      (h.intervalIntegrable_inner A ξ) (fun θ _ => ?_)
    have := h.inner_lower hS hχS A ξ θ
    simpa only [hg1, hg2, hc1, hc2, neg_mul] using this
  have hI1 : IntervalIntegrable (fun θ => c1 * g1 θ) volume 0 (2 * π) :=
    (continuous_const.mul hg1c).intervalIntegrable _ _
  have hI2 : IntervalIntegrable (fun θ => ε * (c2 * g2 θ)) volume 0 (2 * π) :=
    (continuous_const.mul (continuous_const.mul hg2c)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hI1 hI2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hmono
  -- angular bounds
  have hlow : 2 / (Real.exp 1 * √(1 + B * r2)) ≤ ∫ θ in (0 : ℝ)..(2 * π), g1 θ :=
    angular_gaussian_rotated_lower hBpos ex ey
  have hup : ∫ θ in (0 : ℝ)..(2 * π), g2 θ ≤ 3 * π / √(1 + B' * r2) := by
    have hrot := integral_rotate (fun u => Real.exp (-B' * u ^ 2)) ex ey
    have hrot' : ∫ θ in (0 : ℝ)..(2 * π), g2 θ =
        ∫ θ in (0 : ℝ)..(2 * π), Real.exp (-B' * (√(ex ^ 2 + ey ^ 2) * Real.cos θ) ^ 2) := hrot
    rw [hrot']
    have hf : (fun θ : ℝ => Real.exp (-B' * (√(ex ^ 2 + ey ^ 2) * Real.cos θ) ^ 2)) =
        fun θ => Real.exp (-(B' * r2) * Real.cos θ ^ 2) := by
      funext θ; rw [mul_pow, Real.sq_sqrt (by positivity), ← hr2]; ring_nf
    rw [hf]
    exact angular_gaussian_upper (by positivity)
  -- constants
  have herr := alg_err hlam hκm hK hx0 hr0 hε0 hSbig
  have hmain := alg_main (lam := lam) (κm := κm) (K := K) (x := x) (r2 := r2) (F := frobSq A)
    (y0 := ξ 0 ^ 2) (y1 := ξ 1 ^ 2) (y2 := ξ 2 ^ 2) hlam hκm hK (by positivity) (by positivity)
    (by positivity) rfl hr0 (by unfold frobSq; positivity) (eta_sq_le A ξ)
  rw [norm_sq_E3]
  set M : ℝ := π / (Real.exp 1 * (√(lam * K + x) * √(1 + B * r2))) with hM
  have hu : 0 < √(lam * K + x) * √(1 + B * r2) := by
    have : 0 < lam * K + x := by positivity
    positivity
  have h1 : π / (Real.exp 1 * √(K * (κm + 1 + frobSq A) / κm *
      (lam + π ^ 2 * (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2)))) ≤ M :=
    div_le_div_of_nonneg_left hpi.le (by positivity)
      (mul_le_mul_of_nonneg_left hmain (Real.exp_pos 1).le)
  have h2 : c1 * (2 / (Real.exp 1 * √(1 + B * r2))) = 2 * M := by
    rw [hc1, hM]; field_simp
  have h3 : c1 * (2 / (Real.exp 1 * √(1 + B * r2))) ≤ c1 * ∫ θ in (0 : ℝ)..(2 * π), g1 θ :=
    mul_le_mul_of_nonneg_left hlow hc10
  have h4 : ε * (c2 * ∫ θ in (0 : ℝ)..(2 * π), g2 θ) ≤ ε * (c2 * (3 * π / √(1 + B' * r2))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hup hc20) hε0
  have h5 : ε * (c2 * (3 * π / √(1 + B' * r2))) ≤ M := by
    simpa only [hc2, hM, hB, hB'] using herr
  linarith

end AnisoAdm

/-! ## The operator and the headline -/

/-- **Frozen anisotropic normal operator with slope cut-off `χ`:**
`N f (z) = ∫_0^{2π} ∫_ℝ ∫_ℝ χ(s) e^{-λ κ(θ) t²} f (z + t (A(cos θ, sin θ), s)) dt ds dθ`. -/
def anisoNormalOp (lam : ℝ) (κ χ : ℝ → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (f : E3 → ℂ) (z : E3) :
    ℂ :=
  genOp (anisoWeight lam κ χ) (anisoDir A) f z

namespace AnisoAdm

variable {lam κm K : ℝ} {κ χ : ℝ → ℝ} (h : AnisoAdm lam κm K κ χ)
include h

/-- Plancherel form: `⟨f, N f⟩ = ∫ σ(ξ) ‖𝓕 f ξ‖² dξ` with the real symbol `anisoSymbol`. -/
theorem quadratic_form_eq (A : Matrix (Fin 2) (Fin 2) ℝ) (f : 𝓢(E3, ℂ)) :
    ∫ z, conj (f z) * anisoNormalOp lam κ χ A f z =
      ((∫ ξ, anisoSymbol lam κ χ A ξ * ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 : ℝ) : ℂ) := by
  unfold anisoNormalOp
  rw [gen_quadratic_form_eq h.weight_nonneg h.continuous_weight h.integrable_weight
    (continuous_anisoDir A) f, ← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [h.genSymbol_eq A ξ]; push_cast; rfl

theorem integrable_symbol_mul (A : Matrix (Fin 2) (Fin 2) ℝ) (f : 𝓢(E3, ℂ)) :
    Integrable fun ξ => anisoSymbol lam κ χ A ξ * ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 := by
  have h1 := (integrable_genSymbol_mul h.weight_nonneg h.continuous_weight h.integrable_weight
    (continuous_anisoDir A) f).re
  refine h1.congr (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [h.genSymbol_eq A ξ]
  rw [← Complex.ofReal_mul]
  exact RCLike.ofReal_re _

/-- **BR-9b-1: fixed-`λ` `H^{-1/2}`-type ellipticity of the anisotropic frozen operator with a
slope cut-off.** For one fixed `λ > 0`, any continuous `κ` with `0 < κ_min ≤ κ ≤ K`, any frame
`A`, and any continuous cut-off `χ` with `0 ≤ χ ≤ e^{-s²}`, `χ = e^{-s²}` on `|s| ≤ S` and
`6 π e K e^{-S²/2} ≤ κ_min`: for every Schwartz `f`, `⟨f, N f⟩` is real and
`π / (e √(K (κ_min + 1 + ‖A‖²_F) / κ_min)) ∫ ‖𝓕 f ξ‖² / √(λ + π² ‖ξ‖²) ≤ ⟨f, N f⟩`. -/
theorem aniso_normal_op_elliptic {S : ℝ} (hS : 0 ≤ S)
    (hχS : ∀ s, |s| ≤ S → χ s = Real.exp (-s ^ 2))
    (hSbig : 6 * π * Real.exp 1 * K * Real.exp (-S ^ 2 / 2) ≤ κm)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (f : 𝓢(E3, ℂ)) :
    (∫ z, conj (f z) * anisoNormalOp lam κ χ A f z).im = 0 ∧
    π / (Real.exp 1 * √(K * (κm + 1 + frobSq A) / κm)) *
        ∫ ξ, ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / √(lam + π ^ 2 * ‖ξ‖ ^ 2) ≤
      (∫ z, conj (f z) * anisoNormalOp lam κ χ A f z).re := by
  rw [h.quadratic_form_eq A f, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, ?_⟩
  have hκm := h.κm_pos
  have hKpos : 0 < K := hκm.trans_le h.κm_le_K
  have hQ : 0 ≤ K * (κm + 1 + frobSq A) / κm := by unfold frobSq; positivity
  rw [← MeasureTheory.integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ξ => by positivity)
    (h.integrable_symbol_mul A f) (Filter.Eventually.of_forall fun ξ => ?_)
  have hs := h.symbol_lower hS hχS hSbig A ξ
  have hn : 0 ≤ ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 := by positivity
  have hl : 0 < lam + π ^ 2 * ‖ξ‖ ^ 2 := by have := h.lam_pos; positivity
  calc π / (Real.exp 1 * √(K * (κm + 1 + frobSq A) / κm)) *
        (‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / √(lam + π ^ 2 * ‖ξ‖ ^ 2))
      = π / (Real.exp 1 * √(K * (κm + 1 + frobSq A) / κm * (lam + π ^ 2 * ‖ξ‖ ^ 2))) *
          ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 := by
        rw [Real.sqrt_mul hQ]; field_simp
    _ ≤ anisoSymbol lam κ χ A ξ * ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 := mul_le_mul_of_nonneg_right hs hn

/-- The same with the `H^{-1/2}` weight `(λ² + ‖2πξ‖²)^{-1/2}` (physical frequency), `λ ≥ 1`. -/
theorem aniso_normal_op_Hminushalf (hlam1 : 1 ≤ lam) {S : ℝ} (hS : 0 ≤ S)
    (hχS : ∀ s, |s| ≤ S → χ s = Real.exp (-s ^ 2))
    (hSbig : 6 * π * Real.exp 1 * K * Real.exp (-S ^ 2 / 2) ≤ κm)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (f : 𝓢(E3, ℂ)) :
    π / (Real.exp 1 * √(K * (κm + 1 + frobSq A) / κm)) *
        ∫ ξ, ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / √(lam ^ 2 + ‖(2 * π) • ξ‖ ^ 2) ≤
      (∫ z, conj (f z) * anisoNormalOp lam κ χ A f z).re := by
  have hlam0 : 0 < lam := by linarith
  refine le_trans ?_ (h.aniso_normal_op_elliptic hS hχS hSbig A f).2
  have hint : Integrable fun ξ => ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / √(lam + π ^ 2 * ‖ξ‖ ^ 2) := by
    refine ((integrable_norm_sq_fourier f).div_const (√lam)).mono' ?_ ?_
    · have hFc : Continuous (𝓕 (f : E3 → ℂ)) := by
        rw [← SchwartzMap.fourier_coe]; exact (𝓕 f).continuous
      exact (Continuous.div (hFc.norm.pow 2) (Real.continuous_sqrt.comp
        (continuous_const.add (continuous_const.mul ((continuous_norm (E := E3)).pow 2))))
        fun ξ => ne_of_gt (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg hlam0
          (mul_nonneg (sq_nonneg π) (sq_nonneg _))))).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun ξ => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 hlam0)
        (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖ξ‖, Real.pi_pos]))
  have hκm := h.κm_pos
  have hKpos : 0 < K := hκm.trans_le h.κm_le_K
  refine mul_le_mul_of_nonneg_left ?_ (by unfold frobSq; positivity)
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ξ => by positivity) hint
    (Filter.Eventually.of_forall fun ξ => ?_)
  have hD : lam + π ^ 2 * ‖ξ‖ ^ 2 ≤ lam ^ 2 + ‖(2 * π) • ξ‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow]
    nlinarith [sq_nonneg ‖ξ‖, Real.pi_pos]
  have hpos : 0 < √(lam + π ^ 2 * ‖ξ‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  exact div_le_div_of_nonneg_left (by positivity) hpos (Real.sqrt_le_sqrt hD)

end AnisoAdm

/-! ## Explicit cut-off radius and a `C_c^∞` cut-off -/

/-- **Explicit threshold:** any `S ≥ √(2 log (6 π e K / κ_min))` satisfies the cut-off condition. -/
theorem cutoff_threshold {κm K S : ℝ} (hκm : 0 < κm) (hK : 0 < K)
    (hS : √(2 * Real.log (6 * π * Real.exp 1 * K / κm)) ≤ S) :
    6 * π * Real.exp 1 * K * Real.exp (-S ^ 2 / 2) ≤ κm := by
  have hpi := Real.pi_pos
  set R : ℝ := 6 * π * Real.exp 1 * K / κm with hR
  have hRpos : 0 < R := by positivity
  have hS0 : 0 ≤ S := (Real.sqrt_nonneg _).trans hS
  have hlog : Real.log R ≤ S ^ 2 / 2 := by
    rcases le_total (Real.log R) 0 with hl | hl
    · have : 0 ≤ S ^ 2 / 2 := by positivity
      linarith
    · have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hS 2
      rw [Real.sq_sqrt (by positivity)] at h2
      linarith
  have hexp : Real.exp (-S ^ 2 / 2) ≤ R⁻¹ := by
    rw [← Real.exp_log hRpos, ← Real.exp_neg]
    exact Real.exp_le_exp.2 (by linarith)
  have hR' : 6 * π * Real.exp 1 * K * R⁻¹ = κm := by rw [hR]; field_simp
  calc 6 * π * Real.exp 1 * K * Real.exp (-S ^ 2 / 2) ≤ 6 * π * Real.exp 1 * K * R⁻¹ :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = κm := hR'

/-- The bump `1` on `[-S, S]`, `0` outside `(-2S, 2S)`, smooth. -/
def slopeBump {S : ℝ} (hS : 0 < S) : ContDiffBump (0 : ℝ) := ⟨S, 2 * S, hS, by linarith⟩

/-- **A `C_c^∞` slope cut-off:** `χ_S(s) = e^{-s²} · bump_S(s)`. -/
def gaussCutoff {S : ℝ} (hS : 0 < S) (s : ℝ) : ℝ := Real.exp (-s ^ 2) * slopeBump hS s

theorem gaussCutoff_contDiff {S : ℝ} (hS : 0 < S) {n : ℕ∞} : ContDiff ℝ n (gaussCutoff hS) :=
  ((Real.contDiff_exp.comp (contDiff_id.pow 2).neg)).mul (slopeBump hS).contDiff

theorem gaussCutoff_hasCompactSupport {S : ℝ} (hS : 0 < S) : HasCompactSupport (gaussCutoff hS) :=
  (slopeBump hS).hasCompactSupport.mul_left

theorem gaussCutoff_eq_zero {S : ℝ} (hS : 0 < S) {s : ℝ} (hs : 2 * S ≤ |s|) :
    gaussCutoff hS s = 0 := by
  unfold gaussCutoff
  rw [(slopeBump hS).zero_of_le_dist (by simpa [slopeBump, Real.dist_eq] using hs), mul_zero]

theorem gaussCutoff_eq {S : ℝ} (hS : 0 < S) {s : ℝ} (hs : |s| ≤ S) :
    gaussCutoff hS s = Real.exp (-s ^ 2) := by
  unfold gaussCutoff
  rw [(slopeBump hS).one_of_mem_closedBall (by simpa [slopeBump, Real.dist_eq] using hs), mul_one]

/-- `κ`, `χ = gaussCutoff` satisfy the standing hypotheses. -/
theorem anisoAdm_gaussCutoff {lam κm K : ℝ} {κ : ℝ → ℝ} (hlam : 0 < lam) (hκc : Continuous κ)
    (hκm : 0 < κm) (hlo : ∀ θ, κm ≤ κ θ) (hhi : ∀ θ, κ θ ≤ K) {S : ℝ} (hS : 0 < S) :
    AnisoAdm lam κm K κ (gaussCutoff hS) where
  lam_pos := hlam
  κ_cont := hκc
  κm_pos := hκm
  κ_lo := hlo
  κ_hi := hhi
  χ_cont := (gaussCutoff_contDiff hS (n := 0)).continuous
  χ_nonneg _ := mul_nonneg (Real.exp_pos _).le (slopeBump hS).nonneg
  χ_le _ := mul_le_of_le_one_right (Real.exp_pos _).le (slopeBump hS).le_one

/-- **BR-9b-1 with an explicit `C_c^∞` cut-off.** With `S` the explicit threshold (and `S > 0`),
the compactly supported smooth cut-off `gaussCutoff` (support in `[-2S, 2S]`) gives the fixed-`λ`
ellipticity estimate. -/
theorem aniso_cutoff_normal_op_elliptic {lam κm K : ℝ} {κ : ℝ → ℝ} (hlam : 0 < lam)
    (hκc : Continuous κ) (hκm : 0 < κm) (hlo : ∀ θ, κm ≤ κ θ) (hhi : ∀ θ, κ θ ≤ K) {S : ℝ}
    (hS : 0 < S) (hSth : √(2 * Real.log (6 * π * Real.exp 1 * K / κm)) ≤ S)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (f : 𝓢(E3, ℂ)) :
    (∫ z, conj (f z) * anisoNormalOp lam κ (gaussCutoff hS) A f z).im = 0 ∧
    π / (Real.exp 1 * √(K * (κm + 1 + frobSq A) / κm)) *
        ∫ ξ, ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / √(lam + π ^ 2 * ‖ξ‖ ^ 2) ≤
      (∫ z, conj (f z) * anisoNormalOp lam κ (gaussCutoff hS) A f z).re :=
  (anisoAdm_gaussCutoff hlam hκc hκm hlo hhi hS).aniso_normal_op_elliptic hS.le
    (fun _ hs => gaussCutoff_eq hS hs)
    (cutoff_threshold hκm (hκm.trans_le ((hlo 0).trans (hhi 0))) hSth) A f

end MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D
