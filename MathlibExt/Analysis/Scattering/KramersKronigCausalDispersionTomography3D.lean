/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Kramers–Kronig causal dispersion tomography

Board side-work rung K4. A passive dispersive medium is described by a **causal real response
kernel** `g` (`IsCausalKernel`: `g ∈ L¹ ∩ L²(ℝ)`, `g = 0` on `t < 0`) and its susceptibility
`χ(z) = ∫ g(t) e^{izt} dt` (`susc`), permittivity `ε = 1 + χ`. This is the Hardy class in which
the Kramers–Kronig relations hold: `χ` is bounded and holomorphic on the upper half-plane.

## Main results

* **Paley–Wiener (causal ⇒ analytic):** `differentiableOn_susc` (holomorphic on `Im z > 0`),
  `norm_susc_le` (`‖χ(z)‖ ≤ ‖g‖₁` on `Im z ≥ 0`), `susc_tendsto_zero` (`χ → 0` uniformly as
  `Im z → ∞`), `susc_neg` (reality `χ(-ω) = conj χ(ω)`).
* **Kramers–Kronig relations** in Fourier-multiplier form (`IsKKPair u v`: `u = 𝓗 v` with
  `𝓗 = ℱ ∘ sign ∘ ℱ⁻¹`, the `L²` definition of the Hilbert transform): `kramersKronig`
  (`Re χ = 𝓗 Im χ` for causal `g`), `isKKPair_iff_causal` (Titchmarsh: on real `L¹ ∩ L²`
  kernels the KK relations hold **iff** `g = 0` a.e. on `t < 0`),
  `causal_iff_evenPart_eq_sign_mul_oddPart` (time-domain form), `IsKKPair.unique_left/right`
  (each of `Re χ`, `Im χ` determines the other).
* **Passivity:** `IsPassive` (`Im χ(ω) ≥ 0` for `ω ≥ 0`, equivalently `Im ε ≥ 0`),
  `IsPassive.mul_im_nonneg`, closure under mixtures; Debye `a/(γ - iz)` and Lorentz
  `Aν/((γ - iz)² + ν²)` closed forms (`susc_debye`, `susc_lorentz`) are causal kernels and passive.
* **Spectral recovery:** `susc_eq_of_im_susc_eq` (attenuation spectrum on `ω > 0` alone fixes `χ`
  everywhere), `susc_eq_of_re_susc_eq` (phase/refraction spectrum alone), `eLpNorm_re_susc_eq_im`
  and `eLpNorm_re_sub_eq_im_sub` (KK energy equipartition / `L²` stability with constant `1`).
* **3D tomography:** fields `G : ℝ³ → ℝ → ℝ` of causal kernels, contrast `η(y, z)`;
  `contrast_eq_of_attenuation_eq`, `contrast_eq_of_phase_eq` (pointwise spectra), and the headline
  `contrast_ae_eq_of_absorptionData_eq`: the absorptive part `(A(ω, ξ) - conj A(ω, -ξ))/(2i)` of
  multi-frequency Born data for all `ω > 0`, `ξ ∈ ℝ³` determines the complex dispersive contrast
  `η(y, z)` for a.e. `y` and every complex `z`; `separable_hyps` shows its hypotheses are met.

## Scope notes

The principal-value form `Re χ(ω) = (1/π) PV ∫ Im χ(ω')/(ω' - ω) dω'` is not proved here; the
Hilbert transform is used in its Fourier-multiplier (`L²`) form. Band-limited spectral data (a
finite frequency window) are not treated.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D

open MeasureTheory FourierTransform Filter Topology Complex Set
open scoped ComplexConjugate RealInnerProductSpace SchwartzMap

/-! ## Section 1. `L¹ ∩ L²` Fourier uniqueness on a finite-dimensional real inner product space -/

section FourierUniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- On `L¹ ∩ L²` the Fourier integral agrees a.e. with the `L²` Fourier transform. -/
theorem fourier_ae_eq_fourier_toLp {f : E → ℂ} (h₁ : Integrable f volume)
    (h₂ : MemLp f 2 volume) :
    𝓕 f =ᵐ[volume] (𝓕 (h₂.toLp f) : Lp ℂ 2 (volume : Measure E)) := by
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_inner (𝕜 := ℝ)) h₁
  apply ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable
    ((Lp.memLp _).locallyIntegrable (by norm_num))
  intro g hg hgc
  let φ := (hgc.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg)
  have hflip : (innerₗ E).flip = innerₗ E := by
    ext x y; exact real_inner_comm x y
  have hswap : ∫ x, 𝓕 f x * φ x = ∫ x, f x * (𝓕 φ) x := by
    have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip
      (μ := (volume : Measure E)) (ν := (volume : Measure E)) (L := innerₗ E)
      (ContinuousLinearMap.mul ℂ ℂ) Real.continuous_fourierChar
      (continuous_inner (𝕜 := ℝ)) h₁ φ.integrable
    rw [hflip] at h
    simp_rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    simpa only [ContinuousLinearMap.mul_apply', VectorFourier.fourierIntegral,
      innerₗ_apply_apply] using h
  have hd := congrArg (fun T : TemperedDistribution E ℂ => T φ)
    (Lp.fourier_toTemperedDistribution_eq (h₂.toLp f))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply, smul_eq_mul]
    at hd
  calc (∫ x, g x • 𝓕 f x)
      = ∫ x, 𝓕 f x * φ x := by congr with x; rw [Complex.real_smul, mul_comm]; rfl
    _ = ∫ x, f x * 𝓕 φ x := hswap
    _ = ∫ x, 𝓕 φ x * h₂.toLp f x := by
        apply integral_congr_ae
        filter_upwards [h₂.coeFn_toLp] with x hx
        rw [hx, mul_comm]
    _ = ∫ x, g x • (𝓕 (h₂.toLp f) : Lp ℂ 2 (volume : Measure E)) x := by
        rw [hd]; simp only [Complex.real_smul]; rfl

/-- **Fourier uniqueness on `L¹ ∩ L²`.** Two `L¹ ∩ L²` functions with the same Fourier integral at
every frequency agree almost everywhere. -/
theorem ae_eq_of_fourier_eq {f g : E → ℂ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hg₁ : Integrable g volume) (hg₂ : MemLp g 2 volume) (h : ∀ w, 𝓕 f w = 𝓕 g w) :
    f =ᵐ[volume] g := by
  have hL : (𝓕 (hf₂.toLp f) : Lp ℂ 2 (volume : Measure E)) = 𝓕 (hg₂.toLp g) := by
    apply Lp.ext
    filter_upwards [fourier_ae_eq_fourier_toLp hf₁ hf₂, fourier_ae_eq_fourier_toLp hg₁ hg₂]
      with w h1 h2
    rw [← h1, ← h2, h w]
  have hT : hf₂.toLp f = hg₂.toLp g := (Lp.fourierTransformₗᵢ E ℂ).injective hL
  filter_upwards [hf₂.coeFn_toLp, hg₂.coeFn_toLp, Lp.ext_iff.mp hT] with x h1 h2 h3
  rw [← h1, ← h2, h3]

end FourierUniqueness

/-! ## Section 2. The frequency transform `ℱh(ω) = ∫ h(t) e^{iωt} dt` on the line -/

section LineTransform

/-- The physicists' time-to-frequency transform `ℱh(ω) = ∫ h(t) e^{iωt} dt`. -/
def freqTransform (h : ℝ → ℂ) (ω : ℝ) : ℂ := ∫ t : ℝ, h t * cexp (I * ω * t)

theorem freqTransform_eq_fourier (h : ℝ → ℂ) (ω : ℝ) :
    freqTransform h ω = 𝓕 h (-(ω / (2 * Real.pi))) := by
  rw [Real.fourier_real_eq_integral_exp_smul, freqTransform]
  congr 1 with t
  rw [smul_eq_mul, mul_comm]
  congr 2
  push_cast
  field_simp

/-- **Fourier uniqueness for `ℱ`.** -/
theorem ae_eq_of_freqTransform_eq {f g : ℝ → ℂ} (hf₁ : Integrable f) (hf₂ : MemLp f 2)
    (hg₁ : Integrable g) (hg₂ : MemLp g 2) (h : ∀ ω, freqTransform f ω = freqTransform g ω) :
    f =ᵐ[volume] g := by
  refine ae_eq_of_fourier_eq hf₁ hf₂ hg₁ hg₂ fun w => ?_
  have := h (-(2 * Real.pi * w))
  rw [freqTransform_eq_fourier, freqTransform_eq_fourier] at this
  have hw : -(-(2 * Real.pi * w) / (2 * Real.pi)) = w := by field_simp
  rwa [hw] at this

end LineTransform

/-! ## Section 3. Causal kernels, the susceptibility, and its upper-half-plane extension -/

section Susceptibility

/-- **The pinned class (Hardy-space data).** A causal real response kernel: `g ∈ L¹ ∩ L²(ℝ)`, real,
vanishing for `t < 0`. Its susceptibility `χ = ℱg` is then the boundary value of a bounded
holomorphic function on the upper half-plane (`differentiableOn_susc`, `norm_susc_le`), the
`H^∞ ∩ H²` class in which the Kramers–Kronig relations hold. -/
structure IsCausalKernel (g : ℝ → ℝ) : Prop where
  integrable : Integrable g
  memLp_two : MemLp g 2
  causal : ∀ t < 0, g t = 0

/-- The susceptibility `χ(z) = ∫ g(t) e^{izt} dt`, for complex frequency `z`. -/
def susc (g : ℝ → ℝ) (z : ℂ) : ℂ := ∫ t : ℝ, (g t : ℂ) * cexp (I * z * t)

theorem susc_ofReal (g : ℝ → ℝ) (ω : ℝ) : susc g ω = freqTransform (fun t => (g t : ℂ)) ω := rfl

theorem norm_cexp_I_mul (z : ℂ) (t : ℝ) : ‖cexp (I * z * t)‖ = Real.exp (-(z.im * t)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]

theorem norm_cexp_I_mul_ofReal (ω t : ℝ) : ‖cexp (I * (ω : ℂ) * t)‖ = 1 := by
  rw [norm_cexp_I_mul]; simp

theorem aestronglyMeasurable_integrand {g : ℝ → ℝ} (hg : AEStronglyMeasurable g) (z : ℂ) :
    AEStronglyMeasurable (fun t : ℝ => (g t : ℂ) * cexp (I * z * t)) := by
  refine (Complex.continuous_ofReal.comp_aestronglyMeasurable hg).mul ?_
  exact (Continuous.cexp (by fun_prop)).aestronglyMeasurable

/-- Pointwise domination of the integrand on the closed upper half-plane. -/
theorem norm_integrand_le {g : ℝ → ℝ} (hc : ∀ t < 0, g t = 0) {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) :
    ‖(g t : ℂ) * cexp (I * z * t)‖ ≤ |g t| := by
  rw [norm_mul, norm_cexp_I_mul, Complex.norm_real, Real.norm_eq_abs]
  rcases lt_or_ge t 0 with ht | ht
  · simp [hc t ht]
  · calc |g t| * Real.exp (-(z.im * t)) ≤ |g t| * 1 := by
          gcongr
          rw [Real.exp_le_one_iff]
          nlinarith
      _ = |g t| := mul_one _

theorem integrable_integrand {g : ℝ → ℝ} (hg : IsCausalKernel g) {z : ℂ} (hz : 0 ≤ z.im) :
    Integrable (fun t : ℝ => (g t : ℂ) * cexp (I * z * t)) :=
  Integrable.mono' hg.integrable.abs (aestronglyMeasurable_integrand hg.integrable.1 z)
    (ae_of_all _ (norm_integrand_le hg.causal hz))

theorem integrable_integrand_ofReal {g : ℝ → ℝ} (hg : Integrable g) (ω : ℝ) :
    Integrable (fun t : ℝ => (g t : ℂ) * cexp (I * (ω : ℂ) * t)) := by
  refine Integrable.mono' hg.abs (aestronglyMeasurable_integrand hg.1 ω) (ae_of_all _ fun t => ?_)
  rw [norm_mul, norm_cexp_I_mul_ofReal, Complex.norm_real, Real.norm_eq_abs, mul_one]

/-- **Boundedness on the closed upper half-plane:** `‖χ(z)‖ ≤ ‖g‖₁` for `Im z ≥ 0`. -/
theorem norm_susc_le {g : ℝ → ℝ} (hg : IsCausalKernel g) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖susc g z‖ ≤ ∫ t, |g t| :=
  norm_integral_le_of_norm_le hg.integrable.abs (ae_of_all _ (norm_integrand_le hg.causal hz))

/-- **Reality condition** `χ(-ω) = conj χ(ω)` on the real axis (real kernel). -/
theorem susc_neg (g : ℝ → ℝ) (ω : ℝ) : susc g (-ω : ℝ) = conj (susc g ω) := by
  rw [susc, susc, ← integral_conj]
  congr 1 with t
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp [map_mul]

theorem im_susc_neg (g : ℝ → ℝ) (ω : ℝ) : (susc g (-ω : ℝ)).im = -(susc g ω).im := by
  rw [susc_neg, Complex.conj_im]

theorem re_susc_neg (g : ℝ → ℝ) (ω : ℝ) : (susc g (-ω : ℝ)).re = (susc g ω).re := by
  rw [susc_neg, Complex.conj_re]

theorem im_susc_zero (g : ℝ → ℝ) : (susc g ((0 : ℝ) : ℂ)).im = 0 := by
  have h := im_susc_neg g 0
  rw [neg_zero] at h
  linarith

end Susceptibility

/-! ## Section 4. Even/odd parts and the Kramers–Kronig relations (Fourier-multiplier form) -/

section KramersKronig

/-- Even part `g_e(t) = (g(t) + g(-t))/2`. -/
def evenPart (g : ℝ → ℝ) (t : ℝ) : ℝ := (g t + g (-t)) / 2

/-- Odd part `g_o(t) = (g(t) - g(-t))/2`. -/
def oddPart (g : ℝ → ℝ) (t : ℝ) : ℝ := (g t - g (-t)) / 2

theorem integrable_comp_neg {g : ℝ → ℝ} (hg : Integrable g) : Integrable fun t => g (-t) :=
  hg.comp_neg

theorem memLp_comp_neg {g : ℝ → ℝ} (hg : MemLp g 2) : MemLp (fun t => g (-t)) 2 :=
  hg.comp_measurePreserving (Measure.measurePreserving_neg volume)

theorem integrable_evenPart {g : ℝ → ℝ} (hg : Integrable g) : Integrable (evenPart g) :=
  (hg.add (integrable_comp_neg hg)).div_const 2

theorem integrable_oddPart {g : ℝ → ℝ} (hg : Integrable g) : Integrable (oddPart g) :=
  (hg.sub (integrable_comp_neg hg)).div_const 2

theorem memLp_evenPart {g : ℝ → ℝ} (hg : MemLp g 2) : MemLp (evenPart g) 2 := by
  have : evenPart g = fun t => (2 : ℝ)⁻¹ * (g + fun t => g (-t)) t := by
    funext t; simp only [evenPart, Pi.add_apply]; ring
  rw [this]; exact (hg.add (memLp_comp_neg hg)).const_mul _

theorem memLp_oddPart {g : ℝ → ℝ} (hg : MemLp g 2) : MemLp (oddPart g) 2 := by
  have : oddPart g = fun t => (2 : ℝ)⁻¹ * (g - fun t => g (-t)) t := by
    funext t; simp only [oddPart, Pi.sub_apply]; ring
  rw [this]; exact (hg.sub (memLp_comp_neg hg)).const_mul _

theorem integral_comp_neg_freq (g : ℝ → ℝ) (ω : ℝ) :
    ∫ t : ℝ, (g (-t) : ℂ) * cexp (I * ω * t) = conj (susc g ω) := by
  rw [← susc_neg, susc]
  rw [← integral_neg_eq_self]
  congr 1 with t
  rw [neg_neg]
  congr 2
  push_cast; ring

/-- **Real part = transform of the even part** (any real `g ∈ L¹`). -/
theorem re_susc_eq (g : ℝ → ℝ) (hg : Integrable g) (ω : ℝ) :
    ((susc g ω).re : ℂ) = freqTransform (fun t => (evenPart g t : ℂ)) ω := by
  rw [Complex.re_eq_add_conj, ← integral_comp_neg_freq, susc, freqTransform,
    ← integral_add (integrable_integrand_ofReal hg ω) (integrable_integrand_ofReal hg.comp_neg ω),
    ← integral_div]
  congr 1 with t
  simp only [evenPart]
  push_cast; ring

/-- **Imaginary part = transform of the odd part** (any real `g ∈ L¹`): `i·Im χ = ℱ g_o`. -/
theorem im_susc_eq (g : ℝ → ℝ) (hg : Integrable g) (ω : ℝ) :
    I * (susc g ω).im = freqTransform (fun t => (oddPart g t : ℂ)) ω := by
  rw [Complex.im_eq_sub_conj, ← integral_comp_neg_freq, susc, freqTransform,
    ← integral_sub (integrable_integrand_ofReal hg ω) (integrable_integrand_ofReal hg.comp_neg ω)]
  have h2 : I * ((∫ t : ℝ, ((g t : ℂ) * cexp (I * ω * t) - (g (-t) : ℂ) * cexp (I * ω * t))) /
      (2 * I)) =
      (∫ t : ℝ, ((g t : ℂ) * cexp (I * ω * t) - (g (-t) : ℂ) * cexp (I * ω * t))) / 2 := by
    field_simp
  rw [h2, ← integral_div]
  congr 1 with t
  simp only [oddPart]
  push_cast; ring

/-- **Causality ⇔ `g_e = sign · g_o`** (off `t = 0`): the time-domain form of Kramers–Kronig. -/
theorem causal_iff_evenPart_eq_sign_mul_oddPart (g : ℝ → ℝ) :
    (∀ t < 0, g t = 0) ↔ ∀ t ≠ 0, evenPart g t = Real.sign t * oddPart g t := by
  constructor
  · intro hc t ht
    rcases lt_or_gt_of_ne ht with h | h
    · rw [Real.sign_of_neg h, evenPart, oddPart, hc t h]; ring
    · rw [Real.sign_of_pos h, evenPart, oddPart, hc (-t) (by linarith)]; ring
  · intro h t ht
    have := h t ht.ne
    rw [Real.sign_of_neg ht, evenPart, oddPart] at this
    linarith

theorem measurable_realSign : Measurable Real.sign := by
  unfold Real.sign
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const)

theorem abs_sign_mul_le (h : ℝ → ℝ) (t : ℝ) : |Real.sign t * h t| ≤ |h t| := by
  rw [abs_mul]
  calc |Real.sign t| * |h t| ≤ 1 * |h t| := by
        gcongr
        rcases Real.sign_apply_eq t with hs | hs | hs <;> simp [hs]
    _ = |h t| := one_mul _

theorem integrable_sign_mul {h : ℝ → ℝ} (hh : Integrable h) :
    Integrable fun t => Real.sign t * h t :=
  Integrable.mono' hh.abs (measurable_realSign.aestronglyMeasurable.mul hh.aestronglyMeasurable)
    (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact abs_sign_mul_le h t)

theorem memLp_sign_mul {h : ℝ → ℝ} (hh : MemLp h 2) : MemLp (fun t => Real.sign t * h t) 2 :=
  hh.mono (measurable_realSign.aestronglyMeasurable.mul hh.aestronglyMeasurable)
    (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact abs_sign_mul_le h t)

theorem ae_ne_zero : ∀ᵐ t : ℝ, t ≠ 0 := by
  rw [ae_iff]
  simp

/-- **Hilbert pair, Fourier-multiplier form.** `u = 𝓗 v`: there is a real time kernel
`h ∈ L¹ ∩ L²` with `i v = ℱ h` and `u = ℱ (sign · h)`; i.e. `𝓗` is the Fourier multiplier
`-i sign` (the `L²` definition of the Hilbert transform). -/
def IsKKPair (u v : ℝ → ℝ) : Prop :=
  ∃ h : ℝ → ℝ, Integrable h ∧ MemLp h 2 ∧
    (∀ ω, I * v ω = freqTransform (fun t => (h t : ℂ)) ω) ∧
    (∀ ω, (u ω : ℂ) = freqTransform (fun t => ((Real.sign t * h t : ℝ) : ℂ)) ω)

/-- **Kramers–Kronig relations.** For a causal kernel, `Re χ = 𝓗 (Im χ)` on the real axis, with
time kernel `g_o`. -/
theorem kramersKronig {g : ℝ → ℝ} (hg : IsCausalKernel g) :
    IsKKPair (fun ω => (susc g ω).re) (fun ω => (susc g ω).im) := by
  refine ⟨oddPart g, integrable_oddPart hg.integrable, memLp_oddPart hg.memLp_two,
    fun ω => im_susc_eq g hg.integrable ω, fun ω => ?_⟩
  rw [re_susc_eq g hg.integrable ω, freqTransform, freqTransform]
  apply integral_congr_ae
  filter_upwards [ae_ne_zero] with t ht
  rw [(causal_iff_evenPart_eq_sign_mul_oddPart g).mp hg.causal t ht]

end KramersKronig

/-! ## Section 5. Well-posedness of `𝓗`, Titchmarsh converse, and spectral recovery -/

section Recovery

theorem integrable_ofReal {h : ℝ → ℝ} (hh : Integrable h) : Integrable fun t => (h t : ℂ) :=
  hh.ofReal

theorem memLp_ofReal {h : ℝ → ℝ} (hh : MemLp h 2) : MemLp (fun t => (h t : ℂ)) 2 :=
  hh.ofReal

/-- Equal real-kernel transforms force a.e.-equal real kernels. -/
theorem ae_eq_of_freqTransform_ofReal_eq {h₁ h₂ : ℝ → ℝ} (h₁i : Integrable h₁)
    (h₁l : MemLp h₁ 2) (h₂i : Integrable h₂) (h₂l : MemLp h₂ 2)
    (h : ∀ ω, freqTransform (fun t => (h₁ t : ℂ)) ω = freqTransform (fun t => (h₂ t : ℂ)) ω) :
    h₁ =ᵐ[volume] h₂ := by
  filter_upwards [ae_eq_of_freqTransform_eq (integrable_ofReal h₁i) (memLp_ofReal h₁l)
    (integrable_ofReal h₂i) (memLp_ofReal h₂l) h] with t ht
  exact_mod_cast ht

/-- **`𝓗` is well defined (phase from attenuation):** a Hilbert pair's real part is determined by
its imaginary part. -/
theorem IsKKPair.unique_left {u u' v : ℝ → ℝ} (h : IsKKPair u v) (h' : IsKKPair u' v) :
    u = u' := by
  obtain ⟨k, ki, kl, kv, ku⟩ := h
  obtain ⟨k', ki', kl', kv', ku'⟩ := h'
  have hae : k =ᵐ[volume] k' :=
    ae_eq_of_freqTransform_ofReal_eq ki kl ki' kl' fun ω => by rw [← kv, ← kv']
  funext ω
  have : (u ω : ℂ) = u' ω := by
    rw [ku, ku', freqTransform, freqTransform]
    apply integral_congr_ae
    filter_upwards [hae] with t ht
    rw [ht]
  exact_mod_cast this

/-- **`𝓗` is injective (attenuation from phase):** a Hilbert pair's imaginary part is determined by
its real part. -/
theorem IsKKPair.unique_right {u v v' : ℝ → ℝ} (h : IsKKPair u v) (h' : IsKKPair u v') :
    v = v' := by
  obtain ⟨k, ki, kl, kv, ku⟩ := h
  obtain ⟨k', ki', kl', kv', ku'⟩ := h'
  have hae : (fun t => Real.sign t * k t) =ᵐ[volume] fun t => Real.sign t * k' t :=
    ae_eq_of_freqTransform_ofReal_eq (integrable_sign_mul ki) (memLp_sign_mul kl)
      (integrable_sign_mul ki') (memLp_sign_mul kl') fun ω => by rw [← ku, ← ku']
  have hae' : k =ᵐ[volume] k' := by
    filter_upwards [hae, ae_ne_zero] with t ht ht0
    have hs : Real.sign t ≠ 0 := by
      rcases lt_or_gt_of_ne ht0 with h | h
      · rw [Real.sign_of_neg h]; norm_num
      · rw [Real.sign_of_pos h]; norm_num
    exact mul_left_cancel₀ hs ht
  funext ω
  have : I * (v ω : ℂ) = I * v' ω := by
    rw [kv, kv', freqTransform, freqTransform]
    apply integral_congr_ae
    filter_upwards [hae'] with t ht
    rw [ht]
  exact_mod_cast mul_left_cancel₀ Complex.I_ne_zero this

/-- **Titchmarsh converse (causality from Kramers–Kronig).** If a real kernel `g ∈ L¹ ∩ L²` (no
causality assumed) has `Re χ = 𝓗 (Im χ)` on the real axis, then `g = 0` a.e. on `t < 0`. -/
theorem causal_of_isKKPair {g : ℝ → ℝ} (hgi : Integrable g) (hgl : MemLp g 2)
    (h : IsKKPair (fun ω => (susc g ω).re) (fun ω => (susc g ω).im)) :
    ∀ᵐ t : ℝ, t < 0 → g t = 0 := by
  obtain ⟨k, ki, kl, kv, ku⟩ := h
  have h1 : k =ᵐ[volume] oddPart g :=
    ae_eq_of_freqTransform_ofReal_eq ki kl (integrable_oddPart hgi) (memLp_oddPart hgl)
      fun ω => by rw [← kv, im_susc_eq g hgi]
  have h2 : (fun t => Real.sign t * k t) =ᵐ[volume] evenPart g :=
    ae_eq_of_freqTransform_ofReal_eq (integrable_sign_mul ki) (memLp_sign_mul kl)
      (integrable_evenPart hgi) (memLp_evenPart hgl) fun ω => by rw [← ku, re_susc_eq g hgi]
  filter_upwards [h1, h2] with t ht1 ht2 htneg
  rw [Real.sign_of_neg htneg, ht1] at ht2
  simp only [evenPart, oddPart] at ht2
  linarith

/-- **Kramers–Kronig characterisation of causality** on `L¹ ∩ L²` real kernels (a.e. form). -/
theorem isKKPair_iff_causal {g : ℝ → ℝ} (hgi : Integrable g) (hgl : MemLp g 2) :
    IsKKPair (fun ω => (susc g ω).re) (fun ω => (susc g ω).im) ↔
      ∀ᵐ t : ℝ, t < 0 → g t = 0 := by
  refine ⟨causal_of_isKKPair hgi hgl, fun hc => ?_⟩
  let g' : ℝ → ℝ := fun t => if t < 0 then 0 else g t
  have hgg' : g =ᵐ[volume] g' := by
    filter_upwards [hc] with t ht
    by_cases h : t < 0
    · simp [g', h, ht h]
    · simp [g', h]
  have hc' : IsCausalKernel g' :=
    ⟨hgi.congr hgg', hgl.ae_eq hgg', fun t ht => by simp [g', ht]⟩
  have hs : ∀ z : ℂ, susc g z = susc g' z := fun z => by
    rw [susc, susc]
    apply integral_congr_ae
    filter_upwards [hgg'] with t ht
    rw [ht]
  simpa only [hs] using kramersKronig hc'

/-- Imaginary parts agreeing on `ω > 0` agree on the whole real axis (oddness). -/
theorem im_susc_eq_all {g₁ g₂ : ℝ → ℝ}
    (h : ∀ ω : ℝ, 0 < ω → (susc g₁ ω).im = (susc g₂ ω).im) (ω : ℝ) :
    (susc g₁ ω).im = (susc g₂ ω).im := by
  rcases lt_trichotomy ω 0 with hω | rfl | hω
  · have := h (-ω) (by linarith)
    rw [im_susc_neg, im_susc_neg] at this
    linarith
  · rw [im_susc_zero, im_susc_zero]
  · exact h ω hω

/-- Real parts agreeing on `ω > 0` agree at every `ω ≠ 0` (evenness). -/
theorem re_susc_eq_of_pos {g₁ g₂ : ℝ → ℝ}
    (h : ∀ ω : ℝ, 0 < ω → (susc g₁ ω).re = (susc g₂ ω).re) (ω : ℝ) (hω : ω ≠ 0) :
    (susc g₁ ω).re = (susc g₂ ω).re := by
  rcases lt_or_gt_of_ne hω with hω | hω
  · have := h (-ω) (by linarith)
    rwa [re_susc_neg, re_susc_neg] at this
  · exact h ω hω

/-- Causal kernels agreeing a.e. have the same susceptibility everywhere. -/
theorem susc_eq_of_ae_eq {g₁ g₂ : ℝ → ℝ} (h : g₁ =ᵐ[volume] g₂) (z : ℂ) :
    susc g₁ z = susc g₂ z := by
  rw [susc, susc]
  apply integral_congr_ae
  filter_upwards [h] with t ht
  rw [ht]

/-- **Kernel recovery from the attenuation spectrum.** Two causal kernels whose absorption
spectra `Im χ(ω)` agree for every `ω > 0` are equal a.e. -/
theorem ae_eq_of_im_susc_eq {g₁ g₂ : ℝ → ℝ} (hg₁ : IsCausalKernel g₁) (hg₂ : IsCausalKernel g₂)
    (h : ∀ ω : ℝ, 0 < ω → (susc g₁ ω).im = (susc g₂ ω).im) : g₁ =ᵐ[volume] g₂ := by
  have hodd : oddPart g₁ =ᵐ[volume] oddPart g₂ :=
    ae_eq_of_freqTransform_ofReal_eq (integrable_oddPart hg₁.integrable)
      (memLp_oddPart hg₁.memLp_two) (integrable_oddPart hg₂.integrable)
      (memLp_oddPart hg₂.memLp_two) fun ω => by
        rw [← im_susc_eq g₁ hg₁.integrable, ← im_susc_eq g₂ hg₂.integrable, im_susc_eq_all h]
  filter_upwards [hodd, ae_ne_zero] with t ht ht0
  rcases lt_or_gt_of_ne ht0 with h0 | h0
  · rw [hg₁.causal t h0, hg₂.causal t h0]
  · simp only [oddPart, hg₁.causal (-t) (by linarith), hg₂.causal (-t) (by linarith)] at ht
    linarith

/-- The susceptibility is continuous on the real axis (`g ∈ L¹`). -/
theorem continuous_susc_ofReal {g : ℝ → ℝ} (hg : Integrable g) :
    Continuous fun ω : ℝ => susc g ω := by
  refine continuous_of_dominated (bound := fun t => |g t|)
    (fun ω => aestronglyMeasurable_integrand hg.1 ω) (fun ω => ae_of_all _ fun t => ?_) hg.abs
    (ae_of_all _ fun t => ?_)
  · rw [norm_mul, norm_cexp_I_mul_ofReal, Complex.norm_real, Real.norm_eq_abs, mul_one]
  · exact continuous_const.mul (Continuous.cexp (by fun_prop))

/-- **Kernel recovery from the phase (dispersion) spectrum.** Two causal kernels whose
refractive spectra `Re χ(ω)` agree for every `ω > 0` are equal a.e. -/
theorem ae_eq_of_re_susc_eq {g₁ g₂ : ℝ → ℝ} (hg₁ : IsCausalKernel g₁) (hg₂ : IsCausalKernel g₂)
    (h : ∀ ω : ℝ, 0 < ω → (susc g₁ ω).re = (susc g₂ ω).re) : g₁ =ᵐ[volume] g₂ := by
  have hall : ∀ ω : ℝ, (susc g₁ ω).re = (susc g₂ ω).re := by
    have hc : Continuous fun ω : ℝ => (susc g₁ ω).re - (susc g₂ ω).re :=
      (Complex.continuous_re.comp (continuous_susc_ofReal hg₁.integrable)).sub
        (Complex.continuous_re.comp (continuous_susc_ofReal hg₂.integrable))
    have hz : ∀ ω : ℝ, ω ≠ 0 → (susc g₁ ω).re - (susc g₂ ω).re = 0 := fun ω hω => by
      rw [re_susc_eq_of_pos h ω hω, sub_self]
    have h0 : (susc g₁ ((0 : ℝ) : ℂ)).re - (susc g₂ ((0 : ℝ) : ℂ)).re = 0 := by
      have hlim : Tendsto (fun ω : ℝ => (susc g₁ ω).re - (susc g₂ ω).re) (𝓝[≠] 0)
          (𝓝 ((susc g₁ ((0 : ℝ) : ℂ)).re - (susc g₂ ((0 : ℝ) : ℂ)).re)) :=
        (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have hlim0 : Tendsto (fun ω : ℝ => (susc g₁ ω).re - (susc g₂ ω).re) (𝓝[≠] 0) (𝓝 0) :=
        tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun ω hω => (hz ω hω).symm)
      exact tendsto_nhds_unique hlim hlim0
    intro ω
    by_cases hω : ω = 0
    · subst hω; linarith
    · linarith [hz ω hω]
  have hev : evenPart g₁ =ᵐ[volume] evenPart g₂ :=
    ae_eq_of_freqTransform_ofReal_eq (integrable_evenPart hg₁.integrable)
      (memLp_evenPart hg₁.memLp_two) (integrable_evenPart hg₂.integrable)
      (memLp_evenPart hg₂.memLp_two) fun ω => by
        rw [← re_susc_eq g₁ hg₁.integrable, ← re_susc_eq g₂ hg₂.integrable, hall ω]
  filter_upwards [hev, ae_ne_zero] with t ht ht0
  rcases lt_or_gt_of_ne ht0 with h0 | h0
  · rw [hg₁.causal t h0, hg₂.causal t h0]
  · simp only [evenPart, hg₁.causal (-t) (by linarith), hg₂.causal (-t) (by linarith)] at ht
    linarith

/-- **Full complex dispersion from attenuation alone:** `Im χ` on `ω > 0` determines `χ(z)` at
every `z` of the closed upper half-plane (indeed everywhere `χ` is defined). -/
theorem susc_eq_of_im_susc_eq {g₁ g₂ : ℝ → ℝ} (hg₁ : IsCausalKernel g₁)
    (hg₂ : IsCausalKernel g₂) (h : ∀ ω : ℝ, 0 < ω → (susc g₁ ω).im = (susc g₂ ω).im) (z : ℂ) :
    susc g₁ z = susc g₂ z :=
  susc_eq_of_ae_eq (ae_eq_of_im_susc_eq hg₁ hg₂ h) z

/-- **Full complex dispersion from phase alone:** `Re χ` on `ω > 0` determines `χ(z)` everywhere. -/
theorem susc_eq_of_re_susc_eq {g₁ g₂ : ℝ → ℝ} (hg₁ : IsCausalKernel g₁)
    (hg₂ : IsCausalKernel g₂) (h : ∀ ω : ℝ, 0 < ω → (susc g₁ ω).re = (susc g₂ ω).re) (z : ℂ) :
    susc g₁ z = susc g₂ z :=
  susc_eq_of_ae_eq (ae_eq_of_re_susc_eq hg₁ hg₂ h) z

end Recovery

/-! ## Section 6. Paley–Wiener: causality gives a holomorphic, decaying extension to `Im z > 0` -/

section PaleyWiener

theorem mul_exp_neg_le {a : ℝ} (ha : 0 < a) (t : ℝ) : t * Real.exp (-(a * t)) ≤ 1 / a := by
  have h1 : a * t ≤ Real.exp (a * t) := by linarith [Real.add_one_le_exp (a * t)]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) ha]
  linarith

/-- **Paley–Wiener (causal ⇒ holomorphic):** the susceptibility of a causal kernel is
holomorphic on the open upper half-plane. -/
theorem differentiableOn_susc {g : ℝ → ℝ} (hg : IsCausalKernel g) :
    DifferentiableOn ℂ (susc g) {z : ℂ | 0 < z.im} := by
  intro z hz
  have hz : 0 < z.im := hz
  set δ := z.im / 2 with hδ
  have hδpos : 0 < δ := by positivity
  have hball : Metric.ball z δ ⊆ {w : ℂ | δ < w.im} := by
    intro w hw
    have h1 : |w.im - z.im| < δ := by
      have := Complex.abs_im_le_norm (w - z)
      rw [Metric.mem_ball, dist_eq_norm] at hw
      simp only [Complex.sub_im] at this
      linarith
    simp only [mem_ofPred_eq]
    rw [abs_lt] at h1
    linarith
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun w : ℂ => fun t : ℝ => (g t : ℂ) * cexp (I * w * t))
    (F' := fun w : ℂ => fun t : ℝ => (g t : ℂ) * (cexp (I * w * t) * (I * t)))
    (bound := fun t => |g t| * (1 / δ)) (x₀ := z) (Metric.ball_mem_nhds z hδpos)
    (Eventually.of_forall fun w => aestronglyMeasurable_integrand hg.integrable.1 w)
    (integrable_integrand hg hz.le)
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hg.integrable.1).mul
      ((Continuous.cexp (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable)
    (ae_of_all _ fun t w hw => ?_) (hg.integrable.abs.mul_const _)
    (ae_of_all _ fun t w _ => ?_)
  · exact (key.2.differentiableAt).differentiableWithinAt
  · have hwim : δ < w.im := hball hw
    rw [norm_mul, norm_mul, norm_cexp_I_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    rcases lt_or_ge t 0 with ht | ht
    · simp [hg.causal t ht]
    · rw [abs_of_nonneg ht]
      gcongr
      calc Real.exp (-(w.im * t)) * t ≤ t * Real.exp (-(δ * t)) := by
            rw [mul_comm]; gcongr
        _ ≤ 1 / δ := mul_exp_neg_le hδpos t
  · have h1 : HasDerivAt (fun w : ℂ => I * w * (t : ℂ)) (I * t) w := by
      simpa using ((hasDerivAt_id w).const_mul I).mul_const (t : ℂ)
    exact h1.cexp.const_mul _

/-- Pointwise bound behind the decay: `‖χ(z)‖ ≤ ∫ |g| e^{-y t}` whenever `Im z ≥ y ≥ 0`. -/
theorem norm_susc_le_laplace {g : ℝ → ℝ} (hg : IsCausalKernel g) {y : ℝ} (hy : 0 ≤ y) {z : ℂ}
    (hz : y ≤ z.im) :
    ‖susc g z‖ ≤ ∫ t, |g t| * Real.exp (-(y * max t 0)) := by
  have hb : Integrable fun t => |g t| * Real.exp (-(y * max t 0)) := by
    refine Integrable.mono' hg.integrable.abs ?_ (ae_of_all _ fun t => ?_)
    · exact hg.integrable.abs.aestronglyMeasurable.mul
        (by fun_prop : Continuous _).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (Real.exp_pos _)]
      calc |g t| * Real.exp (-(y * max t 0)) ≤ |g t| * 1 := by
            gcongr; rw [Real.exp_le_one_iff]; nlinarith [le_max_right t 0]
        _ = |g t| := mul_one _
  refine norm_integral_le_of_norm_le hb (ae_of_all _ fun t => ?_)
  rw [norm_mul, norm_cexp_I_mul, Complex.norm_real, Real.norm_eq_abs]
  rcases lt_or_ge t 0 with ht | ht
  · simp [hg.causal t ht]
  · rw [max_eq_left ht]
    gcongr

/-- **Decay at `i∞`:** `χ(z) → 0` uniformly as `Im z → +∞`. -/
theorem susc_tendsto_zero {g : ℝ → ℝ} (hg : IsCausalKernel g) :
    ∀ ε > 0, ∃ Y : ℝ, ∀ z : ℂ, Y ≤ z.im → ‖susc g z‖ ≤ ε := by
  have hlim : Tendsto (fun y : ℝ => ∫ t, |g t| * Real.exp (-(y * max t 0))) atTop (𝓝 0) := by
    have hpt : ∀ᵐ t : ℝ, Tendsto (fun y : ℝ => |g t| * Real.exp (-(y * max t 0))) atTop
        (𝓝 ((fun _ : ℝ => (0 : ℝ)) t)) := by
      filter_upwards [ae_ne_zero] with t ht0
      rcases lt_or_gt_of_ne ht0 with ht | ht
      · simp [hg.causal t ht]
      · have hmul : Tendsto (fun y : ℝ => y * t) atTop atTop := tendsto_id.atTop_mul_const ht
        have he : Tendsto (fun y : ℝ => Real.exp (-(y * max t 0))) atTop (𝓝 0) := by
          rw [max_eq_left ht.le]
          exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hmul)
        simpa using he.const_mul |g t|
    have hbd : ∀ᶠ y in atTop, ∀ᵐ t : ℝ, ‖|g t| * Real.exp (-(y * max t 0))‖ ≤ |g t| :=
      eventually_atTop.2 ⟨0, fun y hy => ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (Real.exp_pos _)]
        calc |g t| * Real.exp (-(y * max t 0)) ≤ |g t| * 1 := by
              gcongr; rw [Real.exp_le_one_iff]; nlinarith [le_max_right t 0]
          _ = |g t| := mul_one _⟩
    have hd := tendsto_integral_filter_of_dominated_convergence (fun t => |g t|)
      (Eventually.of_forall fun y =>
        (hg.integrable.abs.aestronglyMeasurable.mul
          (by fun_prop : Continuous fun t : ℝ => Real.exp (-(y * max t 0))).aestronglyMeasurable))
      hbd hg.integrable.abs hpt
    simpa using hd
  intro ε hε
  obtain ⟨Y, hY⟩ := eventually_atTop.1 ((hlim.eventually (ge_mem_nhds hε)))
  refine ⟨max Y 0, fun z hz => ?_⟩
  exact (norm_susc_le_laplace hg (le_max_right Y 0) hz).trans (hY _ (le_max_left Y 0))

end PaleyWiener

/-! ## Section 7. Passivity and the Debye / Lorentz oscillator witnesses -/

section Passivity

/-- **Passive medium:** absorption `Im χ(ω) ≥ 0` at every non-negative real frequency. -/
def IsPassive (g : ℝ → ℝ) : Prop := ∀ ω : ℝ, 0 ≤ ω → 0 ≤ (susc g ω).im

/-- Relative permittivity `ε(z) = 1 + χ(z)`. -/
def permittivity (g : ℝ → ℝ) (z : ℂ) : ℂ := 1 + susc g z

theorem im_permittivity (g : ℝ → ℝ) (z : ℂ) : (permittivity g z).im = (susc g z).im := by
  simp [permittivity]

/-- Passivity is exactly `Im ε(ω) ≥ 0` for `ω ≥ 0`. -/
theorem isPassive_iff_im_permittivity (g : ℝ → ℝ) :
    IsPassive g ↔ ∀ ω : ℝ, 0 ≤ ω → 0 ≤ (permittivity g ω).im := by
  simp only [IsPassive, im_permittivity]

/-- On the whole real axis passivity reads `ω · Im χ(ω) ≥ 0` (reality condition). -/
theorem IsPassive.mul_im_nonneg {g : ℝ → ℝ} (hg : IsPassive g) (ω : ℝ) :
    0 ≤ ω * (susc g ω).im := by
  rcases le_or_gt 0 ω with hω | hω
  · exact mul_nonneg hω (hg ω hω)
  · have h := hg (-ω) (by linarith)
    rw [im_susc_neg] at h
    nlinarith

theorem susc_add_ofReal {g₁ g₂ : ℝ → ℝ} (h₁ : Integrable g₁) (h₂ : Integrable g₂) (ω : ℝ) :
    susc (g₁ + g₂) ω = susc g₁ ω + susc g₂ ω := by
  rw [susc, susc, susc, ← integral_add (integrable_integrand_ofReal h₁ ω)
    (integrable_integrand_ofReal h₂ ω)]
  congr 1 with t
  simp only [Pi.add_apply]; push_cast; ring

theorem susc_const_mul (c : ℝ) (g : ℝ → ℝ) (z : ℂ) :
    susc (fun t => c * g t) z = c * susc g z := by
  rw [susc, susc, ← integral_const_mul]
  congr 1 with t
  push_cast; ring

/-- Passive media form a convex cone (mixtures of passive constituents are passive). -/
theorem IsPassive.add {g₁ g₂ : ℝ → ℝ} (h₁ : Integrable g₁) (h₂ : Integrable g₂)
    (p₁ : IsPassive g₁) (p₂ : IsPassive g₂) : IsPassive (g₁ + g₂) := fun ω hω => by
  rw [susc_add_ofReal h₁ h₂, Complex.add_im]
  exact add_nonneg (p₁ ω hω) (p₂ ω hω)

theorem IsPassive.const_mul {g : ℝ → ℝ} (p : IsPassive g) {c : ℝ} (hc : 0 ≤ c) :
    IsPassive fun t => c * g t := fun ω hω => by
  rw [susc_const_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  exact mul_nonneg hc (p ω hω)

/-- Debye relaxation kernel `a e^{-γ t} 1_{t ≥ 0}`. -/
def debyeKernel (a γ : ℝ) : ℝ → ℝ := (Ici 0).indicator fun t => a * Real.exp (-(γ * t))

/-- Lorentz oscillator kernel `A e^{-γ t} sin(ν t) 1_{t ≥ 0}`. -/
def lorentzKernel (A γ ν : ℝ) : ℝ → ℝ :=
  (Ici 0).indicator fun t => A * Real.exp (-(γ * t)) * Real.sin (ν * t)

theorem measurable_debyeKernel (a γ : ℝ) : Measurable (debyeKernel a γ) :=
  (by fun_prop : Continuous fun t : ℝ => a * Real.exp (-(γ * t))).measurable.indicator
    measurableSet_Ici

theorem measurable_lorentzKernel (A γ ν : ℝ) : Measurable (lorentzKernel A γ ν) :=
  (by fun_prop : Continuous fun t : ℝ =>
    A * Real.exp (-(γ * t)) * Real.sin (ν * t)).measurable.indicator measurableSet_Ici

theorem integrable_debyeKernel (a : ℝ) {γ : ℝ} (hγ : 0 < γ) : Integrable (debyeKernel a γ) := by
  rw [debyeKernel, integrable_indicator_iff measurableSet_Ici,
    integrableOn_Ici_iff_integrableOn_Ioi]
  have h : IntegrableOn (fun t => a * Real.exp (-γ * t)) (Ioi 0) :=
    Integrable.const_mul (exp_neg_integrableOn_Ioi 0 hγ) a
  simpa only [neg_mul] using h

theorem debyeKernel_sq (a γ : ℝ) (t : ℝ) :
    debyeKernel a γ t ^ 2 = debyeKernel (a ^ 2) (2 * γ) t := by
  by_cases ht : t ∈ Ici (0 : ℝ)
  · simp only [debyeKernel, indicator_of_mem ht]
    rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
  · simp [debyeKernel, indicator_of_notMem ht]

theorem isCausalKernel_debye (a : ℝ) {γ : ℝ} (hγ : 0 < γ) : IsCausalKernel (debyeKernel a γ) where
  integrable := integrable_debyeKernel a hγ
  memLp_two := by
    rw [memLp_two_iff_integrable_sq (measurable_debyeKernel a γ).aestronglyMeasurable]
    simp_rw [debyeKernel_sq]
    exact integrable_debyeKernel _ (by positivity)
  causal t ht := by simp [debyeKernel, indicator_of_notMem (show t ∉ Ici 0 from not_le.2 ht)]

theorem abs_lorentzKernel_le (A γ ν t : ℝ) : |lorentzKernel A γ ν t| ≤ debyeKernel |A| γ t := by
  by_cases ht : t ∈ Ici (0 : ℝ)
  · simp only [lorentzKernel, debyeKernel, indicator_of_mem ht, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    calc |A| * Real.exp (-(γ * t)) * |Real.sin (ν * t)| ≤ |A| * Real.exp (-(γ * t)) * 1 := by
          gcongr; exact Real.abs_sin_le_one _
      _ = _ := mul_one _
  · simp [lorentzKernel, debyeKernel, indicator_of_notMem ht]

theorem isCausalKernel_lorentz (A : ℝ) {γ : ℝ} (hγ : 0 < γ) (ν : ℝ) :
    IsCausalKernel (lorentzKernel A γ ν) where
  integrable := Integrable.mono' (integrable_debyeKernel |A| hγ)
    (measurable_lorentzKernel A γ ν).aestronglyMeasurable
    (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact abs_lorentzKernel_le A γ ν t)
  memLp_two := by
    rw [memLp_two_iff_integrable_sq (measurable_lorentzKernel A γ ν).aestronglyMeasurable]
    refine Integrable.mono' (integrable_debyeKernel (|A| ^ 2) (by positivity : 0 < 2 * γ))
      ((measurable_lorentzKernel A γ ν).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, ← debyeKernel_sq, abs_pow]
    have h0 : 0 ≤ |lorentzKernel A γ ν t| := abs_nonneg _
    have h1 := abs_lorentzKernel_le A γ ν t
    nlinarith
  causal t ht := by simp [lorentzKernel, indicator_of_notMem (show t ∉ Ici 0 from not_le.2 ht)]

theorem integral_cexp_Ioi_zero {b : ℂ} (hb : b.re < 0) :
    ∫ t in Ioi (0 : ℝ), cexp (b * t) = -1 / b := by
  rw [integral_exp_mul_complex_Ioi hb 0]; simp

theorem susc_indicator (f : ℝ → ℝ) (z : ℂ) :
    susc ((Ici 0).indicator f) z = ∫ t in Ioi (0 : ℝ), (f t : ℂ) * cexp (I * z * t) := by
  rw [susc, ← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
  congr 1 with t
  by_cases ht : t ∈ Ici (0 : ℝ)
  · simp [indicator_of_mem ht]
  · simp [indicator_of_notMem ht]

theorem re_lt_zero_of {z : ℂ} {γ : ℝ} (hγ : 0 < γ) (hz : 0 ≤ z.im) (c : ℝ) :
    (I * z - γ + c * I).re < 0 := by
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  linarith

/-- **Debye closed form:** `χ(z) = a / (γ - i z)` on the closed upper half-plane. -/
theorem susc_debye (a : ℝ) {γ : ℝ} (hγ : 0 < γ) {z : ℂ} (hz : 0 ≤ z.im) :
    susc (debyeKernel a γ) z = a / (γ - I * z) := by
  have hb := re_lt_zero_of hγ hz 0
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at hb
  have hne : (I * z - γ) ≠ 0 := fun h => by simp [h] at hb
  rw [debyeKernel, susc_indicator]
  have : ∀ t : ℝ, ((a * Real.exp (-(γ * t)) : ℝ) : ℂ) * cexp (I * z * t) =
      a * cexp ((I * z - γ) * t) := fun t => by
    push_cast
    rw [mul_assoc, ← Complex.exp_add]; ring_nf
  simp_rw [this]
  rw [integral_const_mul, integral_cexp_Ioi_zero hb]
  have hne' : (γ - I * z : ℂ) ≠ 0 := fun h => hne (by linear_combination -h)
  field_simp
  ring

/-- **Lorentz closed form:** `χ(z) = A ν / ((γ - i z)² + ν²)` on the closed upper half-plane
(`= A ν / (ω₀² - z² - 2iγz)` with `ω₀² = γ² + ν²`). -/
theorem susc_lorentz (A : ℝ) {γ : ℝ} (hγ : 0 < γ) (ν : ℝ) {z : ℂ} (hz : 0 ≤ z.im) :
    susc (lorentzKernel A γ ν) z = A * ν / ((γ - I * z) ^ 2 + ν ^ 2) := by
  have h1 := re_lt_zero_of hγ hz (-ν)
  have h2 := re_lt_zero_of hγ hz ν
  have hn1 : (I * z - γ + ((-ν : ℝ) : ℂ) * I) ≠ 0 := fun h => by
    rw [h, Complex.zero_re] at h1; exact lt_irrefl _ h1
  have hn2 : (I * z - γ + (ν : ℂ) * I) ≠ 0 := fun h => by
    rw [h, Complex.zero_re] at h2; exact lt_irrefl _ h2
  rw [lorentzKernel, susc_indicator]
  have : ∀ t : ℝ, ((A * Real.exp (-(γ * t)) * Real.sin (ν * t) : ℝ) : ℂ) * cexp (I * z * t) =
      A * I / 2 * (cexp ((I * z - γ + ((-ν : ℝ) : ℂ) * I) * t) -
        cexp ((I * z - γ + (ν : ℂ) * I) * t)) := fun t => by
    have e1 : cexp ((I * z - γ + ((-ν : ℝ) : ℂ) * I) * t) =
        cexp (-(γ * t)) * cexp (-((ν : ℂ) * t) * I) * cexp (I * z * t) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : cexp ((I * z - γ + (ν : ℂ) * I) * t) =
        cexp (-(γ * t)) * cexp (((ν : ℂ) * t) * I) * cexp (I * z * t) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    rw [e1, e2]
    push_cast
    rw [Complex.sin]
    ring
  simp_rw [this]
  rw [integral_const_mul, integral_sub (integrableOn_exp_mul_complex_Ioi h1 0)
    (integrableOn_exp_mul_complex_Ioi h2 0), integral_cexp_Ioi_zero h1, integral_cexp_Ioi_zero h2]
  have hden : ((γ : ℂ) - I * z) ^ 2 + (ν : ℂ) ^ 2 =
      (I * z - γ + ((-ν : ℝ) : ℂ) * I) * (I * z - γ + (ν : ℂ) * I) := by
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [hden]
  set a₁ := I * z - γ + ((-ν : ℝ) : ℂ) * I
  set a₂ := I * z - γ + (ν : ℂ) * I
  have hdiff : a₁ - a₂ = -(2 * ν * I) := by simp only [a₁, a₂]; push_cast; ring
  have hfrac : -1 / a₁ - -1 / a₂ = (a₁ - a₂) / (a₁ * a₂) := by field_simp; ring
  rw [hfrac, hdiff]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Debye media with `a ≥ 0` are passive: `Im χ(ω) = a ω / (γ² + ω²)`. -/
theorem isPassive_debye {a : ℝ} (ha : 0 ≤ a) {γ : ℝ} (hγ : 0 < γ) : IsPassive (debyeKernel a γ) :=
  fun ω hω => by
    rw [susc_debye a hγ (by simp), Complex.div_im]
    have hD : ((γ : ℂ) - I * ω).im = -ω := by simp
    rw [hD, Complex.ofReal_im, Complex.ofReal_re, zero_mul, zero_div, zero_sub, mul_neg, neg_div,
      neg_neg]
    have := Complex.normSq_nonneg ((γ : ℂ) - I * ω)
    positivity

/-- Lorentz oscillators with `A ν ≥ 0` are passive: `Im χ(ω) = 2 A ν γ ω / |D(ω)|²`. -/
theorem isPassive_lorentz {A ν : ℝ} (hA : 0 ≤ A) (hν : 0 ≤ ν) {γ : ℝ} (hγ : 0 < γ) :
    IsPassive (lorentzKernel A γ ν) := fun ω hω => by
  rw [susc_lorentz A hγ ν (by simp)]
  rw [Complex.div_im]
  have hD : (((γ : ℂ) - I * ω) ^ 2 + (ν : ℂ) ^ 2).im = -(2 * γ * ω) := by
    simp [sq, Complex.mul_im, Complex.mul_re]; ring
  have hN : ((A : ℂ) * ν).im = 0 := by simp [Complex.mul_im]
  have hR : ((A : ℂ) * ν).re = A * ν := by simp [Complex.mul_re]
  rw [hD, hN, hR, zero_mul, zero_div, zero_sub, mul_neg, neg_div, neg_neg]
  have := Complex.normSq_nonneg (((γ : ℂ) - I * ω) ^ 2 + (ν : ℂ) ^ 2)
  positivity

end Passivity

/-! ## Section 8. 3D causal dispersion tomography -/

section Tomography3D

/-- Physical space `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Dispersive contrast `η(y, z) = χ_y(z)` of a field of causal kernels `G y`. -/
def contrast (G : E3 → ℝ → ℝ) (y : E3) (z : ℂ) : ℂ := susc (G y) z

/-- Born amplitude at frequency `ω` and momentum transfer `ξ`:
`A(ω, ξ) = ∫ η(y, ω) e^{-i⟨y, ξ⟩} dy`. -/
def bornAmp (G : E3 → ℝ → ℝ) (ω : ℝ) (ξ : E3) : ℂ :=
  ∫ y : E3, contrast G y ω * cexp (-(I * ⟪y, ξ⟫))

/-- Absorptive (anti-Hermitian) part of the Born data:
`(A(ω, ξ) - conj A(ω, -ξ)) / (2i)`. -/
def absorptionData (G : E3 → ℝ → ℝ) (ω : ℝ) (ξ : E3) : ℂ :=
  (bornAmp G ω ξ - conj (bornAmp G ω (-ξ))) / (2 * I)

theorem conj_cexp_inner_neg (y ξ : E3) :
    conj (cexp (-(I * ⟪y, -ξ⟫))) = cexp (-(I * ⟪y, ξ⟫)) := by
  rw [← Complex.exp_conj]
  congr 1
  simp [inner_neg_right, map_mul]

/-- The absorptive Born data are the Born data of the absorption map `y ↦ Im η(y, ω)`. -/
theorem absorptionData_eq (G : E3 → ℝ → ℝ) (ω : ℝ) (ξ : E3)
    (hi : Integrable fun y => contrast G y ω) :
    absorptionData G ω ξ = ∫ y : E3, ((contrast G y ω).im : ℂ) * cexp (-(I * ⟪y, ξ⟫)) := by
  have hb : ∀ ζ : E3, Integrable fun y => contrast G y ω * cexp (-(I * ⟪y, ζ⟫)) := fun ζ => by
    refine hi.mul_of_top_left ?_
    refine memLp_top_of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
      (ae_of_all _ fun y => ?_)
    rw [Complex.norm_exp]
    simp
  have hc : conj (bornAmp G ω (-ξ)) = ∫ y : E3, conj (contrast G y ω) * cexp (-(I * ⟪y, ξ⟫)) := by
    rw [bornAmp, ← integral_conj]
    congr 1 with y
    rw [map_mul, conj_cexp_inner_neg]
  have hci : Integrable fun y => conj (contrast G y ω) * cexp (-(I * ⟪y, ξ⟫)) := by
    refine Integrable.mono' hi.norm ?_ (ae_of_all _ fun y => ?_)
    · exact (Complex.continuous_conj.comp_aestronglyMeasurable hi.1).mul
        (Continuous.aestronglyMeasurable (by fun_prop))
    · rw [norm_mul, Complex.norm_conj, Complex.norm_exp]
      simp
  rw [absorptionData, hc, bornAmp, ← integral_sub (hb ξ) hci, ← integral_div]
  congr 1 with y
  rw [Complex.im_eq_sub_conj]
  ring

/-- Born-type transform on `ℝ³` as Mathlib's Fourier integral at `ξ / 2π`. -/
theorem integral_mul_cexp_eq_fourier (f : E3 → ℂ) (ξ : E3) :
    ∫ y : E3, f y * cexp (-(I * ⟪y, ξ⟫)) = 𝓕 f ((2 * Real.pi)⁻¹ • ξ) := by
  rw [Real.fourier_eq']
  congr 1 with y
  rw [smul_eq_mul, mul_comm, inner_smul_right]
  congr 2
  push_cast
  field_simp

/-- **3D attenuation-only dispersion tomography (pointwise data).** If the absorption spectra
`Im η(y, ω)` of two fields of causal kernels agree for all `y` and all `ω > 0`, the complex
dispersive contrasts agree at every point and every complex frequency. -/
theorem contrast_eq_of_attenuation_eq {G₁ G₂ : E3 → ℝ → ℝ} (hc₁ : ∀ y, IsCausalKernel (G₁ y))
    (hc₂ : ∀ y, IsCausalKernel (G₂ y))
    (h : ∀ y, ∀ ω : ℝ, 0 < ω → (contrast G₁ y ω).im = (contrast G₂ y ω).im) (y : E3) (z : ℂ) :
    contrast G₁ y z = contrast G₂ y z :=
  susc_eq_of_im_susc_eq (hc₁ y) (hc₂ y) (h y) z

/-- **3D phase-only dispersion tomography (pointwise data).** -/
theorem contrast_eq_of_phase_eq {G₁ G₂ : E3 → ℝ → ℝ} (hc₁ : ∀ y, IsCausalKernel (G₁ y))
    (hc₂ : ∀ y, IsCausalKernel (G₂ y))
    (h : ∀ y, ∀ ω : ℝ, 0 < ω → (contrast G₁ y ω).re = (contrast G₂ y ω).re) (y : E3) (z : ℂ) :
    contrast G₁ y z = contrast G₂ y z :=
  susc_eq_of_re_susc_eq (hc₁ y) (hc₂ y) (h y) z

/-- Equal imaginary parts at every positive rational frequency give equal imaginary parts at every
real frequency (continuity + oddness). -/
theorem im_susc_eq_of_rat {g₁ g₂ : ℝ → ℝ} (hg₁ : Integrable g₁) (hg₂ : Integrable g₂)
    (h : ∀ q : ℚ, 0 < q → (susc g₁ (q : ℝ)).im = (susc g₂ (q : ℝ)).im) (ω : ℝ) :
    (susc g₁ ω).im = (susc g₂ ω).im := by
  have hall : ∀ q : ℚ, (susc g₁ (q : ℝ)).im = (susc g₂ (q : ℝ)).im := fun q => by
    rcases lt_trichotomy q 0 with hq | rfl | hq
    · have := h (-q) (by linarith)
      rw [Rat.cast_neg, im_susc_neg, im_susc_neg] at this
      linarith
    · rw [Rat.cast_zero, im_susc_zero, im_susc_zero]
    · exact h q hq
  have hext := Continuous.ext_on (Rat.denseRange_cast (𝕜 := ℝ))
    (Complex.continuous_im.comp (continuous_susc_ofReal hg₁))
    (Complex.continuous_im.comp (continuous_susc_ofReal hg₂))
    (by rintro _ ⟨q, rfl⟩; exact hall q)
  exact congrFun hext ω

/-- **3D causal dispersion tomography from absorptive Born data (headline).** Let `G₁, G₂` be
fields of causal kernels on `ℝ³` whose contrasts are, at each frequency, in `L¹(ℝ³)` with
absorption map in `L²(ℝ³)`. If the absorptive parts of their multi-frequency Born data agree for
every `ω > 0` and every momentum transfer `ξ ∈ ℝ³`, then for a.e. `y ∈ ℝ³` the full complex
dispersive contrasts agree at every complex frequency: `η₁(y, z) = η₂(y, z)`. -/
theorem contrast_ae_eq_of_absorptionData_eq {G₁ G₂ : E3 → ℝ → ℝ}
    (hc₁ : ∀ y, IsCausalKernel (G₁ y)) (hc₂ : ∀ y, IsCausalKernel (G₂ y))
    (hi₁ : ∀ ω : ℝ, Integrable fun y => contrast G₁ y ω)
    (hi₂ : ∀ ω : ℝ, Integrable fun y => contrast G₂ y ω)
    (hl₁ : ∀ ω : ℝ, MemLp (fun y => ((contrast G₁ y ω).im : ℂ)) 2)
    (hl₂ : ∀ ω : ℝ, MemLp (fun y => ((contrast G₂ y ω).im : ℂ)) 2)
    (hdata : ∀ ω : ℝ, 0 < ω → ∀ ξ : E3, absorptionData G₁ ω ξ = absorptionData G₂ ω ξ) :
    ∀ᵐ y : E3, ∀ z : ℂ, contrast G₁ y z = contrast G₂ y z := by
  have him_int : ∀ (G : E3 → ℝ → ℝ) (ω : ℝ), (Integrable fun y => contrast G y ω) →
      Integrable fun y => ((contrast G y ω).im : ℂ) := fun G ω hi =>
    Integrable.mono' hi.norm (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (Complex.continuous_im.comp_aestronglyMeasurable hi.1))
      (ae_of_all _ fun y => by simpa using Complex.abs_im_le_norm (contrast G y ω))
  have hω : ∀ ω : ℝ, 0 < ω →
      ∀ᵐ y : E3, (contrast G₁ y ω).im = (contrast G₂ y ω).im := fun ω hpos => by
    have hae := ae_eq_of_fourier_eq (him_int G₁ ω (hi₁ ω)) (hl₁ ω) (him_int G₂ ω (hi₂ ω)) (hl₂ ω)
      fun w => by
        have := hdata ω hpos ((2 * Real.pi) • w)
        rw [absorptionData_eq G₁ ω _ (hi₁ ω), absorptionData_eq G₂ ω _ (hi₂ ω),
          integral_mul_cexp_eq_fourier, integral_mul_cexp_eq_fourier, smul_smul,
          inv_mul_cancel₀ (by positivity), one_smul] at this
        exact this
    filter_upwards [hae] with y hy
    exact_mod_cast hy
  have hq : ∀ᵐ y : E3, ∀ q : ℚ, 0 < q →
      (contrast G₁ y (q : ℝ)).im = (contrast G₂ y (q : ℝ)).im := by
    rw [ae_all_iff]
    intro q
    by_cases hq : (0 : ℚ) < q
    · filter_upwards [hω q (by exact_mod_cast hq)] with y hy _
      exact hy
    · exact ae_of_all _ fun y h => absurd h hq
  filter_upwards [hq] with y hy z
  refine susc_eq_of_im_susc_eq (hc₁ y) (hc₂ y) (fun ω _ => ?_) z
  exact im_susc_eq_of_rat (hc₁ y).integrable (hc₂ y).integrable hy ω

/-- Separable dispersive contrast `G(y, t) = ρ(y) g(t)` (spatial profile times a causal
dispersion law). -/
def separableField (ρ : E3 → ℝ) (g : ℝ → ℝ) : E3 → ℝ → ℝ := fun y t => ρ y * g t

theorem contrast_separable (ρ : E3 → ℝ) (g : ℝ → ℝ) (y : E3) (z : ℂ) :
    contrast (separableField ρ g) y z = ρ y * susc g z :=
  susc_const_mul (ρ y) g z

theorem isCausalKernel_separable {g : ℝ → ℝ} (hg : IsCausalKernel g) (ρ : E3 → ℝ) (y : E3) :
    IsCausalKernel (separableField ρ g y) where
  integrable := hg.integrable.const_mul (ρ y)
  memLp_two := hg.memLp_two.const_mul (ρ y)
  causal t ht := by simp [separableField, hg.causal t ht]

/-- **Nonvacuity of the headline hypotheses:** every separable field with `ρ ∈ L¹ ∩ L²(ℝ³)` and a
causal dispersion law `g` satisfies the integrability hypotheses of
`contrast_ae_eq_of_absorptionData_eq`. -/
theorem separable_hyps {ρ : E3 → ℝ} (hρ₁ : Integrable ρ) (hρ₂ : MemLp ρ 2) {g : ℝ → ℝ}
    (hg : IsCausalKernel g) :
    (∀ y, IsCausalKernel (separableField ρ g y)) ∧
      (∀ ω : ℝ, Integrable fun y => contrast (separableField ρ g) y ω) ∧
      (∀ ω : ℝ, MemLp (fun y => ((contrast (separableField ρ g) y ω).im : ℂ)) 2) := by
  refine ⟨isCausalKernel_separable hg ρ, fun ω => ?_, fun ω => ?_⟩
  · simp_rw [contrast_separable]
    exact hρ₁.ofReal.mul_const _
  · simp_rw [contrast_separable, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero]
    have := (hρ₂.ofReal : MemLp (fun y => (ρ y : ℂ)) 2).mul_const (((susc g ω).im : ℝ) : ℂ)
    refine this.ae_eq (ae_of_all _ fun y => ?_)
    push_cast; ring

end Tomography3D

/-! ## Section 9. Kramers–Kronig energy equipartition and `L²` stability -/

section Stability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Plancherel on `L¹ ∩ L²`:** `‖𝓕 f‖₂ = ‖f‖₂`. -/
theorem eLpNorm_fourier_eq {f : E → ℂ} (h₁ : Integrable f volume) (h₂ : MemLp f 2 volume) :
    eLpNorm (𝓕 f) 2 volume = eLpNorm f 2 volume := by
  rw [eLpNorm_congr_ae (fourier_ae_eq_fourier_toLp h₁ h₂),
    ← eLpNorm_congr_ae h₂.coeFn_toLp]
  have h := Lp.norm_fourier_eq (h₂.toLp f)
  rw [Lp.norm_def, Lp.norm_def] at h
  exact (ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_lt_top _).ne (Lp.eLpNorm_lt_top _).ne).mp h

theorem freqTransform_neg_two_pi_mul (h : ℝ → ℂ) (w : ℝ) :
    freqTransform h (-(2 * Real.pi * w)) = 𝓕 h w := by
  rw [freqTransform_eq_fourier]
  field_simp

/-- For a causal kernel `|g_e| = |g_o|` a.e. -/
theorem abs_evenPart_ae_eq {g : ℝ → ℝ} (hc : ∀ t < 0, g t = 0) :
    ∀ᵐ t : ℝ, ‖(evenPart g t : ℂ)‖ = ‖(oddPart g t : ℂ)‖ := by
  filter_upwards [ae_ne_zero] with t ht
  rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    (causal_iff_evenPart_eq_sign_mul_oddPart g).mp hc t ht, abs_mul]
  rcases lt_or_gt_of_ne ht with h | h
  · rw [Real.sign_of_neg h]; simp
  · rw [Real.sign_of_pos h]; simp

/-- **Kramers–Kronig energy equipartition:** for a causal kernel the refractive and absorptive
spectra carry the same `L²` energy, `‖Re χ‖₂ = ‖Im χ‖₂` (frequency rescaled by `-2π`). -/
theorem eLpNorm_re_susc_eq_im {g : ℝ → ℝ} (hg : IsCausalKernel g) :
    eLpNorm (fun w : ℝ => ((susc g (-(2 * Real.pi * w) : ℝ)).re : ℂ)) 2 volume =
      eLpNorm (fun w : ℝ => ((susc g (-(2 * Real.pi * w) : ℝ)).im : ℂ)) 2 volume := by
  have hre : (fun w : ℝ => ((susc g (-(2 * Real.pi * w) : ℝ)).re : ℂ)) =
      𝓕 (fun t => (evenPart g t : ℂ)) := by
    funext w
    rw [re_susc_eq g hg.integrable, freqTransform_neg_two_pi_mul]
  have him : (fun w : ℝ => ((susc g (-(2 * Real.pi * w) : ℝ)).im : ℂ)) =
      fun w => -I * 𝓕 (fun t => (oddPart g t : ℂ)) w := by
    funext w
    rw [← freqTransform_neg_two_pi_mul, ← im_susc_eq g hg.integrable, ← mul_assoc]
    simp
  have hsm : (fun w => -I * 𝓕 (fun t => (oddPart g t : ℂ)) w) =
      (-I) • 𝓕 (fun t => (oddPart g t : ℂ)) := rfl
  rw [hre, him, hsm, eLpNorm_const_smul,
    eLpNorm_fourier_eq (integrable_ofReal (integrable_evenPart hg.integrable))
      (memLp_ofReal (memLp_evenPart hg.memLp_two)),
    eLpNorm_fourier_eq (integrable_ofReal (integrable_oddPart hg.integrable))
      (memLp_ofReal (memLp_oddPart hg.memLp_two))]
  have hI : ‖-I‖ₑ = 1 := by
    rw [eNorm_neg, ← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one]
  rw [hI, one_mul]
  exact eLpNorm_congr_norm_ae (integrable_ofReal (integrable_evenPart hg.integrable)).1
    (integrable_ofReal (integrable_oddPart hg.integrable)).1 (abs_evenPart_ae_eq hg.causal)

/-- **`L²` stability of the KK reconstruction:** the phase-spectrum error equals the
attenuation-spectrum error, `‖Re χ₁ - Re χ₂‖₂ = ‖Im χ₁ - Im χ₂‖₂`. -/
theorem eLpNorm_re_sub_eq_im_sub {g₁ g₂ : ℝ → ℝ} (hg₁ : IsCausalKernel g₁)
    (hg₂ : IsCausalKernel g₂) :
    eLpNorm (fun w : ℝ => (((susc g₁ (-(2 * Real.pi * w) : ℝ)).re -
        (susc g₂ (-(2 * Real.pi * w) : ℝ)).re : ℝ) : ℂ)) 2 volume =
      eLpNorm (fun w : ℝ => (((susc g₁ (-(2 * Real.pi * w) : ℝ)).im -
        (susc g₂ (-(2 * Real.pi * w) : ℝ)).im : ℝ) : ℂ)) 2 volume := by
  have hd : IsCausalKernel (g₁ - g₂) :=
    ⟨hg₁.integrable.sub hg₂.integrable, hg₁.memLp_two.sub hg₂.memLp_two,
      fun t ht => by simp [hg₁.causal t ht, hg₂.causal t ht]⟩
  have hs : ∀ ω : ℝ, susc (g₁ - g₂) ω = susc g₁ ω - susc g₂ ω := fun ω => by
    rw [sub_eq_add_neg, susc_add_ofReal hg₁.integrable hg₂.integrable.neg]
    have := susc_const_mul (-1) g₂ ω
    simp only [neg_mul, one_mul, Complex.ofReal_neg, Complex.ofReal_one] at this
    rw [show (-g₂) = fun t => -g₂ t from rfl, this, ← sub_eq_add_neg]
  have := eLpNorm_re_susc_eq_im hd
  simp only [hs, Complex.sub_re, Complex.sub_im] at this
  exact this

end Stability

end MathlibExt.Analysis.Scattering.KramersKronigCausalDispersionTomography3D
