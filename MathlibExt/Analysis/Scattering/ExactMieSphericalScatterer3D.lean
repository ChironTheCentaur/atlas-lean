/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Exact Radial (Mie) Spherical Scatterers in `ℝ³`

Track G, rung G2. Radially symmetric contrasts `η(x) = f(‖x‖)` on
`ℝ³ = EuclideanSpace ℝ (Fin 3)` (the `R3` of `HelmholtzVolumeScattering`).

## Main results

1. **Spherical-sinc radial Fourier transform** (`integral_radial_exp`, `fourier_radial`): for every
   measurable `f : ℝ → ℂ` with `x ↦ f ‖x‖` integrable on `ℝ³` and every `ξ ∈ ℝ³`,
   `∫ f(‖x‖) e^{-i⟨x,ξ⟩} dx = 4π ∫₀^∞ r² f(r) sinc(‖ξ‖ r) dr`. Proved by slicing
   `ℝ³ = ℝ × ℝ²`, polar coordinates in the slice, the substitution `r = √(t² + s²)`, Fubini, and a
   reflection taking `ξ` to the first axis.
2. **Exact uniform-sphere Born formula** (`integral_ball_exp`, `fourier_indicator_ball`,
   `born_farField_uniformSphere`): `∫_{B(0,R)} e^{-i⟨x,ξ⟩} dx = Φ_R(‖ξ‖)` with the Rayleigh–Gans
   form factor `Φ_R(q) = 4π (sin qR − qR cos qR)/q³` (`4πR³/3` at `q = 0`); the first-Born far
   field of `η = c 1_{B(0,R)}` is `c Φ_R(|k| ‖ω − θ‖)`.
3. **Closed-form radial inversion** (`radialFT_inversion`): the order-`1/2` Hankel (spherical-sinc)
   transform `F(q) = 4π ∫₀^∞ s² f(s) sinc(2π q s) ds` is its own inverse: for continuous
   integrable radial `η` with integrable `𝓕 η`, `f(r) = 4π ∫₀^∞ q² F(q) sinc(2π r q) dq` for all
   `r ≥ 0`.
4. **Exact s-wave Mie solution** (`mie_swave_exact`): closed-form interior/exterior coefficients of
   the `l = 0` partial wave for the uniform sphere `η = c 1_{B(0,R)}`, `c > −1`: radial Helmholtz
   equations on both sides, `C¹` matching at `R`, uniqueness, outgoing exterior field and the
   unitarity `|S₀| = 1`; the denominator never vanishes (`mieDen_ne_zero`).
5. **Mie → Born** (`hasDerivAt_mieB_born`): the exact s-wave amplitude `B(c)` has
   `B(0) = 0` and `B'(0) = ∫₀^R sin²(k s) ds`, the first Born s-wave amplitude.

## Scope (stated plainly)

* Mathlib has no spherical Bessel/Hankel functions or Legendre expansions. Only the `l = 0`
  partial wave of the Mie series is solved exactly, as a radial ODE problem for `v = r u`;
  the full plane-wave Mie series (all `l`) is NOT proved.
* The identification of the radial ODE with the 3D Lippmann–Schwinger volume equation needs the
  sphere average of `G_k`; that link is NOT proved here. The Born formulas (items 2, 5) are exact
  statements about the first Born term in the convention of `HelmholtzVolumeScattering`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Metric Complex FourierTransform
open scoped RealInnerProductSpace

namespace MathlibExt.Analysis.Scattering.ExactMieSphericalScatterer3D

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering

/-! ### Section 1: The spherical-sinc radial Fourier transform -/

section RadialFourier

/-- The plane `ℝ² = EuclideanSpace ℝ (Fin 2)` (slices of `ℝ³`). -/
abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-- Slicing `ℝ³ ≃ ℝ × ℝ²`, `x ↦ (x₀, (x₁, x₂))`. -/
def sliceEquiv : R3 ≃ᵐ ℝ × R2 :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))))

/-- The slicing equivalence is volume preserving. -/
theorem measurePreserving_sliceEquiv : MeasurePreserving sliceEquiv volume volume := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h3 := (MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin 2))
  exact (h3.comp h2).comp h1

/-- The first slice coordinate is `x₀`. -/
theorem sliceEquiv_fst (x : R3) : (sliceEquiv x).1 = x 0 := rfl

/-- `‖x‖² = x₀² + ‖(x₁, x₂)‖²`. -/
theorem norm_sq_eq_slice (x : R3) : ‖x‖ ^ 2 = (sliceEquiv x).1 ^ 2 + ‖(sliceEquiv x).2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, sliceEquiv_fst]
  simp [sliceEquiv, Fin.sum_univ_succ]
  rfl

/-- The unit disc has area `π`. -/
theorem volume_real_ball_R2 : (volume : Measure R2).real (ball 0 1) = Real.pi := by
  simp [Measure.real, EuclideanSpace.volume_ball_fin_two, Real.pi_pos.le]

/-- 2D radial integration. -/
theorem integral_R2_radial (g : ℝ → ℂ) :
    ∫ y : R2, g ‖y‖ = (2 * Real.pi : ℝ) • ∫ s in Ioi (0 : ℝ), s • g s := by
  rw [integral_fun_norm_addHaar (volume : Measure R2) g, volume_real_ball_R2]
  simp [finrank_euclideanSpace]
  ring

/-- `s ↦ √(t² + s²)` maps `(0, ∞)` onto `(|t|, ∞)`. -/
theorem image_sqrt_Ioi (t : ℝ) :
    (fun s : ℝ => Real.sqrt (t ^ 2 + s ^ 2)) '' Ioi 0 = Ioi |t| := by
  ext r
  simp only [mem_image, mem_Ioi]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  · intro hr
    have hr0 : 0 ≤ r := (abs_nonneg t).trans hr.le
    have ht2 : t ^ 2 < r ^ 2 := by
      rw [← sq_abs t]; exact pow_lt_pow_left₀ hr (abs_nonneg t) two_ne_zero
    refine ⟨Real.sqrt (r ^ 2 - t ^ 2), Real.sqrt_pos.mpr (by linarith), ?_⟩
    rw [Real.sq_sqrt (by linarith), show t ^ 2 + (r ^ 2 - t ^ 2) = r ^ 2 by ring,
      Real.sqrt_sq hr0]

/-- The substitution `r = √(t² + s²)`. -/
theorem integral_Ioi_sqrt_subst (t : ℝ) (g : ℝ → ℂ) :
    ∫ s in Ioi (0 : ℝ), (s : ℂ) * g (Real.sqrt (t ^ 2 + s ^ 2)) =
      ∫ r in Ioi |t|, (r : ℂ) * g r := by
  set φ : ℝ → ℝ := fun s => Real.sqrt (t ^ 2 + s ^ 2) with hφ
  have hpos : ∀ s ∈ Ioi (0 : ℝ), 0 < t ^ 2 + s ^ 2 := fun s hs => by
    have : 0 < s := hs; positivity
  have hderiv : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (s / φ s) (Ioi 0) s := by
    intro s hs
    have h1 : HasDerivAt (fun s : ℝ => t ^ 2 + s ^ 2) (2 * s) s := by
      simpa using ((hasDerivAt_pow 2 s).const_add (t ^ 2))
    have h2 := (Real.hasDerivAt_sqrt (hpos s hs).ne').comp s h1
    refine (h2.congr_deriv ?_).hasDerivWithinAt
    simp only [φ]
    field_simp
  have hinj : InjOn φ (Ioi 0) := by
    intro a ha b hb hab
    simp only [φ] at hab
    have := Real.sqrt_inj (hpos a ha).le (hpos b hb).le |>.mp hab
    have ha' : 0 < a := ha
    have hb' : 0 < b := hb
    nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]
  have key := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun r => (r : ℂ) * g r)
  rw [image_sqrt_Ioi] at key
  rw [key]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hφpos : 0 < φ s := Real.sqrt_pos.mpr (hpos s hs)
  have hs0 : 0 < s := hs
  rw [abs_of_pos (div_pos hs0 hφpos), Complex.real_smul]
  simp only [φ] at hφpos ⊢
  have hne : ((Real.sqrt (t ^ 2 + s ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hφpos.ne'
  push_cast
  field_simp

/-- `∫_{-r}^{r} e^{-iqt} dt = 2 r sinc(q r)` for `r > 0`. -/
theorem integral_window_exp (q : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ t : ℝ, (if |t| < r then exp (-(I * q * t)) else 0) = 2 * r * Real.sinc (q * r) := by
  have hset : {t : ℝ | |t| < r} = Ioo (-r) r := by ext t; simp [abs_lt]
  have h1 : (fun t : ℝ => if |t| < r then exp (-(I * q * t)) else 0) =
      (Ioo (-r) r).indicator (fun t : ℝ => exp (-(I * q * t))) := by
    ext t; rw [← hset]; simp [Set.indicator_apply]
  rw [h1, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith)]
  by_cases hq : q = 0
  · subst hq; simp; ring
  have hc : (-(I * q) : ℂ) ≠ 0 := by simp [hq, I_ne_zero]
  have h2 : (fun t : ℝ => exp (-(I * q * t))) = fun t : ℝ => exp ((-(I * q)) * t) := by
    ext t; ring_nf
  rw [h2, integral_exp_mul_complex hc, Real.sinc_of_ne_zero (mul_ne_zero hq hr.ne')]
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have e1 : exp (-(I * q) * r) = Complex.cos (q * r) - Complex.sin (q * r) * I := by
    rw [show -(I * q) * r = ((-(q * r) : ℂ)) * I by ring, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg]; ring
  have e2 : exp (-(I * q) * (-r : ℝ)) = Complex.cos (q * r) + Complex.sin (q * r) * I := by
    rw [show -(I * q) * ((-r : ℝ) : ℂ) = ((q * r : ℂ)) * I by push_cast; ring, Complex.exp_mul_I]
  rw [e1, e2]
  push_cast
  field_simp
  ring_nf

/-- `∫_{-r}^{r} c dt = 2 r c` for `r > 0`. -/
theorem integral_window_const (c : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ t : ℝ, (if |t| < r then c else 0) = 2 * r * c := by
  have h1 : (fun t : ℝ => if |t| < r then c else 0) = (Ioo (-r) r).indicator (fun _ => c) := by
    ext t; simp [Set.indicator_apply, abs_lt]
  rw [h1, integral_indicator measurableSet_Ioo, setIntegral_const, Measure.real,
    Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
  ring

/-- Radial Fourier integral along the first axis. -/
theorem integral_radial_exp_axis (f : ℝ → ℂ) (hf : Measurable f)
    (hint : Integrable (fun x : R3 => f ‖x‖)) (q : ℝ) :
    ∫ x : R3, f ‖x‖ * exp (-(I * q * x 0)) =
      (4 * Real.pi : ℝ) * ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ 2 * f r * Real.sinc (q * r) := by
  set G : ℝ × R2 → ℂ := fun p => f (Real.sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2)) * exp (-(I * q * p.1))
    with hG
  have hGe : ∀ x : R3, f ‖x‖ * exp (-(I * q * x 0)) = G (sliceEquiv x) := by
    intro x
    simp only [hG]
    rw [← sliceEquiv_fst x, ← norm_sq_eq_slice, Real.sqrt_sq (norm_nonneg _)]
  have hF : Integrable (fun x : R3 => f ‖x‖ * exp (-(I * q * x 0))) := by
    refine hint.mul_bdd (c := 1) (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [show -(I * q * (x 0 : ℂ)) = ((-(q * x 0) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hGint : Integrable G (volume.prod volume) := by
    have hmp := measurePreserving_sliceEquiv
    refine (hmp.integrable_comp_emb sliceEquiv.measurableEmbedding).mp ?_
    have : G ∘ sliceEquiv = fun x : R3 => f ‖x‖ * exp (-(I * q * x 0)) := by
      funext x; exact (hGe x).symm
    rw [this]; exact hF
  simp_rw [hGe]
  rw [measurePreserving_sliceEquiv.integral_comp' (g := G)]
  change ∫ p, G p ∂(volume.prod volume) = _
  rw [integral_prod G hGint]
  -- inner 2D integral
  set H : ℝ → ℝ → ℂ := fun t r =>
    if |t| < r then ((2 * Real.pi : ℝ) : ℂ) * ((r : ℂ) * f r) * exp (-(I * q * t)) else 0
    with hH
  have hinner : ∀ t : ℝ, ∫ y : R2, G (t, y) = ∫ r : ℝ, H t r := by
    intro t
    simp only [hG]
    rw [integral_mul_const]
    have h2 := integral_R2_radial (fun ρ => f (Real.sqrt (t ^ 2 + ρ ^ 2)))
    rw [h2]
    simp_rw [Complex.real_smul]
    rw [integral_Ioi_sqrt_subst t f]
    have h3 : (fun r : ℝ => H t r) = (Ioi |t|).indicator
        (fun r => ((2 * Real.pi : ℝ) : ℂ) * ((r : ℂ) * f r) * exp (-(I * q * t))) := by
      funext r; simp [hH, Set.indicator_apply]
    rw [h3, integral_indicator measurableSet_Ioi, integral_mul_const, integral_const_mul]
  simp_rw [hinner]
  -- swap
  have hHmeas : Measurable (Function.uncurry H) := by
    refine Measurable.ite (measurableSet_lt (by fun_prop) measurable_snd) ?_ measurable_const
    have : Measurable fun p : ℝ × ℝ => f p.2 := hf.comp measurable_snd
    fun_prop
  have hHint : Integrable (Function.uncurry H) (volume.prod volume) := by
    rw [integrable_prod_iff' hHmeas.aestronglyMeasurable]
    constructor
    · refine Filter.Eventually.of_forall fun r => ?_
      have heq : (fun t => Function.uncurry H (t, r)) = (Ioo (-r) r).indicator
          (fun t : ℝ => ((2 * Real.pi : ℝ) : ℂ) * ((r : ℂ) * f r) * exp (-(I * q * t))) := by
        funext t; simp [hH, Set.indicator_apply, abs_lt]
      rw [heq]
      exact ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self)
        |>.integrable_indicator measurableSet_Ioo
    · have hrad : IntegrableOn (fun y : ℝ => y ^ 2 • f y) (Ioi 0) := by
        have := (integrable_fun_norm_addHaar (volume : Measure R3) (f := f)).mp hint
        simpa [finrank_euclideanSpace] using this
      have heq : (fun r => ∫ t, ‖Function.uncurry H (t, r)‖) = (Ioi 0).indicator
          (fun r => (4 * Real.pi) * ‖r ^ 2 • f r‖) := by
        funext r
        have hn : ∀ t, ‖Function.uncurry H (t, r)‖ =
            if |t| < r then 2 * Real.pi * (|r| * ‖f r‖) else 0 := by
          intro t
          simp only [Function.uncurry_apply_pair, hH]
          split_ifs
          · rw [norm_mul, norm_mul, norm_mul,
              show -(I * q * (t : ℂ)) = ((-(q * t) : ℝ) : ℂ) * I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.two_pi_pos]
            ring
          · simp
        simp_rw [hn]
        by_cases hr : 0 < r
        · rw [integral_window_const _ hr, Set.indicator_of_mem (show r ∈ Ioi 0 from hr),
            norm_smul, Real.norm_eq_abs, abs_of_pos hr, abs_of_pos (pow_pos hr 2)]
          ring
        · rw [Set.indicator_of_notMem (show r ∉ Ioi 0 from hr)]
          have : ∀ t : ℝ, ¬ |t| < r := fun t h => hr ((abs_nonneg t).trans_lt h)
          simp [this]
      rw [heq]
      exact IntegrableOn.integrable_indicator (hrad.norm.const_mul _) measurableSet_Ioi
  rw [integral_integral_swap hHint]
  have hcol : ∀ r : ℝ, ∫ t, H t r = (Ioi 0).indicator (fun r : ℝ =>
      ((4 * Real.pi : ℝ) : ℂ) * ((r : ℂ) ^ 2 * f r * Real.sinc (q * r))) r := by
    intro r
    by_cases hr : 0 < r
    · have hfac : (fun t => H t r) = fun t => ((2 * Real.pi : ℝ) : ℂ) * ((r : ℂ) * f r) *
          (if |t| < r then exp (-(I * q * t)) else 0) := by
        funext t; simp only [hH, mul_ite, mul_zero]
      rw [hfac, integral_const_mul, integral_window_exp q hr,
        Set.indicator_of_mem (show r ∈ Ioi 0 from hr)]
      push_cast; ring
    · rw [Set.indicator_of_notMem (show r ∉ Ioi 0 from hr)]
      have : ∀ t : ℝ, ¬ |t| < r := fun t h => hr ((abs_nonneg t).trans_lt h)
      simp [hH, this]
  simp_rw [hcol]
  rw [integral_indicator measurableSet_Ioi, integral_const_mul]

/-- **Spherical-sinc radial Fourier transform** in `ℝ³`. -/
theorem integral_radial_exp (f : ℝ → ℂ) (hf : Measurable f)
    (hint : Integrable (fun x : R3 => f ‖x‖)) (ξ : R3) :
    ∫ x : R3, f ‖x‖ * exp (-(I * (⟪x, ξ⟫ : ℝ))) =
      (4 * Real.pi : ℝ) * ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ 2 * f r * Real.sinc (‖ξ‖ * r) := by
  set w : R3 := EuclideanSpace.single 0 ‖ξ‖ with hw
  have hnw : ‖ξ‖ = ‖w‖ := by simp [hw]
  set ρ : R3 ≃ₗᵢ[ℝ] R3 := Submodule.reflection (ℝ ∙ (ξ - w))ᗮ with hρ
  have hρξ : ρ ξ = w := Submodule.reflection_sub hnw
  have hint' : ∀ y : R3, ⟪ρ y, ξ⟫ = ‖ξ‖ * y 0 := by
    intro y
    have : ξ = ρ w := by rw [← hρξ, hρ, Submodule.reflection_reflection]
    rw [this, LinearIsometryEquiv.inner_map_map, hw, EuclideanSpace.inner_single_right]
    simp
  rw [← integral_radial_exp_axis f hf hint ‖ξ‖]
  rw [← (ρ.measurePreserving).integral_comp ρ.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [LinearIsometryEquiv.norm_map, hint']
  push_cast; ring_nf

/-- Mathlib's Fourier transform `𝓕 g ξ = ∫ g(x) e^{-i⟨x, 2πξ⟩} dx`. -/
theorem fourier_eq_integral_exp (g : R3 → ℂ) (ξ : R3) :
    𝓕 g ξ = ∫ x : R3, g x * exp (-(I * (⟪x, (2 * Real.pi) • ξ⟫ : ℝ))) := by
  rw [Real.fourier_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, real_inner_smul_right]
  rw [mul_comm]
  congr 2
  push_cast; ring

/-- **Radial Fourier transform in Mathlib's convention**:
`𝓕 (f ∘ ‖·‖) ξ = 4π ∫₀^∞ r² f(r) sinc(2π‖ξ‖ r) dr`. -/
theorem fourier_radial (f : ℝ → ℂ) (hf : Measurable f)
    (hint : Integrable (fun x : R3 => f ‖x‖)) (ξ : R3) :
    𝓕 (fun x : R3 => f ‖x‖) ξ =
      (4 * Real.pi : ℝ) * ∫ r in Ioi (0 : ℝ),
        (r : ℂ) ^ 2 * f r * Real.sinc (2 * Real.pi * ‖ξ‖ * r) := by
  rw [fourier_eq_integral_exp, integral_radial_exp f hf hint]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos Real.two_pi_pos]

end RadialFourier

/-! ### Section 2: Exact uniform-sphere Born formula -/

section UniformSphere

/-- Uniform-sphere (Rayleigh–Gans) form factor
`Φ_R(q) = 4π (sin qR − qR cos qR) / q³`, with the limit `4πR³/3` at `q = 0`. -/
def sphereFormFactor (R q : ℝ) : ℝ :=
  if q = 0 then 4 * Real.pi / 3 * R ^ 3
  else 4 * Real.pi * (Real.sin (q * R) - q * R * Real.cos (q * R)) / q ^ 3

/-- `∫₀^R r² sinc(q r) dr = Φ_R(q) / (4π)`. -/
theorem integral_sq_sinc (R q : ℝ) :
    ∫ r in (0 : ℝ)..R, r ^ 2 * Real.sinc (q * r) = sphereFormFactor R q / (4 * Real.pi) := by
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  by_cases hq : q = 0
  · subst hq
    have h0 : (fun r : ℝ => r ^ 2 * Real.sinc (0 * r)) = fun r => r ^ 2 := by
      funext r; simp
    rw [h0, integral_pow]
    simp [sphereFormFactor]
    field_simp
    ring
  have hcongr : ∀ r : ℝ, r ^ 2 * Real.sinc (q * r) = r * Real.sin (q * r) / q := by
    intro r
    by_cases hr : r = 0
    · subst hr; simp
    rw [Real.sinc_of_ne_zero (mul_ne_zero hq hr)]
    field_simp
  simp_rw [hcongr]
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) R, HasDerivAt
      (fun r => (Real.sin (q * r) - q * r * Real.cos (q * r)) / q ^ 3)
      (r * Real.sin (q * r) / q) r := by
    intro r _
    have h1 : HasDerivAt (fun r => q * r) q r := by simpa using (hasDerivAt_id r).const_mul q
    have hs := h1.sin
    have hc := h1.cos
    have := ((hs.sub (h1.mul hc)).div_const (q ^ 3))
    convert this using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [sphereFormFactor, hq, ite_false, mul_zero, zero_mul, Real.sin_zero, sub_zero,
    zero_div]
  field_simp

/-- **Exact uniform-sphere Fourier transform**:
`∫_{B(0,R)} e^{-i⟨x,ξ⟩} dx = 4π (sin qR − qR cos qR)/q³`, `q = ‖ξ‖`. -/
theorem integral_ball_exp {R : ℝ} (hR : 0 ≤ R) (ξ : R3) :
    ∫ x in ball (0 : R3) R, exp (-(I * (⟪x, ξ⟫ : ℝ))) = sphereFormFactor R ‖ξ‖ := by
  set f₀ : ℝ → ℂ := (Iio R).indicator fun _ => 1 with hf₀
  have hmeas : Measurable f₀ := measurable_const.indicator measurableSet_Iio
  have hball : ∀ x : R3, f₀ ‖x‖ = (ball (0 : R3) R).indicator (fun _ => (1 : ℂ)) x := by
    intro x
    by_cases h : ‖x‖ < R
    · rw [Set.indicator_of_mem (show x ∈ ball (0 : R3) R from mem_ball_zero_iff.mpr h), hf₀,
        Set.indicator_of_mem (show ‖x‖ ∈ Iio R from h)]
    · rw [Set.indicator_of_notMem (show x ∉ ball (0 : R3) R from fun h' =>
        h (mem_ball_zero_iff.mp h')), hf₀, Set.indicator_of_notMem (show ‖x‖ ∉ Iio R from h)]
  have hint : Integrable (fun x : R3 => f₀ ‖x‖) := by
    rw [show (fun x : R3 => f₀ ‖x‖) = (ball (0 : R3) R).indicator (fun _ => (1 : ℂ)) from
      funext hball]
    exact (integrableOn_const (measure_ball_lt_top).ne).integrable_indicator measurableSet_ball
  have key := integral_radial_exp f₀ hmeas hint ξ
  rw [← integral_indicator measurableSet_ball]
  have hl : (fun x : R3 => f₀ ‖x‖ * exp (-(I * (⟪x, ξ⟫ : ℝ)))) =
      (ball (0 : R3) R).indicator (fun x => exp (-(I * (⟪x, ξ⟫ : ℝ)))) := by
    funext x; rw [hball]
    by_cases h : x ∈ ball (0 : R3) R
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, one_mul]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]
  rw [← hl, key]
  have hr : ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ 2 * f₀ r * Real.sinc (‖ξ‖ * r) =
      ((∫ r in (0 : ℝ)..R, r ^ 2 * Real.sinc (‖ξ‖ * r) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_of_le hR, integral_Ioc_eq_integral_Ioo, ← integral_complex_ofReal,
      ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    by_cases h0 : 0 < r <;> by_cases h1 : r < R <;>
      simp [Set.indicator_apply, hf₀, h0, h1]
  rw [hr, integral_sq_sinc]
  push_cast
  field_simp

/-- Fourier transform of the uniform ball in Mathlib's convention. -/
theorem fourier_indicator_ball {R : ℝ} (hR : 0 ≤ R) (ξ : R3) :
    𝓕 ((ball (0 : R3) R).indicator (fun _ => (1 : ℂ))) ξ =
      sphereFormFactor R (2 * Real.pi * ‖ξ‖) := by
  rw [fourier_eq_integral_exp]
  have : (fun x : R3 => (ball (0 : R3) R).indicator (fun _ => (1 : ℂ)) x *
      exp (-(I * (⟪x, (2 * Real.pi) • ξ⟫ : ℝ)))) =
      (ball (0 : R3) R).indicator (fun x => exp (-(I * (⟪x, (2 * Real.pi) • ξ⟫ : ℝ)))) := by
    funext x
    by_cases h : x ∈ ball (0 : R3) R
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, one_mul]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]
  rw [this, integral_indicator measurableSet_ball, integral_ball_exp hR, norm_smul,
    Real.norm_eq_abs, abs_of_pos Real.two_pi_pos, mul_assoc]

/-- **Exact first-Born far field of a uniform sphere** in the convention of
`HelmholtzVolumeScattering` (`η = c · 1_{B(0,R)}`, `u = u₀` the incident plane wave):
`∫_{B(0,R)} e^{-ik⟨x,ω⟩} c e^{ik⟨x,θ⟩} dx = c Φ_R(|k| ‖ω − θ‖)`. -/
theorem born_farField_uniformSphere (k c : ℝ) {R : ℝ} (hR : 0 ≤ R) (θ ω : R3) :
    ∫ x in ball (0 : R3) R, exp (-(I * (k : ℂ) * (⟪x, ω⟫ : ℂ))) *
        ((c : ℂ) * planeWaveFun k θ x) =
      c * sphereFormFactor R (|k| * ‖ω - θ‖) := by
  have h : ∀ x : R3, exp (-(I * (k : ℂ) * (⟪x, ω⟫ : ℂ))) * ((c : ℂ) * planeWaveFun k θ x) =
      (c : ℂ) * exp (-(I * (⟪x, k • (ω - θ)⟫ : ℝ))) := by
    intro x
    rw [planeWaveFun, mul_left_comm, ← Complex.exp_add, real_inner_smul_right, inner_sub_right]
    congr 2
    push_cast
    ring
  simp_rw [h]
  rw [integral_const_mul, integral_ball_exp hR, norm_smul, Real.norm_eq_abs]

end UniformSphere

/-! ### Section 3: Closed-form radial inversion -/

section RadialInversion

/-- The Fourier transform of an integrable function on `ℝ³` is continuous. -/
theorem continuous_fourier_of_integrable {g : R3 → ℂ} (hg : Integrable g) : Continuous (𝓕 g) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    continuous_inner hg

/-- Radial (spherical-sinc) transform `F(q) = 4π ∫₀^∞ s² f(s) sinc(2π q s) ds`. -/
def radialFT (f : ℝ → ℂ) (q : ℝ) : ℂ :=
  (4 * Real.pi : ℝ) * ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ 2 * f s * Real.sinc (2 * Real.pi * q * s)

/-- **Closed-form radial inversion**. -/
theorem radialFT_inversion (f : ℝ → ℂ) (hf : Measurable f)
    (hcont : Continuous (fun x : R3 => f ‖x‖)) (hint : Integrable (fun x : R3 => f ‖x‖))
    (hFint : Integrable (𝓕 (fun x : R3 => f ‖x‖))) {r : ℝ} (hr : 0 ≤ r) :
    f r = (4 * Real.pi : ℝ) * ∫ q in Ioi (0 : ℝ),
      (q : ℂ) ^ 2 * radialFT f q * Real.sinc (2 * Real.pi * r * q) := by
  set η : R3 → ℂ := fun x => f ‖x‖ with hη
  set e₀ : R3 := EuclideanSpace.single 0 (1 : ℝ) with he₀
  have hne : ∀ q : ℝ, ‖q • e₀‖ = |q| := by intro q; simp [he₀, norm_smul]
  set Ft : ℝ → ℂ := fun q => 𝓕 η (q • e₀) with hFt
  have hrad : 𝓕 η = fun ξ => Ft ‖ξ‖ := by
    funext ξ
    simp only [hFt]
    rw [fourier_radial f hf hint, fourier_radial f hf hint, hne, abs_norm]
  have hFtmeas : Measurable Ft :=
    ((continuous_fourier_of_integrable hint).comp (continuous_id.smul continuous_const)).measurable
  have hFtint : Integrable (fun ξ : R3 => Ft ‖ξ‖) := by rw [← hrad]; exact hFint
  have hinv := hcont.fourierInv_fourier_eq hint hFint
  have hx : f r = η (r • e₀) := by simp [hη, hne, abs_of_nonneg hr]
  rw [hx, ← hinv, Real.fourierInv_eq_fourier_neg, hrad, fourier_radial Ft hFtmeas hFtint, norm_neg,
    hne, abs_of_nonneg hr]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun q hq => ?_
  have hq' : 0 < q := hq
  simp only [hFt, radialFT]
  rw [fourier_radial f hf hint, hne, abs_of_pos hq']

end RadialInversion

/-! ### Section 4: Exact s-wave (`l = 0`) Mie solution of the uniform sphere -/

section SWaveMie

/-- Denominator `κ cos(κR) − i k sin(κR)` of the s-wave Mie coefficients. -/
def mieDen (k κ R : ℝ) : ℂ := (κ : ℂ) * Real.cos (κ * R) - I * k * Real.sin (κ * R)

/-- Interior s-wave coefficient `A = e^{-ikR} / (κ cos κR − ik sin κR)`: inside the ball the
reduced radial field is `v(r) = r u(r) = A sin(κ r)`. -/
def mieA (k κ R : ℝ) : ℂ := exp (-(I * k * R)) / mieDen k κ R

/-- Exterior (outgoing) s-wave coefficient `B`: outside the ball
`v(r) = sin(k r)/k + B e^{ikr}`, i.e. the scattered s-wave is `B e^{ikr}/r`. -/
def mieB (k κ R : ℝ) : ℂ :=
  exp (-(I * k * R)) * (mieA k κ R * Real.sin (κ * R) - Real.sin (k * R) / k)

/-- The s-wave Mie denominator never vanishes for real `k, κ ≠ 0`: the s-wave problem has no
real resonances. -/
theorem mieDen_ne_zero {k κ : ℝ} (hk : k ≠ 0) (hκ : κ ≠ 0) (R : ℝ) : mieDen k κ R ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [mieDen, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
    zero_re, zero_im] at hre him
  have hc : Real.cos (κ * R) = 0 := by
    have : κ * Real.cos (κ * R) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hκ
    · exact h
  have hs : Real.sin (κ * R) = 0 := by
    have : k * Real.sin (κ * R) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hk
    · exact h
  have := Real.sin_sq_add_cos_sq (κ * R)
  rw [hc, hs] at this; norm_num at this

/-- `e^{-ikR} = cos kR − i sin kR`. -/
theorem exp_neg_IkR (k R : ℝ) :
    exp (-(I * k * R)) = Real.cos (k * R) - I * Real.sin (k * R) := by
  rw [show -(I * k * R) = ((-(k * R) : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
  push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring

/-- `e^{ikR} = cos kR + i sin kR`. -/
theorem exp_IkR (k R : ℝ) :
    exp (I * k * R) = Real.cos (k * R) + I * Real.sin (k * R) := by
  rw [show I * k * R = ((k * R : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
  push_cast; ring

/-- Continuity of `v` at `r = R` (value matching). -/
theorem mie_match_value {k κ R : ℝ} (hk : k ≠ 0) :
    mieA k κ R * Real.sin (κ * R) =
      Real.sin (k * R) / k + mieB k κ R * exp (I * k * R) := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  simp only [mieB]
  rw [mul_comm _ (exp (I * k * R)), ← mul_assoc, ← Complex.exp_add]
  simp

/-- Continuity of `v'` at `r = R` (derivative matching). -/
theorem mie_match_deriv {k κ R : ℝ} (hk : k ≠ 0) (hκ : κ ≠ 0) :
    mieA k κ R * (κ * Real.cos (κ * R)) =
      Real.cos (k * R) + I * k * (mieB k κ R * exp (I * k * R)) := by
  have hD := mieDen_ne_zero hk hκ R
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hBe : mieB k κ R * exp (I * k * R) =
      mieA k κ R * Real.sin (κ * R) - Real.sin (k * R) / k := by
    simp only [mieB]
    rw [mul_comm _ (exp (I * k * R)), ← mul_assoc, ← Complex.exp_add]
    simp
  rw [hBe]
  have hA : mieA k κ R * mieDen k κ R = exp (-(I * k * R)) := by
    simp only [mieA]; field_simp
  have hexp : exp (-(I * k * R)) = Real.cos (k * R) - I * Real.sin (k * R) := by
    rw [show -(I * k * R) = ((-(k * R) : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
    push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
  simp only [mieDen] at hA
  rw [hexp] at hA
  field_simp
  rw [mul_comm R k]
  linear_combination hA

/-- Uniqueness of the s-wave matching coefficients. -/
theorem mie_coeff_unique {k κ R : ℝ} (hk : k ≠ 0) (hκ : κ ≠ 0) (a b : ℂ)
    (h1 : a * Real.sin (κ * R) = Real.sin (k * R) / k + b * exp (I * k * R))
    (h2 : a * (κ * Real.cos (κ * R)) = Real.cos (k * R) + I * k * (b * exp (I * k * R))) :
    a = mieA k κ R ∧ b = mieB k κ R := by
  have hD := mieDen_ne_zero hk hκ R
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have ha : a = mieA k κ R := by
    rw [mieA, eq_div_iff hD, exp_neg_IkR, mieDen]
    have hbe : b * exp (I * k * R) = a * Real.sin (κ * R) - Real.sin (k * R) / k := by
      rw [h1]; ring
    rw [hbe] at h2
    generalize (Real.sin (k * R) : ℂ) = sk at *
    generalize (Real.cos (k * R) : ℂ) = ck at *
    field_simp at h2 ⊢
    linear_combination h2
  refine ⟨ha, ?_⟩
  have he : exp (I * k * R) ≠ 0 := Complex.exp_ne_zero _
  have hbe : b * exp (I * k * R) = a * Real.sin (κ * R) - Real.sin (k * R) / k := by
    rw [h1]; ring
  have hB : mieB k κ R * exp (I * k * R) =
      mieA k κ R * Real.sin (κ * R) - Real.sin (k * R) / k := by
    simp only [mieB]
    rw [mul_comm _ (exp (I * k * R)), ← mul_assoc, ← Complex.exp_add]
    simp
  rw [← ha] at hB
  exact mul_right_cancel₀ he (hbe.trans hB.symm)

/-- s-wave S-matrix element `S₀ = 1 + 2ik B`. -/
def mieS (k κ R : ℝ) : ℂ := 1 + 2 * I * k * mieB k κ R

/-- Closed form `S₀ = e^{-2ikR} · conj(D)/D`, `D = κ cos κR − ik sin κR`. -/
theorem mieS_eq {k κ R : ℝ} (hk : k ≠ 0) (hκ : κ ≠ 0) :
    mieS k κ R = exp (-(2 * I * k * R)) * (starRingEnd ℂ (mieDen k κ R) / mieDen k κ R) := by
  have hD := mieDen_ne_zero hk hκ R
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have h2 : exp (-(2 * I * k * R)) = exp (-(I * k * R)) * exp (-(I * k * R)) := by
    rw [← Complex.exp_add]; ring_nf
  have hconj : starRingEnd ℂ (mieDen k κ R) =
      (κ : ℂ) * Real.cos (κ * R) + I * k * Real.sin (κ * R) := by
    simp only [mieDen, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [hconj, h2, mieS, mieB, mieA]
  rw [exp_neg_IkR]
  simp only [mieDen]
  simp only [mieDen] at hD
  have hsC : (Real.sin (k * R) : ℂ) ^ 2 + (Real.cos (k * R) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (k * R)
  generalize (Real.sin (k * R) : ℂ) = sk at *
  generalize (Real.cos (k * R) : ℂ) = ck at *
  generalize (Real.sin (κ * R) : ℂ) = sq at *
  generalize (Real.cos (κ * R) : ℂ) = cq at *
  field_simp
  have hI : I ^ 2 = -1 := Complex.I_sq
  linear_combination (-(κ * cq) + I * k * sq) * hsC + (κ * cq * sk ^ 2 - I * k * sq * sk ^ 2) * hI

/-- **Flux conservation**: `|S₀| = 1` for a lossless (real) uniform sphere. -/
theorem norm_mieS {k κ : ℝ} (hk : k ≠ 0) (hκ : κ ≠ 0) (R : ℝ) : ‖mieS k κ R‖ = 1 := by
  rw [mieS_eq hk hκ, norm_mul, norm_div, Complex.norm_conj, div_self
    (norm_ne_zero_iff.mpr (mieDen_ne_zero hk hκ R)), mul_one,
    show -(2 * I * k * R) = ((-(2 * k * R) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Exterior field in incoming/outgoing form `(S e^{ikr} − e^{−ikr}) / (2ik)`. -/
theorem mie_exterior_eq_S {k : ℝ} (hk : k ≠ 0) (κ R r : ℝ) :
    (Real.sin (k * r) : ℂ) / k + mieB k κ R * exp (I * k * r) =
      (mieS k κ R * exp (I * k * r) - exp (-(I * k * r))) / (2 * I * k) := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  rw [mieS, exp_IkR, exp_neg_IkR]
  field_simp
  ring_nf

/-- Interior radial field `v(r) = A sin(κ r)` solves `v'' = −κ² v` (first derivative). -/
theorem hasDerivAt_mie_interior (A : ℂ) (κ r : ℝ) :
    HasDerivAt (fun r : ℝ => A * (Real.sin (κ * r) : ℂ)) (A * (κ * Real.cos (κ * r))) r := by
  have h1 : HasDerivAt (fun r : ℝ => κ * r) κ r := by simpa using (hasDerivAt_id r).const_mul κ
  have := (h1.sin.ofReal_comp).const_mul A
  convert this using 1
  push_cast; ring

/-- Interior radial field, second derivative: `v'' = −κ² v`. -/
theorem hasDerivAt_mie_interior_deriv (A : ℂ) (κ r : ℝ) :
    HasDerivAt (fun r : ℝ => A * (κ * Real.cos (κ * r))) (-(κ : ℂ) ^ 2 *
      (A * Real.sin (κ * r))) r := by
  have h1 : HasDerivAt (fun r : ℝ => κ * r) κ r := by simpa using (hasDerivAt_id r).const_mul κ
  have := ((h1.cos.ofReal_comp).const_mul (κ : ℂ)).const_mul A
  convert this using 1
  push_cast; ring

/-- Exterior radial field `v(r) = sin(kr)/k + B e^{ikr}`, first derivative. -/
theorem hasDerivAt_mie_exterior {k : ℝ} (hk : k ≠ 0) (B : ℂ) (r : ℝ) :
    HasDerivAt (fun r : ℝ => (Real.sin (k * r) : ℂ) / k + B * exp (I * k * r))
      (Real.cos (k * r) + I * k * (B * exp (I * k * r))) r := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have h1 : HasDerivAt (fun r : ℝ => k * r) k r := by simpa using (hasDerivAt_id r).const_mul k
  have hs := (h1.sin.ofReal_comp).div_const (k : ℂ)
  have he : HasDerivAt (fun r : ℝ => exp (I * k * r)) (exp (I * k * r) * (I * k)) r := by
    have : HasDerivAt (fun r : ℝ => I * k * (r : ℂ)) (I * k) r := by
      simpa using ((hasDerivAt_id r).ofReal_comp).const_mul (I * k)
    exact this.cexp
  have := hs.add (he.const_mul B)
  convert this using 1
  push_cast; field_simp

/-- Exterior radial field, second derivative: `v'' = −k² v`. -/
theorem hasDerivAt_mie_exterior_deriv {k : ℝ} (B : ℂ) (r : ℝ) :
    HasDerivAt (fun r : ℝ => (Real.cos (k * r) : ℂ) + I * k * (B * exp (I * k * r)))
      (-(k : ℂ) ^ 2 * ((Real.sin (k * r) : ℂ) / k + B * exp (I * k * r))) r := by
  by_cases hk : k = 0
  · subst hk; simpa using hasDerivAt_const r (1 : ℂ)
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have h1 : HasDerivAt (fun r : ℝ => k * r) k r := by simpa using (hasDerivAt_id r).const_mul k
  have hc := h1.cos.ofReal_comp
  have he : HasDerivAt (fun r : ℝ => exp (I * k * r)) (exp (I * k * r) * (I * k)) r := by
    have : HasDerivAt (fun r : ℝ => I * k * (r : ℂ)) (I * k) r := by
      simpa using ((hasDerivAt_id r).ofReal_comp).const_mul (I * k)
    exact this.cexp
  have := hc.add ((he.const_mul B).const_mul (I * k))
  convert this using 1
  push_cast; field_simp; ring_nf; rw [Complex.I_sq]; ring

/-- Interior wavenumber `κ = k √(1 + c)` of the uniform contrast `c`. -/
def mieKappa (k c : ℝ) : ℝ := k * Real.sqrt (1 + c)

/-- `κ² = k² (1 + c)`: inside the ball `(Δ + k²(1 + c)) u = 0`. -/
theorem mieKappa_sq (k : ℝ) {c : ℝ} (hc : -1 ≤ c) : mieKappa k c ^ 2 = k ^ 2 * (1 + c) := by
  rw [mieKappa, mul_pow, Real.sq_sqrt (by linarith)]

/-- No contrast, no change of wavenumber. -/
theorem mieKappa_zero (k : ℝ) : mieKappa k 0 = k := by simp [mieKappa]

/-- **Exact s-wave Mie solution of the uniform sphere** `η = c · 1_{B(0,R)}`, `c > −1`, `k ≠ 0`.
With `κ = k √(1 + c)`, the reduced radial field `v = r u` given by `A sin(κ r)` inside and
`sin(k r)/k + B e^{ikr}` outside (`A = mieA`, `B = mieB`) satisfies: the radial Helmholtz
equations `v'' = −κ² v` inside and `v'' = −k² v` outside, `C¹` matching at `r = R`, the exterior
field is incoming `−e^{−ikr}/(2ik)` plus outgoing `S₀ e^{ikr}/(2ik)` with `|S₀| = 1`, and
`(A, B)` is the unique pair meeting the matching conditions. -/
theorem mie_swave_exact {k c : ℝ} (hk : k ≠ 0) (hc : -1 < c) (R : ℝ) :
    let κ := mieKappa k c
    κ ^ 2 = k ^ 2 * (1 + c) ∧
    (∀ r : ℝ, HasDerivAt (fun r : ℝ => mieA k κ R * (Real.sin (κ * r) : ℂ))
        (mieA k κ R * (κ * Real.cos (κ * r))) r ∧
      HasDerivAt (fun r : ℝ => mieA k κ R * (κ * Real.cos (κ * r)))
        (-(κ : ℂ) ^ 2 * (mieA k κ R * Real.sin (κ * r))) r) ∧
    (∀ r : ℝ, HasDerivAt (fun r : ℝ => (Real.sin (k * r) : ℂ) / k + mieB k κ R * exp (I * k * r))
        (Real.cos (k * r) + I * k * (mieB k κ R * exp (I * k * r))) r ∧
      HasDerivAt (fun r : ℝ => (Real.cos (k * r) : ℂ) + I * k * (mieB k κ R * exp (I * k * r)))
        (-(k : ℂ) ^ 2 * ((Real.sin (k * r) : ℂ) / k + mieB k κ R * exp (I * k * r))) r) ∧
    mieA k κ R * Real.sin (κ * R) = Real.sin (k * R) / k + mieB k κ R * exp (I * k * R) ∧
    mieA k κ R * (κ * Real.cos (κ * R)) =
      Real.cos (k * R) + I * k * (mieB k κ R * exp (I * k * R)) ∧
    (∀ r : ℝ, (Real.sin (k * r) : ℂ) / k + mieB k κ R * exp (I * k * r) =
      (mieS k κ R * exp (I * k * r) - exp (-(I * k * r))) / (2 * I * k)) ∧
    ‖mieS k κ R‖ = 1 ∧
    (∀ a b : ℂ, a * Real.sin (κ * R) = Real.sin (k * R) / k + b * exp (I * k * R) →
      a * (κ * Real.cos (κ * R)) = Real.cos (k * R) + I * k * (b * exp (I * k * R)) →
      a = mieA k κ R ∧ b = mieB k κ R) := by
  intro κ
  have hκ : κ ≠ 0 := mul_ne_zero hk (Real.sqrt_pos.mpr (by linarith)).ne'
  exact ⟨mieKappa_sq k hc.le,
    fun r => ⟨hasDerivAt_mie_interior _ κ r, hasDerivAt_mie_interior_deriv _ κ r⟩,
    fun r => ⟨hasDerivAt_mie_exterior hk _ r, hasDerivAt_mie_exterior_deriv _ r⟩,
    mie_match_value hk, mie_match_deriv hk hκ, mie_exterior_eq_S hk κ R, norm_mieS hk hκ R,
    mie_coeff_unique hk hκ⟩

end SWaveMie

/-! ### Section 5: The exact s-wave amplitude linearizes to the Born amplitude -/

section MieBornLimit

/-- No contrast (`κ = k`), no scattering: `B = 0`. -/
theorem mieB_self {k : ℝ} (hk : k ≠ 0) (R : ℝ) : mieB k k R = 0 := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hD : mieDen k k R = k * exp (-(I * k * R)) := by
    rw [mieDen, exp_neg_IkR]; ring
  rw [mieB, mieA, hD]
  have hE : exp (-(I * k * R)) ≠ 0 := Complex.exp_ne_zero _
  field_simp
  ring

/-- First Born s-wave integral `∫₀^R sin²(k s) ds = (kR − sin kR cos kR)/(2k)`. -/
theorem integral_sin_sq_born {k : ℝ} (hk : k ≠ 0) (R : ℝ) :
    ∫ s in (0 : ℝ)..R, Real.sin (k * s) ^ 2 =
      (k * R - Real.sin (k * R) * Real.cos (k * R)) / (2 * k) := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) R, HasDerivAt
      (fun s => (k * s - Real.sin (k * s) * Real.cos (k * s)) / (2 * k))
      (Real.sin (k * s) ^ 2) s := by
    intro s _
    have h1 : HasDerivAt (fun s => k * s) k s := by simpa using (hasDerivAt_id s).const_mul k
    have := ((h1.sub (h1.sin.mul h1.cos)).div_const (2 * k))
    convert this using 1
    have := Real.sin_sq_add_cos_sq (k * s)
    field_simp
    nlinarith [this]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp

/-- **The exact s-wave Mie amplitude linearizes to the first Born amplitude**:
`d/dc B(k, k√(1+c), R) |_{c=0} = ∫₀^R sin²(k s) ds`. -/
theorem hasDerivAt_mieB_born {k : ℝ} (hk : k ≠ 0) (R : ℝ) :
    HasDerivAt (fun c : ℝ => mieB k (mieKappa k c) R)
      ((∫ s in (0 : ℝ)..R, Real.sin (k * s) ^ 2 : ℝ) : ℂ) 0 := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  set E : ℂ := exp (-(I * k * R)) with hE
  set N : ℝ → ℂ := fun κ => (Real.sin (κ * R) : ℂ) with hN
  set D : ℝ → ℂ := fun κ => mieDen k κ R with hDdef
  have hRk : HasDerivAt (fun κ : ℝ => κ * R) R k := by
    simpa using (hasDerivAt_id k).mul_const R
  have hNd : HasDerivAt N (R * Real.cos (k * R)) k := by
    have := hRk.sin.ofReal_comp
    convert this using 1; push_cast; ring
  have hDd : HasDerivAt D (Real.cos (k * R) - k * R * Real.sin (k * R)
      - I * k * (R * Real.cos (k * R))) k := by
    have hc := hRk.cos.ofReal_comp
    have hs := hRk.sin.ofReal_comp
    have hid : HasDerivAt (fun κ : ℝ => (κ : ℂ)) 1 k := (hasDerivAt_id k).ofReal_comp
    have := (hid.mul hc).sub (hs.const_mul (I * k))
    convert this using 1
    · funext κ; simp [hDdef, mieDen]
    · push_cast; ring
  have hD0 : D k ≠ 0 := mieDen_ne_zero hk hk R
  have hB : (fun κ : ℝ => mieB k κ R) = fun κ => E * (E * (N κ / D κ) - Real.sin (k * R) / k) := by
    funext κ; simp only [mieB, mieA, hE, hN, hDdef]; ring
  have hBd := ((hNd.div hDd hD0).const_mul E).sub_const ((Real.sin (k * R) : ℂ) / k)
    |>.const_mul E
  have hfun : (fun y => E * (E * (N / D) y - (Real.sin (k * R) : ℂ) / k)) =
      fun κ : ℝ => mieB k κ R := by rw [hB]; rfl
  rw [hfun] at hBd
  have hκ : HasDerivAt (fun c : ℝ => mieKappa k c) (k / 2) 0 := by
    have h1 : HasDerivAt (fun c : ℝ => 1 + c) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
    have h2 := (h1.sqrt (by norm_num)).const_mul k
    convert h2 using 1
    · rfl
    · norm_num; ring
  have hκ0 : mieKappa k 0 = k := mieKappa_zero k
  have := hBd.scomp_of_eq (0 : ℝ) hκ hκ0.symm
  convert this using 1
  · rfl
  · rw [integral_sin_sq_born hk]
    simp only [hDdef, hN, mieDen, hE, exp_neg_IkR]
    have hsC : (Real.sin (k * R) : ℂ) ^ 2 + (Real.cos (k * R) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq (k * R)
    have hD0' := hD0
    simp only [hDdef, mieDen] at hD0'
    simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
    generalize (Real.sin (k * R) : ℂ) = sk at *
    generalize (Real.cos (k * R) : ℂ) = ck at *
    have hEne : ck - I * sk ≠ 0 := by
      intro h; apply hD0'; linear_combination (k : ℂ) * h
    have hnum : (R : ℂ) * ck * (k * ck - I * k * sk) - sk * (ck - k * R * sk - I * k * (R * ck))
        = k * R - sk * ck := by linear_combination ((k : ℂ) * R) * hsC
    rw [hnum, Complex.real_smul, show (k : ℂ) * ck - I * k * sk = k * (ck - I * sk) by ring]
    have hEne' : ck - sk * I ≠ 0 := by rwa [mul_comm sk I]
    push_cast
    field_simp

end MieBornLimit

end MathlibExt.Analysis.Scattering.ExactMieSphericalScatterer3D
