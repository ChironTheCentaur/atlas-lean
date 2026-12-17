/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography

/-!
# Time-Domain Pulse Wave Tomography: Plancherel Echo Energy, Born Fourier Slice / Radon Identity
# and Pulse-Synthesized Nonlinear Inversion

Track D rung D3 (#mathlab Track D handoff, 2026-12-15). A broadband pulse with spectral weight
`w` turns the fixed-frequency scattering data `k ↦ F k` into time-domain data
`pulseSynth w F t = ∫ w(k) e^{-ikt} F(k) dk`. This file proves:

* **Pulse synthesis and Plancherel echo energy** (`pulseSynth_eq_fourier`, `pulseSynth_energy`):
  `∫ ‖u_pulse(t)‖² dt = 2π ∫ ‖w(k) F(k)‖² dk` for smooth compactly supported `w • F` in any
  complete inner product space; exact time-to-frequency inversion `pulseInvert_pulseSynth`.
* **Stable regularized pulse inversion** for merely continuous integrable data
  (`gaussRecover`, `tendsto_gaussRecover_fourier`, `pulse_noise_stability`,
  `tendsto_gaussRecover_noisy`): Gauss-regularized recovery with explicit noise amplification
  `δ √(π c) / (2π)`, convergent under the choice `c = δ⁻¹`.
* **Born time-domain Fourier slice / Radon identity** (`bornEcho_eq_slice`,
  `pulseSynth_bornEcho_eq_ridge`, `pulseInvert_bornEcho`, `bornPulse_energy_identity`,
  `bornPulse_slice_recovery`): the Born echo at frequency `k` is
  `(k² / 4π) 𝓕(1_X η)((k / 2π)(obs - θ))`, and its pulse is the ridge integral
  `∫ (1_X η)(y) W_w(t + ⟨y, obs - θ⟩) dy`, i.e. a filtered Radon projection.
* **Pulse-synthesized nonlinear inversion** (`continuousAt_nonlinearData`,
  `timeDomain_nonlinear_pulse_inversion`): for the literal 3D Lippmann–Schwinger forward map, the
  nonlinear data are continuous in `k` throughout the Neumann regime; under the band threshold
  on `tsupport w`, every frequency in the band is recovered from the time-domain pulse (also from
  noisy pulses), and the inverse Born series applied to the recovered datum reconstructs `η`.

Fidelity notes: the exact Plancherel and inversion identities need smooth (Schwartz) families;
for the nonlinear data only continuity in `k` is proved, so the time-to-frequency step there is
the regularized one. Noisy convergence is proved at the data level; propagating it through the
inverse Born series to `η` is not claimed. No uniqueness from Born time data is claimed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography

open MeasureTheory FourierTransform Filter Topology _root_.Complex
open scoped RealInnerProductSpace ContDiff

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography

/-! ### Section 1: pulse synthesis, Plancherel, exact and regularized time-to-frequency inversion -/

section PulseAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Time-domain pulse synthesis `t ↦ ∫ w(k) e^{-ikt} F(k) dk`. -/
def pulseSynth (w : ℝ → ℂ) (F : ℝ → E) (t : ℝ) : E :=
  ∫ k, (w k * cexp (-(I * (k : ℂ) * (t : ℂ)))) • F k

theorem pulseSynth_eq_fourier (w : ℝ → ℂ) (F : ℝ → E) (t : ℝ) :
    pulseSynth w F t = 𝓕 (fun k => w k • F k) (t / (2 * Real.pi)) := by
  rw [Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  simp only
  rw [smul_smul]
  congr 1
  rw [mul_comm]
  congr 1
  congr 1
  simp only [RCLike.inner_apply, conj_trivial]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

/-- **Gauss-regularized Fourier inversion** with only integrability and continuity at the point. -/
theorem tendsto_gaussReg_fourierInv {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [CompleteSpace E] {f : V → E}
    (hf : Integrable f) {v : V} (hv : ContinuousAt f v) :
    Tendsto (fun c : ℝ => ∫ w : V, cexp (-(c : ℂ)⁻¹ * ‖w‖ ^ 2 + 2 * Real.pi * I * ⟪v, w⟫) • 𝓕 f w)
      atTop (𝓝 (f v)) := by
  apply (Real.tendsto_integral_gaussian_smul' hf hv).congr'
  filter_upwards [Ioi_mem_atTop 0] with c (hc : 0 < c)
  have J : Integrable (fun w : V ↦ cexp (-(c : ℂ)⁻¹ * ‖w‖ ^ 2 + 2 * Real.pi * I * ⟪v, w⟫)) :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (by simpa) _ _
  have hB : (∫ w : V, cexp (-(c : ℂ)⁻¹ * ‖w‖ ^ 2 + 2 * Real.pi * I * ⟪v, w⟫) • 𝓕 f w) =
      ∫ w : V, 𝓕 (fun w ↦ cexp (-(c : ℂ)⁻¹ * ‖w‖ ^ 2 + 2 * Real.pi * I * ⟪v, w⟫)) w • f w := by
    simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ V)
      Real.continuous_fourierChar continuous_inner J hf).symm
  rw [hB]
  congr with w
  rw [fourier_gaussian_innerProductSpace' (by simpa)]
  rw [div_inv_eq_mul, div_inv_eq_mul]
  congr 3
  ring

theorem continuous_fourier_of_integrable {g : ℝ → E} (hg : Integrable g) :
    Continuous (𝓕 g) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hg

/-- **Gauss-regularized time-to-frequency recovery**
`R_c s (k) = (2π)⁻¹ ∫ e^{-t²/c} e^{ikt} s(t) dt`. -/
def gaussRecover (c : ℝ) (s : ℝ → E) (k : ℝ) : E :=
  ((2 * Real.pi)⁻¹ : ℂ) • ∫ t : ℝ, cexp (-(t : ℂ) ^ 2 / c + I * k * t) • s t

theorem gaussRecover_fourier [CompleteSpace E] {c : ℝ} (hc : 0 < c) (g : ℝ → E) (k : ℝ) :
    gaussRecover c (fun t => 𝓕 g (t / (2 * Real.pi))) k =
      ∫ w : ℝ, cexp (-((c / (4 * Real.pi ^ 2) : ℝ) : ℂ)⁻¹ * ‖w‖ ^ 2 +
        2 * Real.pi * I * ⟪k, w⟫) • 𝓕 g w := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hsub := Measure.integral_comp_mul_left
    (fun t : ℝ => cexp (-(t : ℂ) ^ 2 / c + I * k * t) • 𝓕 g (t / (2 * Real.pi))) (2 * Real.pi)
  rw [abs_of_pos (inv_pos.mpr hpi)] at hsub
  have hcast : ((2 * Real.pi)⁻¹ : ℂ) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; ring
  rw [gaussRecover, hcast, Complex.coe_smul, ← hsub]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  beta_reduce
  have hw : 2 * Real.pi * w / (2 * Real.pi) = w := by field_simp
  have hexp : -((2 * Real.pi * w : ℝ) : ℂ) ^ 2 / c + I * k * ((2 * Real.pi * w : ℝ) : ℂ) =
      -((c / (4 * Real.pi ^ 2) : ℝ) : ℂ)⁻¹ * (‖w‖ : ℂ) ^ 2 + 2 * Real.pi * I * (⟪k, w⟫ : ℂ) := by
    have hin : (⟪k, w⟫ : ℝ) = k * w := by
      simp only [RCLike.inner_apply, conj_trivial]; ring
    have hn : ((‖w‖ : ℝ) : ℂ) ^ 2 = (w : ℂ) ^ 2 := by
      rw [Real.norm_eq_abs]; norm_cast; exact sq_abs w
    rw [hin, hn]
    have hpi' : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
    push_cast
    field_simp
    ring
  rw [hw, hexp]

theorem tendsto_gaussRecover_fourier [CompleteSpace E] {g : ℝ → E} (hg : Integrable g) {k : ℝ}
    (hk : ContinuousAt g k) :
    Tendsto (fun c => gaussRecover c (fun t => 𝓕 g (t / (2 * Real.pi))) k) atTop (𝓝 (g k)) := by
  have hlim : Tendsto (fun c : ℝ => c / (4 * Real.pi ^ 2)) atTop atTop :=
    tendsto_id.atTop_div_const (by positivity)
  refine ((tendsto_gaussReg_fourierInv hg hk).comp hlim).congr' ?_
  filter_upwards [Ioi_mem_atTop 0] with c (hc : 0 < c)
  exact (gaussRecover_fourier hc g k).symm

theorem norm_cexp_gauss (c t k : ℝ) :
    ‖cexp (-(t : ℂ) ^ 2 / c + I * k * t)‖ = Real.exp (-(1 / c) * t ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  have : (-(t : ℂ) ^ 2 / c + I * k * t) = ((-(1 / c) * t ^ 2 : ℝ) : ℂ) + ((k * t : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [this, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
    add_zero]

theorem integrable_gauss_smul {c : ℝ} (hc : 0 < c) {s : ℝ → E} (hs : AEStronglyMeasurable s)
    {B : ℝ} (hB : ∀ t, ‖s t‖ ≤ B) (k : ℝ) :
    Integrable (fun t : ℝ => cexp (-(t : ℂ) ^ 2 / c + I * k * t) • s t) := by
  have hG : Integrable (fun t : ℝ => Real.exp (-(1 / c) * t ^ 2) * B) :=
    (integrable_exp_neg_mul_sq (by positivity)).mul_const B
  refine hG.mono' ?_ (Eventually.of_forall fun t => ?_)
  · exact (Continuous.aestronglyMeasurable (by fun_prop)).smul hs
  · rw [norm_smul, norm_cexp_gauss]
    exact mul_le_mul_of_nonneg_left (hB t) (Real.exp_pos _).le

/-- **Pulse-noise amplification bound** of the regularized recovery: a time-domain noise record
of sup-level `δ` moves `R_c` by at most `δ √(π c) / (2π)`. -/
theorem norm_gaussRecover_le {c : ℝ} (hc : 0 < c) {n : ℝ → E} {δ : ℝ} (hn : ∀ t, ‖n t‖ ≤ δ)
    (k : ℝ) : ‖gaussRecover c n k‖ ≤ δ * Real.sqrt (Real.pi * c) / (2 * Real.pi) := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hn 0)
  rw [gaussRecover, norm_smul]
  have hI : ‖∫ t : ℝ, cexp (-(t : ℂ) ^ 2 / c + I * k * t) • n t‖ ≤
      ∫ t : ℝ, Real.exp (-(1 / c) * t ^ 2) * δ := by
    refine norm_integral_le_of_norm_le
      ((integrable_exp_neg_mul_sq (by positivity)).mul_const δ) (Eventually.of_forall fun t => ?_)
    rw [norm_smul, norm_cexp_gauss]
    exact mul_le_mul_of_nonneg_left (hn t) (Real.exp_pos _).le
  rw [integral_mul_const, integral_gaussian, one_div, div_inv_eq_mul] at hI
  have hn2 : ‖((2 * Real.pi)⁻¹ : ℂ)‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv]; congr 1
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hn2]
  calc (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, cexp (-(t : ℂ) ^ 2 / c + I * k * t) • n t‖
      ≤ (2 * Real.pi)⁻¹ * (Real.sqrt (Real.pi * c) * δ) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
    _ = δ * Real.sqrt (Real.pi * c) / (2 * Real.pi) := by ring

theorem gaussRecover_sub {c : ℝ} (hc : 0 < c) {s₁ s₂ : ℝ → E} (h₁ : AEStronglyMeasurable s₁)
    (h₂ : AEStronglyMeasurable s₂) {B₁ B₂ : ℝ} (hB₁ : ∀ t, ‖s₁ t‖ ≤ B₁)
    (hB₂ : ∀ t, ‖s₂ t‖ ≤ B₂) (k : ℝ) :
    gaussRecover c s₁ k - gaussRecover c s₂ k = gaussRecover c (s₁ - s₂) k := by
  rw [gaussRecover, gaussRecover, gaussRecover, ← smul_sub,
    ← integral_sub (integrable_gauss_smul hc h₁ hB₁ k) (integrable_gauss_smul hc h₂ hB₂ k)]
  simp_rw [Pi.sub_apply, smul_sub]

theorem norm_pulseSynth_le (w : ℝ → ℂ) (F : ℝ → E) (t : ℝ) :
    ‖pulseSynth w F t‖ ≤ ∫ k, ‖w k • F k‖ := by
  rw [pulseSynth_eq_fourier]; exact Real.norm_fourier_le_integral_norm _ _

theorem continuous_pulseSynth {w : ℝ → ℂ} {F : ℝ → E} (hg : Integrable (fun k => w k • F k)) :
    Continuous (pulseSynth w F) := by
  have h := (continuous_fourier_of_integrable hg).comp (continuous_id.div_const (2 * Real.pi))
  refine h.congr fun t => ?_
  simp only [Function.comp_apply, id]
  rw [pulseSynth_eq_fourier]

/-- **Pulse-noise stability of the regularized time-to-frequency recovery.** For every accuracy
`ε > 0` there is a regularization scale `c₀` such that for every `c ≥ c₀`, every noise level `δ`
and every measured time record `s` within `δ` (sup norm) of the exact pulse echo, the recovered
spectral sample is within `ε + δ √(π c) / (2π)` of the exact weighted far-field datum
`w(k) F(k)`. -/
theorem pulse_noise_stability [CompleteSpace E] {w : ℝ → ℂ} {F : ℝ → E}
    (hg : Integrable (fun k => w k • F k)) {k : ℝ} (hk : ContinuousAt (fun k => w k • F k) k) :
    ∀ ε > 0, ∃ c₀ > 0, ∀ c ≥ c₀, ∀ (δ : ℝ) (s : ℝ → E), AEStronglyMeasurable s →
      (∀ t, ‖s t - pulseSynth w F t‖ ≤ δ) →
      ‖gaussRecover c s k - w k • F k‖ ≤ ε + δ * Real.sqrt (Real.pi * c) / (2 * Real.pi) := by
  intro ε hε
  have hlim := tendsto_gaussRecover_fourier hg hk
  have hlim' : Tendsto (fun c => gaussRecover c (pulseSynth w F) k) atTop
      (𝓝 (w k • F k)) := by
    refine hlim.congr fun c => ?_
    congr 1; funext t; rw [pulseSynth_eq_fourier]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim' ε hε
  refine ⟨max N 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun c hc δ s hs hsn => ?_⟩
  have hcpos : 0 < c := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hc)
  have hex := continuous_pulseSynth hg
  have hB := norm_pulseSynth_le w F
  have hsB : ∀ t, ‖s t‖ ≤ δ + ∫ k, ‖w k • F k‖ := fun t => by
    calc ‖s t‖ = ‖(s t - pulseSynth w F t) + pulseSynth w F t‖ := by rw [sub_add_cancel]
      _ ≤ ‖s t - pulseSynth w F t‖ + ‖pulseSynth w F t‖ := norm_add_le _ _
      _ ≤ δ + ∫ k, ‖w k • F k‖ := add_le_add (hsn t) (hB t)
  have hsplit : gaussRecover c s k - w k • F k =
      (gaussRecover c s k - gaussRecover c (pulseSynth w F) k) +
        (gaussRecover c (pulseSynth w F) k - w k • F k) := by abel
  rw [hsplit, gaussRecover_sub hcpos hs hex.aestronglyMeasurable hsB hB k]
  have h1 := norm_gaussRecover_le hcpos (n := s - pulseSynth w F) (fun t => hsn t) k
  have h2 : ‖gaussRecover c (pulseSynth w F) k - w k • F k‖ < ε := by
    rw [← dist_eq_norm]; exact hN c ((le_max_left _ _).trans hc)
  calc _ ≤ ‖gaussRecover c (s - pulseSynth w F) k‖ +
        ‖gaussRecover c (pulseSynth w F) k - w k • F k‖ := norm_add_le _ _
    _ ≤ δ * Real.sqrt (Real.pi * c) / (2 * Real.pi) + ε := add_le_add h1 h2.le
    _ = ε + δ * Real.sqrt (Real.pi * c) / (2 * Real.pi) := add_comm _ _

/-- **Convergent regularized pulse inversion under vanishing noise** (parameter choice `c = δ⁻¹`):
for any family of measured time records `s δ` within `δ` of the exact pulse echo, the regularized
recovery `R_{δ⁻¹}(s δ)(k)` converges to the exact weighted datum `w(k) F(k)` as `δ → 0⁺`. -/
theorem tendsto_gaussRecover_noisy [CompleteSpace E] {w : ℝ → ℂ} {F : ℝ → E}
    (hg : Integrable (fun k => w k • F k)) {k : ℝ} (hk : ContinuousAt (fun k => w k • F k) k)
    (s : ℝ → ℝ → E) (hs : ∀ δ, AEStronglyMeasurable (s δ))
    (hnoise : ∀ δ > 0, ∀ t, ‖s δ t - pulseSynth w F t‖ ≤ δ) :
    Tendsto (fun δ => gaussRecover δ⁻¹ (s δ) k) (𝓝[>] 0) (𝓝 (w k • F k)) := by
  have hlim : Tendsto (fun c => gaussRecover c (pulseSynth w F) k) atTop
      (𝓝 (w k • F k)) := by
    refine (tendsto_gaussRecover_fourier hg hk).congr fun c => ?_
    congr 1; funext t; rw [pulseSynth_eq_fourier]
  have h1 := (tendsto_iff_norm_sub_tendsto_zero.mp hlim).comp tendsto_inv_nhdsGT_zero
  have h3 : Tendsto (fun δ : ℝ => Real.sqrt (Real.pi * δ) / (2 * Real.pi)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun δ : ℝ => Real.sqrt (Real.pi * δ) / (2 * Real.pi)) := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  have hsum := h1.add h3
  rw [zero_add] at hsum
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ =>
    norm_nonneg _) ?_ hsum)
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  have hc : 0 < δ⁻¹ := inv_pos.mpr hδ
  have hex := continuous_pulseSynth hg
  have hB := norm_pulseSynth_le w F
  have hsB : ∀ t, ‖s δ t‖ ≤ δ + ∫ k, ‖w k • F k‖ := fun t => by
    calc ‖s δ t‖ = ‖(s δ t - pulseSynth w F t) + pulseSynth w F t‖ := by rw [sub_add_cancel]
      _ ≤ ‖s δ t - pulseSynth w F t‖ + ‖pulseSynth w F t‖ := norm_add_le _ _
      _ ≤ δ + ∫ k, ‖w k • F k‖ := add_le_add (hnoise δ hδ t) (hB t)
  have hsplit : gaussRecover δ⁻¹ (s δ) k - w k • F k =
      (gaussRecover δ⁻¹ (s δ) k - gaussRecover δ⁻¹ (pulseSynth w F) k) +
        (gaussRecover δ⁻¹ (pulseSynth w F) k - w k • F k) := by abel
  have hn := norm_gaussRecover_le hc (n := s δ - pulseSynth w F) (fun t => hnoise δ hδ t) k
  have hsq : δ * Real.sqrt (Real.pi * δ⁻¹) = Real.sqrt (Real.pi * δ) := by
    rw [show Real.pi * δ = (Real.pi * δ⁻¹) * δ ^ 2 by field_simp,
      Real.sqrt_mul' (Real.pi * δ⁻¹) (sq_nonneg δ), Real.sqrt_sq hδ.le, mul_comm]
  rw [hsq] at hn
  rw [hsplit, gaussRecover_sub hc (hs δ) hex.aestronglyMeasurable hsB hB k]
  simp only [Function.comp_apply]
  calc _ ≤ ‖gaussRecover δ⁻¹ (s δ - pulseSynth w F) k‖ +
        ‖gaussRecover δ⁻¹ (pulseSynth w F) k - w k • F k‖ := norm_add_le _ _
    _ ≤ _ := by linarith

/-- Exact time-to-frequency inversion `s ↦ (2π)⁻¹ ∫ e^{ikt} s(t) dt`. -/
def pulseInvert (s : ℝ → E) (k : ℝ) : E :=
  ((2 * Real.pi)⁻¹ : ℂ) • ∫ t : ℝ, cexp (I * k * t) • s t

/-- The weighted spectrum `w • F` of a smooth pulse against a smooth data family, as a Schwartz
function. -/
def weightedSchwartz {w : ℝ → ℂ} {F : ℝ → E} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hF : ContDiff ℝ ∞ F) : SchwartzMap ℝ E :=
  (hwc.smul_right (f' := F)).toSchwartzMap (hw.smul hF)

theorem weightedSchwartz_apply {w : ℝ → ℂ} {F : ℝ → E} (hw : ContDiff ℝ ∞ w)
    (hwc : HasCompactSupport w) (hF : ContDiff ℝ ∞ F) (k : ℝ) :
    weightedSchwartz hw hwc hF k = w k • F k := rfl

/-- **Exact time-to-frequency inversion of a smooth pulse echo.** -/
theorem pulseInvert_pulseSynth [CompleteSpace E] {w : ℝ → ℂ} {F : ℝ → E} (hw : ContDiff ℝ ∞ w)
    (hwc : HasCompactSupport w) (hF : ContDiff ℝ ∞ F) (k : ℝ) :
    pulseInvert (pulseSynth w F) k = w k • F k := by
  set G := weightedSchwartz hw hwc hF
  have hG : (G : ℝ → E) = fun k => w k • F k := rfl
  have hpi : 0 < 2 * Real.pi := by positivity
  have hsub := Measure.integral_comp_mul_left
    (fun t : ℝ => cexp (I * k * t) • pulseSynth w F t) (2 * Real.pi)
  rw [abs_of_pos (inv_pos.mpr hpi)] at hsub
  have hcast : ((2 * Real.pi)⁻¹ : ℂ) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; ring
  rw [pulseInvert, hcast, Complex.coe_smul, ← hsub]
  have hinv : 𝓕⁻ (𝓕 (G : ℝ → E)) k = G k :=
    congrFun (G.continuous.fourierInv_fourier_eq G.integrable (𝓕 G).integrable) k
  rw [hG] at hinv
  beta_reduce at hinv
  rw [← hinv, Real.fourierInv_eq']
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  beta_reduce
  rw [pulseSynth_eq_fourier]
  have hw' : 2 * Real.pi * ξ / (2 * Real.pi) = ξ := by field_simp
  have hexp : I * (k : ℂ) * ((2 * Real.pi * ξ : ℝ) : ℂ) = ((2 * Real.pi * ⟪ξ, k⟫ : ℝ) : ℂ) * I := by
    have hin : (⟪ξ, k⟫ : ℝ) = k * ξ := by simp only [RCLike.inner_apply, conj_trivial]
    rw [hin]; push_cast; ring
  rw [hw', hexp]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Plancherel energy identity for pulse echoes**: the time-domain echo energy equals `2π` times
the pulse-weighted frequency-domain energy of the far-field amplitudes. -/
theorem pulseSynth_energy {w : ℝ → ℂ} {F : ℝ → H} (hw : ContDiff ℝ ∞ w)
    (hwc : HasCompactSupport w) (hF : ContDiff ℝ ∞ F) :
    ∫ t : ℝ, ‖pulseSynth w F t‖ ^ 2 = 2 * Real.pi * ∫ k : ℝ, ‖w k • F k‖ ^ 2 := by
  set G := weightedSchwartz hw hwc hF
  have hP := SchwartzMap.integral_norm_sq_fourier G
  rw [SchwartzMap.fourier_coe] at hP
  have hG : (G : ℝ → H) = fun k => w k • F k := rfl
  rw [hG] at hP
  have hsub := Measure.integral_comp_div (fun ξ : ℝ => ‖𝓕 (fun k => w k • F k) ξ‖ ^ 2)
    (2 * Real.pi)
  rw [abs_of_pos (by positivity), smul_eq_mul, hP] at hsub
  rw [← hsub]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only
  rw [pulseSynth_eq_fourier]

end PulseAnalysis

/-! ### Section 2: incident pulses, Born echoes, Fourier slice, time-domain Radon identity -/

section BornPulse

/-- **The incident pulse is a travelling wave**: synthesizing the plane waves `e^{ik⟨x,θ⟩}` with
spectrum `w` gives the profile `P_w(t - ⟨x, θ⟩)`, `P_w = pulseSynth w 1`. -/
theorem pulseSynth_planeWave (w : ℝ → ℂ) (θ x : R3) (t : ℝ) :
    pulseSynth w (fun k => planeWaveFun k θ x) t =
      pulseSynth w (fun _ => (1 : ℂ)) (t - ⟪x, θ⟫) := by
  unfold pulseSynth
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  simp only [planeWaveFun, smul_eq_mul, mul_one, mul_assoc]
  rw [← Complex.exp_add]
  congr 2
  push_cast
  ring

variable {X : Set R3} {hX : MeasurableSet X}

/-- The scatterer contrast as a function on `ℝ³`, `1_X η`. -/
def contrastFun (η : SupportedL2 X hX) : R3 → ℂ :=
  X.indicator ((η : L2R 3) : R3 → ℂ)

theorem integrable_contrastFun (η : SupportedL2 X hX) {R : ℝ}
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) : Integrable (contrastFun η) := by
  have hfin : volume X < ⊤ := (measure_mono hXsub).trans_lt measure_closedBall_lt_top
  have hm : MemLp ((η : L2R 3) : R3 → ℂ) 2 (volume.restrict X) :=
    (Lp.memLp (η : L2R 3)).restrict X
  have : IsFiniteMeasure (volume.restrict X) := isFiniteMeasure_restrict.mpr hfin.ne
  exact (integrable_indicator_iff hX).mpr (hm.integrable one_le_two)

theorem integrable_moment_contrastFun (η : SupportedL2 X hX) {R : ℝ}
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (n : ℕ) :
    Integrable (fun v : R3 => ‖v‖ ^ n * ‖contrastFun η v‖) := by
  have hf := integrable_contrastFun η hXsub
  refine (hf.norm.const_mul (R ^ n)).mono'
    ((continuous_norm.pow n).aestronglyMeasurable.mul hf.norm.aestronglyMeasurable)
    (Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  by_cases hv : v ∈ X
  · have hvR : ‖v‖ ≤ R := by simpa using hXsub hv
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg v) hvR n) (norm_nonneg _)
  · simp [contrastFun, Set.indicator_of_notMem hv]

/-- **Born far-field echo** at wavenumber `k`: the far-field amplitude of the first-Born field
(internal field = incident plane wave), `A_k^{Born}(obs; θ) = farFieldAmplitude3D k η u₀ obs`. -/
def bornEcho (η : SupportedL2 X hX) (θ obs : R3) (k : ℝ) : ℂ :=
  farFieldAmplitude3D k η (incidentPlaneWave k θ X) obs

/-- **Fourier slice form of the Born echo**: `A_k^{Born} = (k² / 4π) 𝓕(1_X η)((k / 2π)(obs - θ))`,
i.e. as `k` varies the Born echoes sample `𝓕(1_X η)` along the momentum-transfer line
`ℝ (obs - θ)`. -/
theorem bornEcho_eq_slice (η : SupportedL2 X hX) (θ obs : R3) (k : ℝ) :
    bornEcho η θ obs k = ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) *
      𝓕 (contrastFun η) ((k / (2 * Real.pi)) • (obs - θ)) := by
  rw [bornEcho, farFieldAmplitude3D_eq_fourier k θ obs]
  congr 1
  apply Real.fourier_congr_ae
  have hu := incidentPlaneWave_coeFn k θ X
  rw [Filter.EventuallyEq, ae_restrict_iff' hX] at hu
  filter_upwards [hu] with x hx
  by_cases hxX : x ∈ X
  · simp only [scatteredSourceFun, contrastFun, Set.indicator_of_mem hxX, hx hxX]
    rw [mul_assoc, ← mul_one ((η : L2R 3) x)]
    congr 1
    · rw [mul_one]
    · unfold planeWaveFun
      rw [← Complex.exp_add, ← Complex.exp_zero]
      congr 1
      push_cast
      ring
  · simp [scatteredSourceFun, contrastFun, Set.indicator_of_notMem hxX]

/-- The Born echo is a smooth function of the wavenumber (compactly supported contrast). -/
theorem contDiff_bornEcho (η : SupportedL2 X hX) {R : ℝ}
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (θ obs : R3) :
    ContDiff ℝ ∞ (bornEcho η θ obs) := by
  have hF : ContDiff ℝ ∞ (𝓕 (contrastFun η)) :=
    Real.contDiff_fourier (N := ⊤) fun n _ => integrable_moment_contrastFun η hXsub n
  have hlin : ContDiff ℝ ∞ (fun k : ℝ => (k / (2 * Real.pi)) • (obs - θ)) :=
    (contDiff_id.div_const _).smul contDiff_const
  have hc : ContDiff ℝ ∞ (fun k : ℝ => ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ)) :=
    ofRealCLM.contDiff.comp ((contDiff_id.pow 2).div_const _)
  have heq : bornEcho η θ obs = fun k => ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) *
      𝓕 (contrastFun η) ((k / (2 * Real.pi)) • (obs - θ)) :=
    funext fun k => bornEcho_eq_slice η θ obs k
  rw [heq]
  exact hc.mul (hF.comp hlin)

/-- The **pulse-filtered ridge kernel** `W_w(τ) = ∫ w(k) (k² / 4π) e^{-ikτ} dk`. -/
def radonKernel (w : ℝ → ℂ) (τ : ℝ) : ℂ :=
  ∫ k : ℝ, w k * ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) * cexp (-(I * k * τ))

/-- **Time-domain Born / Radon identity.** The time-domain Born echo is the contrast integrated
against the ridge function `y ↦ W_w(t + ⟨y, obs - θ⟩)`; equivalently it is the 1D convolution of the
Radon projection of `1_X η` across the planes `⟨y, obs - θ⟩ = σ` with the filtered pulse `W_w`. -/
theorem pulseSynth_bornEcho_eq_ridge {w : ℝ → ℂ} (hw : Continuous w) (hwc : HasCompactSupport w)
    (η : SupportedL2 X hX) {R : ℝ} (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (θ obs : R3)
    (t : ℝ) :
    pulseSynth w (bornEcho η θ obs) t =
      ∫ y : R3, contrastFun η y * radonKernel w (t + ⟪y, obs - θ⟫) := by
  have hf := integrable_contrastFun η hXsub
  set Φ : ℝ → R3 → ℂ := fun k y =>
    w k * ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) * cexp (-(I * k * (t + ⟪y, obs - θ⟫))) * contrastFun η y
    with hΦ
  have h1 : pulseSynth w (bornEcho η θ obs) t = ∫ k : ℝ, ∫ y : R3, Φ k y := by
    unfold pulseSynth
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    beta_reduce
    rw [bornEcho_eq_slice, Real.fourier_eq', smul_eq_mul, ← integral_const_mul,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    beta_reduce
    have hexp : cexp (-(I * k * t)) *
        cexp (((-2 * Real.pi * ⟪y, (k / (2 * Real.pi)) • (obs - θ)⟫ : ℝ) : ℂ) * I) =
        cexp (-(I * k * (t + ⟪y, obs - θ⟫))) := by
      rw [← Complex.exp_add, real_inner_smul_right]
      congr 1
      have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast
      field_simp
      ring
    rw [hΦ, smul_eq_mul]
    beta_reduce
    rw [← hexp]
    ring
  have hW : Integrable (fun k : ℝ => ‖w k‖ * |k ^ 2 / (4 * Real.pi)|) :=
    (hw.norm.mul (by fun_prop)).integrable_of_hasCompactSupport hwc.norm.mul_right
  have hint : Integrable (Function.uncurry Φ) (volume.prod volume) := by
    refine (hW.mul_prod hf.norm).mono' ?_ (Eventually.of_forall fun z => ?_)
    · have hc : Continuous (fun z : ℝ × R3 =>
          w z.1 * ((z.1 ^ 2 / (4 * Real.pi) : ℝ) : ℂ) *
            cexp (-(I * z.1 * (t + ⟪z.2, obs - θ⟫)))) := by
        fun_prop
      exact hc.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd
    · obtain ⟨k, y⟩ := z
      simp only [Function.uncurry_apply_pair, hΦ, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have he : ‖cexp (-(I * k * (t + ⟪y, obs - θ⟫)))‖ = 1 := by
        rw [show -(I * k * (t + ⟪y, obs - θ⟫)) = ((-(k * (t + ⟪y, obs - θ⟫)) : ℝ) : ℂ) * I by
            push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [he, mul_one]
  rw [h1, integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  beta_reduce
  rw [radonKernel, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  simp only [hΦ]
  push_cast
  ring_nf

/-- **Plancherel energy identity for Born pulse echoes**: the total time-domain echo energy equals
`2π` times the pulse-weighted energy of the Born far-field amplitudes over all wavenumbers. -/
theorem bornPulse_energy_identity {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (η : SupportedL2 X hX) {R : ℝ} (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (θ obs : R3) :
    ∫ t : ℝ, ‖pulseSynth w (bornEcho η θ obs) t‖ ^ 2 =
      2 * Real.pi * ∫ k : ℝ, ‖w k * bornEcho η θ obs k‖ ^ 2 :=
  pulseSynth_energy hw hwc (contDiff_bornEcho η hXsub θ obs)

/-- **Time-domain Born-to-Fourier slice identity**: the temporal Fourier transform of the
time-domain Born echo at frequency `k` is the pulse-weighted Fourier slice
`w(k) (k² / 4π) 𝓕(1_X η)((k / 2π)(obs - θ))`. -/
theorem pulseInvert_bornEcho {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (η : SupportedL2 X hX) {R : ℝ} (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (θ obs : R3) (k : ℝ) :
    pulseInvert (pulseSynth w (bornEcho η θ obs)) k =
      w k * ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) *
        𝓕 (contrastFun η) ((k / (2 * Real.pi)) • (obs - θ)) := by
  rw [pulseInvert_pulseSynth hw hwc (contDiff_bornEcho η hXsub θ obs), smul_eq_mul,
    bornEcho_eq_slice, mul_assoc]

/-- **Closed-form recovery of the Fourier slice from the time-domain Born echo**: at every
wavenumber in the pulse band (`w k ≠ 0`, which forces `k ≠ 0` because `0 ∉ tsupport w`),
`𝓕(1_X η)((k / 2π)(obs - θ)) = (4π / k²) w(k)⁻¹ (2π)⁻¹ ∫ e^{ikt} s(t) dt`. -/
theorem bornPulse_slice_recovery {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hw0 : (0 : ℝ) ∉ tsupport w) (η : SupportedL2 X hX) {R : ℝ}
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (θ obs : R3) {k : ℝ} (hk : w k ≠ 0) :
    𝓕 (contrastFun η) ((k / (2 * Real.pi)) • (obs - θ)) =
      ((4 * Real.pi / k ^ 2 : ℝ) : ℂ) * (w k)⁻¹ *
        pulseInvert (pulseSynth w (bornEcho η θ obs)) k := by
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hw0 (subset_tsupport w hk)
  rw [pulseInvert_bornEcho hw hwc η hXsub θ obs k]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk0
  push_cast
  field_simp

end BornPulse

/-! ### Section 3: pulse-synthesized nonlinear inversion -/

section NonlinearPulse

variable {X Y : Set R3} {hX : MeasurableSet X} {hY : MeasurableSet Y}

/-- The **nonlinear multi-frequency scattering data** `k ↦ Φ_k(η) ∈ L²(ℝ³)` of the literal 3D
Helmholtz Lippmann–Schwinger system (masked nonlinear far-field data at wavenumber `k`). -/
def nonlinearData (θ : R3) (hX : MeasurableSet X) (hY : MeasurableSet Y) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) (k : ℝ) : L2R 3 :=
  (helmholtz3DSystem k θ hX hY hR hXsub).forwardMap η

/-- **Pulse-synthesized nonlinear inversion with pulse-noise stability.** Let the nonlinear data
family `D(k) = Φ_k(η)` be pulse-integrable and continuous at a wavenumber `k` of the pulse band
(`w k ≠ 0`), where the contrast satisfies the per-frequency Born-radius threshold. Then, with the
closed-form super-resolved left inverse `K_SR` (independent of `k`):
1. the regularized time-to-frequency recovery of the time-domain pulse record converges to `D(k)`;
2. the closed-form Inverse Born Series applied to `w(k)⁻¹ lim_{c→∞} R_c(s)(k)` recovers `η`
   exactly from the time-domain record `s = pulseSynth w D` alone;
3. for every family of time records `s δ` within `δ` (sup norm) of the exact record, the recovered
   frequency datum `w(k)⁻¹ R_{δ⁻¹}(s δ)(k)` converges to `D(k)` as `δ → 0⁺`. -/
theorem pulseSynthesized_nonlinear_inversion {w : ℝ → ℂ} (θ : R3) (hX : MeasurableSet X)
    (hY : MeasurableSet Y) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {α : ℝ} (hnorm : ‖(spatialProj X hX).comp (spectralProj Y hY)‖ ≤ α) (hα : α < 1)
    (η : SupportedL2 X hX) {k : ℝ} (hk : w k ≠ 0)
    (hthr : k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ < sharpDataRadius ((1 - α)⁻¹) / 2)
    (hDint : Integrable (fun k => w k • nonlinearData θ hX hY hR hXsub η k))
    (hDcont : ContinuousAt (fun k => w k • nonlinearData θ hX hY hR hXsub η k) k) :
    let D := nonlinearData θ hX hY hR hXsub η
    let S := helmholtz3DSystem k θ hX hY hR hXsub
    ∃ K_SR : L2R 3 →L[ℂ] SupportedL2 X hX,
      ‖K_SR‖ ≤ (1 - α)⁻¹ ∧
      Tendsto (fun c => (w k)⁻¹ • gaussRecover c (pulseSynth w D) k) atTop (𝓝 (D k)) ∧
      HasSum (S.invBornTerm K_SR
        ((w k)⁻¹ • limUnder atTop (fun c => gaussRecover c (pulseSynth w D) k))) η ∧
      ∀ s : ℝ → ℝ → L2R 3, (∀ δ, AEStronglyMeasurable (s δ)) →
        (∀ δ > 0, ∀ t, ‖s δ t - pulseSynth w D t‖ ≤ δ) →
        Tendsto (fun δ => (w k)⁻¹ • gaussRecover δ⁻¹ (s δ) k) (𝓝[>] 0) (𝓝 (D k)) := by
  intro D S
  obtain ⟨K_SR, hK, -, hrec⟩ := helmholtz3D_closedForm_of_contraction k θ hX hY hR hXsub hnorm hα
  have hlim0 : Tendsto (fun c => gaussRecover c (pulseSynth w D) k) atTop (𝓝 (w k • D k)) := by
    refine (tendsto_gaussRecover_fourier hDint hDcont).congr fun c => ?_
    congr 1; funext t; rw [pulseSynth_eq_fourier]
  have hinv : (w k)⁻¹ • (w k • D k) = D k := by rw [smul_smul, inv_mul_cancel₀ hk, one_smul]
  have hlim : Tendsto (fun c => (w k)⁻¹ • gaussRecover c (pulseSynth w D) k) atTop (𝓝 (D k)) := by
    have := hlim0.const_smul (w k)⁻¹
    rwa [hinv] at this
  refine ⟨K_SR, hK, hlim, ?_, fun s hs hnoise => ?_⟩
  · rw [hlim0.limUnder_eq, hinv]
    exact (hrec η hthr).2
  · have := (tendsto_gaussRecover_noisy hDint hDcont s hs hnoise).const_smul (w k)⁻¹
    rwa [hinv] at this

end NonlinearPulse


/-! ### Section 4: continuity of the nonlinear scattering data in the wavenumber -/

section WavenumberContinuity

variable {X Y : Set R3}

theorem norm_cexp_I_sub_le (a b : ℝ) : ‖cexp (I * a) - cexp (I * b)‖ ≤ |a - b| := by
  have h : cexp (I * a) - cexp (I * b) = cexp (I * b) * (cexp (I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, show I * (b : ℂ) = (b : ℂ) * I by ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)

theorem norm_planeWaveFun_sub_le {R : ℝ} (θ x : R3) (hx : ‖x‖ ≤ R) (k k' : ℝ) :
    ‖planeWaveFun k θ x - planeWaveFun k' θ x‖ ≤ |k - k'| * (R * ‖θ‖) := by
  unfold planeWaveFun
  rw [show I * (k : ℂ) * (⟪x, θ⟫ : ℂ) = I * ((k * ⟪x, θ⟫ : ℝ) : ℂ) by push_cast; ring,
    show I * (k' : ℂ) * (⟪x, θ⟫ : ℂ) = I * ((k' * ⟪x, θ⟫ : ℝ) : ℂ) by push_cast; ring]
  refine (norm_cexp_I_sub_le _ _).trans ?_
  rw [← sub_mul, abs_mul]
  gcongr
  calc |⟪x, θ⟫| ≤ ‖x‖ * ‖θ‖ := abs_real_inner_le_norm x θ
    _ ≤ R * ‖θ‖ := by gcongr

theorem norm_LInf_le_of_ae {f : LInfR3 X} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂((volume : Measure R3).restrict X), ‖f x‖ ≤ C) : ‖f‖ ≤ C := by
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
  exact ENNReal.toReal_le_of_le_ofReal hC (eLpNormEssSup_le_of_ae_bound h)

theorem ae_norm_le_norm_LInf (u : LInfR3 X) :
    ∀ᵐ x ∂((volume : Measure R3).restrict X), ‖u x‖ ≤ ‖u‖ := by
  have hne : eLpNormEssSup (u : R3 → ℂ) ((volume : Measure R3).restrict X) ≠ ⊤ := by
    have := (Lp.memLp u).eLpNorm_ne_top
    rwa [eLpNorm_exponent_top (Lp.aestronglyMeasurable u)] at this
  filter_upwards [ae_le_eLpNormEssSup (f := (u : R3 → ℂ)) (μ := (volume : Measure R3).restrict X)]
    with x hx
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable u)]
  calc ‖u x‖ = (‖u x‖ₑ).toReal := (toReal_eNorm _).symm
    _ ≤ _ := ENNReal.toReal_mono hne hx

theorem mem_closedBall_norm_le {R : ℝ} {x : R3} (hx : x ∈ Metric.closedBall (0 : R3) R) :
    ‖x‖ ≤ R := by simpa using hx

/-- Lipschitz dependence of the incident plane wave on the wavenumber, in `L^∞(X)`. -/
theorem norm_incidentPlaneWave_sub_le (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (θ : R3) (k k' : ℝ) :
    ‖incidentPlaneWave k θ X - incidentPlaneWave k' θ X‖ ≤ |k - k'| * (R * ‖θ‖) := by
  apply norm_LInf_le_of_ae (by positivity)
  filter_upwards [Lp.coeFn_sub (incidentPlaneWave k θ X) (incidentPlaneWave k' θ X),
    incidentPlaneWave_coeFn k θ X, incidentPlaneWave_coeFn k' θ X, ae_restrict_mem hX]
    with x h1 h2 h3 hx
  rw [h1, Pi.sub_apply, h2, h3]
  exact norm_planeWaveFun_sub_le θ x (mem_closedBall_norm_le (hXsub hx)) k k'

theorem norm_scatteredSourceOp_sub_le (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (θ : R3) (k k' : ℝ) (η : SupportedL2 X hX)
    (u : LInfR3 X) :
    ‖scatteredSourceOp k θ hX η u - scatteredSourceOp k' θ hX η u‖ ≤
      |k - k'| * (R * ‖θ‖) * ‖η‖ * ‖u‖ := by
  have hc : 0 ≤ |k - k'| * (R * ‖θ‖) * ‖u‖ := by positivity
  have key : ‖scatteredSourceOp k θ hX η u - scatteredSourceOp k' θ hX η u‖ ≤
      (|k - k'| * (R * ‖θ‖) * ‖u‖) * ‖(η : L2R 3)‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    have hu := ae_norm_le_norm_LInf u
    rw [ae_restrict_iff' hX] at hu
    filter_upwards [Lp.coeFn_sub (scatteredSourceOp k θ hX η u) (scatteredSourceOp k' θ hX η u),
      scatteredSourceOp_coeFn k θ hX η u, scatteredSourceOp_coeFn k' θ hX η u, hu]
      with x h1 h2 h3 hux
    rw [h1, Pi.sub_apply, h2, h3]
    by_cases hx : x ∈ X
    · simp only [scatteredSourceFun, Set.indicator_of_mem hx]
      rw [← mul_sub, norm_mul, norm_mul]
      have hpw := norm_planeWaveFun_sub_le θ x (mem_closedBall_norm_le (hXsub hx)) (-k) (-k')
      rw [show -k - -k' = -(k - k') by ring, abs_neg] at hpw
      calc ‖(η : L2R 3) x‖ * ‖u x‖ * ‖planeWaveFun (-k) θ x - planeWaveFun (-k') θ x‖
          ≤ ‖(η : L2R 3) x‖ * ‖u‖ * (|k - k'| * (R * ‖θ‖)) := by
            gcongr
            exact hux hx
        _ = |k - k'| * (R * ‖θ‖) * ‖u‖ * ‖(η : L2R 3) x‖ := by ring
    · simp only [scatteredSourceFun, Set.indicator_of_notMem hx, sub_self, norm_zero]
      positivity
  calc _ ≤ (|k - k'| * (R * ‖θ‖) * ‖u‖) * ‖(η : L2R 3)‖ := key
    _ = |k - k'| * (R * ‖θ‖) * ‖η‖ * ‖u‖ := by
      rw [show ‖(η : L2R 3)‖ = ‖η‖ from rfl]; ring

theorem norm_helmholtzMaskedMeasBilin_sub_apply_le (hX : MeasurableSet X)
    (hY : MeasurableSet Y) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (θ : R3) (k k' : ℝ) (η : SupportedL2 X hX) (u : LInfR3 X) :
    ‖helmholtzMaskedMeasBilin k θ hX hY η u - helmholtzMaskedMeasBilin k' θ hX hY η u‖ ≤
      |k - k'| * (R * ‖θ‖) * ‖η‖ * ‖u‖ := by
  simp only [helmholtzMaskedMeasBilin, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk, ContinuousLinearMap.comp_apply]
  rw [← map_sub]
  calc ‖spectralProj Yᶜ hY.compl (scatteredSourceOp k θ hX η u - scatteredSourceOp k' θ hX η u)‖
      ≤ ‖spectralProj Yᶜ hY.compl‖ *
          ‖scatteredSourceOp k θ hX η u - scatteredSourceOp k' θ hX η u‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * (|k - k'| * (R * ‖θ‖) * ‖η‖ * ‖u‖) :=
        mul_le_mul (norm_spectralProj_le_one Yᶜ hY.compl)
          (norm_scatteredSourceOp_sub_le hX hR hXsub θ k k' η u) (norm_nonneg _) zero_le_one
    _ = |k - k'| * (R * ‖θ‖) * ‖η‖ * ‖u‖ := one_mul _

/-- Lipschitz dependence of the nonlinear masked measurement operator on the wavenumber. -/
theorem norm_helmholtzMaskedMeasBilin_sub_le (hX : MeasurableSet X) (hY : MeasurableSet Y)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (θ : R3) (k k' : ℝ) :
    ‖helmholtzMaskedMeasBilin k θ hX hY - helmholtzMaskedMeasBilin k' θ hX hY‖ ≤
      |k - k'| * (R * ‖θ‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  rw [sub_apply, sub_apply]
  exact norm_helmholtzMaskedMeasBilin_sub_apply_le hX hY hR hXsub θ k k' η u

theorem norm_helmholtzGreen3D_sub_le (k k' : ℝ) (z : R3) :
    ‖helmholtzGreen3D k z - helmholtzGreen3D k' z‖ ≤
      |k - k'| * ‖z‖ * ‖helmholtzGreen3D 0 z‖ := by
  rw [norm_helmholtzGreen3D]
  unfold helmholtzGreen3D
  rw [← sub_div, norm_div]
  have hden : ‖((4 * Real.pi * ‖z‖ : ℝ) : ℂ)‖ = 4 * Real.pi * ‖z‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [hden, div_eq_mul_inv]
  gcongr
  rw [show I * (k : ℂ) * ((‖z‖ : ℝ) : ℂ) = I * ((k * ‖z‖ : ℝ) : ℂ) by push_cast; ring,
    show I * (k' : ℂ) * ((‖z‖ : ℝ) : ℂ) = I * ((k' * ‖z‖ : ℝ) : ℂ) by push_cast; ring]
  refine (norm_cexp_I_sub_le _ _).trans (le_of_eq ?_)
  rw [← sub_mul, abs_mul, abs_of_nonneg (norm_nonneg z)]

/-- Hölder (`L² × L²`) bound for the scalar `G_k`-weighted lintegral. -/
theorem lintegral_green_mul_le (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) (u : LInfR3 X) {x : R3}
    (hx : x ∈ X) :
    ∫⁻ y in X, ‖helmholtzGreen3D k (x - y)‖ₑ * ‖(η : L2R 3) y * u y‖ₑ ≤
      ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖) := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  have hG_mble : Measurable (fun y : R3 => helmholtzGreen3D k (x - y)) :=
    (measurable_helmholtzGreen3D k).comp (measurable_const.sub measurable_id)
  have hηu_mble : AEStronglyMeasurable (fun y : R3 => (η : L2R 3) y * u y) μX :=
    (Lp.aestronglyMeasurable (η : L2R 3)).restrict.mul (Lp.aestronglyMeasurable u)
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μX Real.HolderConjugate.two_two
    hG_mble.eNorm.aemeasurable hηu_mble.eNorm
  have hG_sq : (∫⁻ y, ‖helmholtzGreen3D k (x - y)‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi))) := by
    have hr2 : (fun y : R3 => ‖helmholtzGreen3D k (x - y)‖ₑ ^ (2 : ℝ)) =
        fun y : R3 => ‖helmholtzGreen3D k (x - y)‖ₑ ^ (2 : ℕ) := by
      ext y; exact ENNReal.rpow_two _
    rw [hr2]
    calc (∫⁻ y, ‖helmholtzGreen3D k (x - y)‖ₑ ^ (2 : ℕ) ∂μX) ^ (1 / 2 : ℝ)
        ≤ (ENNReal.ofReal (R / (2 * Real.pi))) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow
            (lintegral_eNorm_sq_helmholtzGreen3D_sub_le k hX hR hXsub hx) (by norm_num)
      _ = ENNReal.ofReal ((R / (2 * Real.pi)) ^ (1 / 2 : ℝ)) :=
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      _ = ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi))) := by
          rw [Real.sqrt_eq_rpow]
  have hηu_sq := lintegral_eNorm_sq_mul_le η u
  calc ∫⁻ y in X, ‖helmholtzGreen3D k (x - y)‖ₑ * ‖(η : L2R 3) y * u y‖ₑ
      = ∫⁻ y, ((fun y => ‖helmholtzGreen3D k (x - y)‖ₑ) *
          (fun y => ‖(η : L2R 3) y * u y‖ₑ)) y ∂μX := rfl
    _ ≤ (∫⁻ y, ‖helmholtzGreen3D k (x - y)‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) *
          (∫⁻ y, ‖(η : L2R 3) y * u y‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) := h1
    _ ≤ ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi))) *
          (ENNReal.ofReal ‖η‖ * ENNReal.ofReal ‖u‖) :=
        mul_le_mul' hG_sq hηu_sq
    _ = ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖) := by
        rw [← ENNReal.ofReal_mul (norm_nonneg η), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
          mul_assoc]

/-- Pointwise wavenumber-Lipschitz bound for the 3D volume potential on the scatterer. -/
theorem norm_helmholtzVolumeRaw_sub_le (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (k k' : ℝ) (η : SupportedL2 X hX)
    (u : LInfR3 X) {x : R3} (hx : x ∈ X) :
    ‖helmholtzVolumeRaw k' η u x - helmholtzVolumeRaw k η u x‖ ≤
      (|k' ^ 2 - k ^ 2| + k ^ 2 * (2 * R * |k' - k|)) *
        (Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖) := by
  set C := Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖
  have hI' := integrable_helmholtzGreen_mul k' hR hXsub η u hx
  have hI := integrable_helmholtzGreen_mul k hR hXsub η u hx
  set Ik' := ∫ y in X, helmholtzGreen3D k' (x - y) * ((η : L2R 3) y * u y)
  set Ik := ∫ y in X, helmholtzGreen3D k (x - y) * ((η : L2R 3) y * u y)
  have hdiff : ‖Ik' - Ik‖ ≤ 2 * R * |k' - k| * C := by
    rw [← integral_sub hI'.1 hI.1]
    refine (norm_integral_le_lintegral_norm _).trans ?_
    have hle : ∫⁻ y in X, ENNReal.ofReal
          ‖helmholtzGreen3D k' (x - y) * ((η : L2R 3) y * u y) -
            helmholtzGreen3D k (x - y) * ((η : L2R 3) y * u y)‖ ≤
        ENNReal.ofReal (2 * R * |k' - k|) *
          ∫⁻ y in X, ‖helmholtzGreen3D 0 (x - y)‖ₑ * ‖(η : L2R 3) y * u y‖ₑ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' hX fun y hy => ?_
      rw [← sub_mul, norm_mul, ENNReal.ofReal_mul (norm_nonneg _), ← mul_assoc]
      gcongr
      case h₂ => exact (ofReal_norm _).le
      have hb := norm_helmholtzGreen3D_sub_le k' k (x - y)
      have hxy : ‖x - y‖ ≤ 2 * R := by
        calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
          _ ≤ R + R := add_le_add (mem_closedBall_norm_le (hXsub hx))
              (mem_closedBall_norm_le (hXsub hy))
          _ = 2 * R := by ring
      rw [← ofReal_norm (helmholtzGreen3D 0 (x - y)), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc _ ≤ |k' - k| * ‖x - y‖ * ‖helmholtzGreen3D 0 (x - y)‖ := hb
        _ ≤ |k' - k| * (2 * R) * ‖helmholtzGreen3D 0 (x - y)‖ := by gcongr
        _ = 2 * R * |k' - k| * ‖helmholtzGreen3D 0 (x - y)‖ := by ring
    have hG0 := lintegral_green_mul_le 0 hX hR hXsub η u hx
    calc (∫⁻ y in X, ENNReal.ofReal ‖helmholtzGreen3D k' (x - y) * ((η : L2R 3) y * u y) -
            helmholtzGreen3D k (x - y) * ((η : L2R 3) y * u y)‖).toReal
        ≤ (ENNReal.ofReal (2 * R * |k' - k|) * ENNReal.ofReal C).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
            (hle.trans (mul_le_mul' le_rfl hG0))
      _ = 2 * R * |k' - k| * C := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
            ENNReal.toReal_ofReal (by positivity)]
  unfold helmholtzVolumeRaw
  have hsplit : ((k' ^ 2 : ℝ) : ℂ) * Ik' - ((k ^ 2 : ℝ) : ℂ) * Ik =
      ((k' ^ 2 - k ^ 2 : ℝ) : ℂ) * Ik' + ((k ^ 2 : ℝ) : ℂ) * (Ik' - Ik) := by
    push_cast; ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg k)]
  have hC : 0 ≤ C := by positivity
  calc |k' ^ 2 - k ^ 2| * ‖Ik'‖ + k ^ 2 * ‖Ik' - Ik‖
      ≤ |k' ^ 2 - k ^ 2| * C + k ^ 2 * (2 * R * |k' - k| * C) := by
        gcongr
        exact hI'.2
    _ = (|k' ^ 2 - k ^ 2| + k ^ 2 * (2 * R * |k' - k|)) * C := by ring

theorem norm_helmholtzVolumeBilin_sub_apply_le (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (k k' : ℝ) (η : SupportedL2 X hX)
    (u : LInfR3 X) :
    ‖helmholtzVolumeBilin k' hX hR hXsub η u - helmholtzVolumeBilin k hX hR hXsub η u‖ ≤
      (|k' ^ 2 - k ^ 2| + k ^ 2 * (2 * R * |k' - k|)) *
        (Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖) := by
  rw [helmholtzVolumeBilin_apply, helmholtzVolumeBilin_apply]
  apply norm_LInf_le_of_ae (by positivity)
  filter_upwards [Lp.coeFn_sub (helmholtzVolumeOp k' hX hR hXsub η u)
      (helmholtzVolumeOp k hX hR hXsub η u),
    helmholtzVolumeOp_coeFn k' hX hR hXsub η u, helmholtzVolumeOp_coeFn k hX hR hXsub η u,
    ae_restrict_mem hX] with x h1 h2 h3 hx
  rw [h1, Pi.sub_apply, h2, h3]
  exact norm_helmholtzVolumeRaw_sub_le hX hR hXsub k k' η u hx

/-- Wavenumber-Lipschitz bound for the bilinear 3D Helmholtz volume propagator. -/
theorem norm_helmholtzVolumeBilin_sub_le (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (k k' : ℝ) :
    ‖helmholtzVolumeBilin k' hX hR hXsub - helmholtzVolumeBilin k hX hR hXsub‖ ≤
      (|k' ^ 2 - k ^ 2| + k ^ 2 * (2 * R * |k' - k|)) * Real.sqrt (R / (2 * Real.pi)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  rw [sub_apply, sub_apply]
  calc _ ≤ _ := norm_helmholtzVolumeBilin_sub_apply_le hX hR hXsub k k' η u
    _ = (|k' ^ 2 - k ^ 2| + k ^ 2 * (2 * R * |k' - k|)) * Real.sqrt (R / (2 * Real.pi)) *
          ‖η‖ * ‖u‖ := by ring

theorem helmholtz3DSystem_G (k : ℝ) (θ : R3) (hX : MeasurableSet X) (hY : MeasurableSet Y)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) :
    (helmholtz3DSystem k θ hX hY hR hXsub).G = helmholtzVolumeBilin k hX hR hXsub := by
  unfold helmholtz3DSystem; rfl

theorem helmholtz3DSystem_M (k : ℝ) (θ : R3) (hX : MeasurableSet X) (hY : MeasurableSet Y)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) :
    (helmholtz3DSystem k θ hX hY hR hXsub).M = helmholtzMaskedMeasBilin k θ hX hY := by
  unfold helmholtz3DSystem; rfl

theorem continuousAt_of_norm_sub_le {E : Type*} [SeminormedAddCommGroup E] {f : ℝ → E}
    {k : ℝ} {g : ℝ → ℝ} (hg : Tendsto g (𝓝 k) (𝓝 0)) (h : ∀ k', ‖f k' - f k‖ ≤ g k') :
    ContinuousAt f k :=
  tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) h hg)

theorem continuous_incidentPlaneWave (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (θ : R3) :
    Continuous (fun k : ℝ => incidentPlaneWave k θ X) := by
  refine continuous_iff_continuousAt.mpr fun k => ?_
  have hc : Continuous (fun k' : ℝ => |k' - k| * (R * ‖θ‖)) := by fun_prop
  have key : Tendsto (fun k' => ‖incidentPlaneWave k' θ X - incidentPlaneWave k θ X‖) (𝓝 k)
      (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _)
      (fun k' => norm_incidentPlaneWave_sub_le hX hR hXsub θ k' k) (by simpa using hc.tendsto k)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr key

theorem continuous_helmholtzVolumeBilin_apply (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) {t : ℝ → LInfR3 X}
    (ih : Continuous t) :
    Continuous (fun k : ℝ => helmholtzVolumeBilin k hX hR hXsub η (t k)) := by
  refine continuous_iff_continuousAt.mpr fun k => ?_
  set C := Real.sqrt (R / (2 * Real.pi)) * ‖η‖
  refine continuousAt_of_norm_sub_le (g := fun k' => k' ^ 2 * C * ‖t k' - t k‖ +
    (|k' ^ 2 - k ^ 2| + k ^ 2 * (2 * R * |k' - k|)) * (C * ‖t k‖)) ?_ fun k' => ?_
  · have h1 : Tendsto (fun k' : ℝ => k' ^ 2 * C) (𝓝 k) (𝓝 (k ^ 2 * C)) :=
      ((continuous_pow 2).mul continuous_const).tendsto k
    have h2 := tendsto_iff_norm_sub_tendsto_zero.mp (ih.continuousAt (x := k))
    have h3 : Tendsto (fun k' : ℝ => (|k' ^ 2 - k ^ 2| + k ^ 2 * (2 * R * |k' - k|)) *
        (C * ‖t k‖)) (𝓝 k) (𝓝 0) := by
      have hc : Continuous (fun k' : ℝ => (|k' ^ 2 - k ^ 2| + k ^ 2 * (2 * R * |k' - k|)) *
          (C * ‖t k‖)) := by fun_prop
      simpa using hc.tendsto k
    simpa using (h1.mul h2).add h3
  · have hb1 : ‖helmholtzVolumeBilin k' hX hR hXsub η (t k') -
        helmholtzVolumeBilin k' hX hR hXsub η (t k)‖ ≤ k' ^ 2 * C * ‖t k' - t k‖ := by
      rw [← map_sub]
      calc _ ≤ ‖helmholtzVolumeBilin k' hX hR hXsub η‖ * ‖t k' - t k‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖helmholtzVolumeBilin k' hX hR hXsub‖ * ‖η‖) * ‖t k' - t k‖ := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ (k' ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖) * ‖t k' - t k‖ := by
            gcongr; exact norm_helmholtzVolumeBilin_le k' hX hR hXsub
        _ = k' ^ 2 * C * ‖t k' - t k‖ := by ring
    have hb2 := norm_helmholtzVolumeBilin_sub_apply_le hX hR hXsub k k' η (t k)
    calc _ ≤ ‖helmholtzVolumeBilin k' hX hR hXsub η (t k') -
          helmholtzVolumeBilin k' hX hR hXsub η (t k)‖ +
        ‖helmholtzVolumeBilin k' hX hR hXsub η (t k) -
          helmholtzVolumeBilin k hX hR hXsub η (t k)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := add_le_add hb1 (hb2.trans (le_of_eq (by ring)))

/-- **Continuity of the nonlinear total field in the wavenumber** inside the Neumann regime
`k² √(R / 2π) ‖η‖ < 1`. -/
theorem continuousAt_totalField (θ : R3) (hX : MeasurableSet X) (hY : MeasurableSet Y)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    {k₀ : ℝ} (hk₀ : k₀ ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ < 1) :
    ContinuousAt (fun k : ℝ => (helmholtz3DSystem k θ hX hY hR hXsub).totalField η) k₀ := by
  obtain ⟨c, hc⟩ : ∃ c, c = Real.sqrt (R / (2 * Real.pi)) * ‖η‖ := ⟨_, rfl⟩
  have hk1 : k₀ ^ 2 * c < 1 := by rw [hc, ← mul_assoc]; exact hk₀
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  obtain ⟨q₁, hq⟩ : ∃ q₁, q₁ = (k₀ ^ 2 * c + 1) / 2 := ⟨_, rfl⟩
  have hq₁ : q₁ < 1 := by rw [hq]; linarith
  have hq₁0 : 0 ≤ q₁ := by rw [hq]; positivity
  obtain ⟨U, hU⟩ : ∃ U : Set ℝ, U = {k : ℝ | k ^ 2 * c < q₁} := ⟨_, rfl⟩
  have hUo : IsOpen U := hU ▸ isOpen_lt (by fun_prop) continuous_const
  have hk₀U : k₀ ∈ U := by
    rw [hU]
    change k₀ ^ 2 * c < q₁
    rw [hq]; linarith
  have hterm : ∀ n : ℕ, Continuous (fun k : ℝ =>
      (helmholtz3DSystem k θ hX hY hR hXsub).bornFieldTerm n η) := by
    intro n
    induction n with
    | zero => exact continuous_incidentPlaneWave hX hR hXsub θ
    | succ n ih =>
      simp only [bornFieldTerm_succ, helmholtz3DSystem_G]
      exact continuous_helmholtzVolumeBilin_apply hX hR hXsub η ih
  have hbound : ∀ (n : ℕ) (k : ℝ), k ∈ U →
      ‖(helmholtz3DSystem k θ hX hY hR hXsub).bornFieldTerm n η‖ ≤ q₁ ^ n := by
    intro n k hk
    set S := helmholtz3DSystem k θ hX hY hR hXsub
    have hG : ‖S.G‖ * ‖η‖ ≤ q₁ := by
      calc ‖S.G‖ * ‖η‖ ≤ k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ :=
            mul_le_mul_of_nonneg_right (norm_helmholtzVolumeBilin_le k hX hR hXsub) (norm_nonneg _)
        _ = k ^ 2 * c := by rw [hc]; ring
        _ ≤ q₁ := by rw [hU] at hk; exact le_of_lt hk
    calc ‖S.bornFieldTerm n η‖ ≤ (‖S.G‖ * ‖η‖) ^ n * ‖S.u₀‖ := S.norm_bornFieldTerm_le n η
      _ ≤ q₁ ^ n * 1 := by
          gcongr
          exact norm_incidentPlaneWave_le_one k θ X
      _ = q₁ ^ n := mul_one _
  have hcont : ContinuousOn (fun k : ℝ =>
      ∑' n, (helmholtz3DSystem k θ hX hY hR hXsub).bornFieldTerm n η) U :=
    continuousOn_tsum (fun n => (hterm n).continuousOn)
      (summable_geometric_of_lt_one hq₁0 hq₁) hbound
  exact hcont.continuousAt (hUo.mem_nhds hk₀U)

/-- **Continuity of the nonlinear masked scattering data in the wavenumber** inside the Neumann
regime `k² √(R / 2π) ‖η‖ < 1`. -/
theorem continuousAt_helmholtzMaskedMeasBilin_apply (θ : R3) (hX : MeasurableSet X)
    (hY : MeasurableSet Y) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) {T : ℝ → LInfR3 X} {k₀ : ℝ} (hT : ContinuousAt T k₀) :
    ContinuousAt (fun k : ℝ => helmholtzMaskedMeasBilin k θ hX hY η (T k)) k₀ := by
  refine continuousAt_of_norm_sub_le (g := fun k' => ‖η‖ * ‖T k' - T k₀‖ +
    |k' - k₀| * (R * ‖θ‖) * ‖η‖ * ‖T k₀‖) ?_ fun k' => ?_
  · have h2 := tendsto_iff_norm_sub_tendsto_zero.mp hT
    have h3 : Tendsto (fun k' : ℝ => |k' - k₀| * (R * ‖θ‖) * ‖η‖ * ‖T k₀‖) (𝓝 k₀) (𝓝 0) := by
      have hc : Continuous (fun k' : ℝ => |k' - k₀| * (R * ‖θ‖) * ‖η‖ * ‖T k₀‖) := by fun_prop
      simpa using hc.tendsto k₀
    simpa using (h2.const_mul ‖η‖).add h3
  · have hb1 : ‖helmholtzMaskedMeasBilin k' θ hX hY η (T k') -
        helmholtzMaskedMeasBilin k' θ hX hY η (T k₀)‖ ≤ ‖η‖ * ‖T k' - T k₀‖ := by
      rw [← map_sub]
      calc _ ≤ ‖helmholtzMaskedMeasBilin k' θ hX hY η‖ * ‖T k' - T k₀‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖helmholtzMaskedMeasBilin k' θ hX hY‖ * ‖η‖) * ‖T k' - T k₀‖ := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ (1 * ‖η‖) * ‖T k' - T k₀‖ := by
            gcongr; exact norm_helmholtzMaskedMeasBilin_le_one k' θ hX hY
        _ = ‖η‖ * ‖T k' - T k₀‖ := by ring
    have hb2 := norm_helmholtzMaskedMeasBilin_sub_apply_le hX hY hR hXsub θ k' k₀ η (T k₀)
    calc _ ≤ ‖helmholtzMaskedMeasBilin k' θ hX hY η (T k') -
          helmholtzMaskedMeasBilin k' θ hX hY η (T k₀)‖ +
        ‖helmholtzMaskedMeasBilin k' θ hX hY η (T k₀) -
          helmholtzMaskedMeasBilin k₀ θ hX hY η (T k₀)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := add_le_add hb1 hb2

theorem continuousAt_nonlinearData (θ : R3) (hX : MeasurableSet X) (hY : MeasurableSet Y)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    {k₀ : ℝ} (hk₀ : k₀ ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ < 1) :
    ContinuousAt (nonlinearData θ hX hY hR hXsub η) k₀ := by
  have hfun : nonlinearData θ hX hY hR hXsub η = fun k : ℝ => helmholtzMaskedMeasBilin k θ hX hY η
      ((helmholtz3DSystem k θ hX hY hR hXsub).totalField η) := by
    funext k
    simp only [nonlinearData, forwardMap, helmholtz3DSystem_M]
  rw [hfun]
  exact continuousAt_helmholtzMaskedMeasBilin_apply θ hX hY hR hXsub η
    (continuousAt_totalField θ hX hY hR hXsub η hk₀)

/-- With the whole pulse band inside the Neumann regime, the pulse-weighted nonlinear data is
continuous and integrable in the wavenumber. -/
theorem continuous_pulse_nonlinearData {w : ℝ → ℂ} (hw : Continuous w) (θ : R3)
    (hX : MeasurableSet X) (hY : MeasurableSet Y) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (hband : ∀ k ∈ tsupport w, k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ < 1) :
    Continuous (fun k => w k • nonlinearData θ hX hY hR hXsub η k) := by
  refine continuous_iff_continuousAt.mpr fun k => ?_
  by_cases hk : k ∈ tsupport w
  · exact hw.continuousAt.smul (continuousAt_nonlinearData θ hX hY hR hXsub η (hband k hk))
  · have h0 : w =ᶠ[𝓝 k] 0 := notMem_tsupport_iff_eventuallyEq.mp hk
    have hz : (fun k => w k • nonlinearData θ hX hY hR hXsub η k) =ᶠ[𝓝 k] fun _ => 0 := by
      filter_upwards [h0] with k' hk'
      rw [hk', Pi.zero_apply, zero_smul]
    exact continuousAt_const.congr hz.symm

/-- **Time-domain pulse wave tomography: unconditional nonlinear pulse inversion.** For every
smooth compactly supported pulse spectrum `w` and every contrast `η` whose per-frequency Born
threshold `k² √(R / 2π) ‖η‖ < sharpDataRadius ((1 - α)⁻¹) / 2` holds across the whole pulse band
`tsupport w`, at every wavenumber `k` with `w k ≠ 0`:
1. the regularized time-to-frequency recovery of the time-domain pulse record of the literal 3D
   nonlinear Helmholtz data converges to the frequency datum `Φ_k(η)`;
2. the closed-form Inverse Born Series applied to the recovered datum gives back `η` exactly;
3. under time-domain pulse noise of sup-level `δ`, the regularized recovery with `c = δ⁻¹` converges
   to `Φ_k(η)` as `δ → 0⁺`. -/
theorem timeDomain_nonlinear_pulse_inversion {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w)
    (hwc : HasCompactSupport w) (θ : R3) (hX : MeasurableSet X) (hY : MeasurableSet Y) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {α : ℝ}
    (hnorm : ‖(spatialProj X hX).comp (spectralProj Y hY)‖ ≤ α) (hα : α < 1)
    (η : SupportedL2 X hX)
    (hband : ∀ k ∈ tsupport w,
      k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ < sharpDataRadius ((1 - α)⁻¹) / 2)
    {k : ℝ} (hk : w k ≠ 0) :
    let D := nonlinearData θ hX hY hR hXsub η
    let S := helmholtz3DSystem k θ hX hY hR hXsub
    ∃ K_SR : L2R 3 →L[ℂ] SupportedL2 X hX,
      ‖K_SR‖ ≤ (1 - α)⁻¹ ∧
      Tendsto (fun c => (w k)⁻¹ • gaussRecover c (pulseSynth w D) k) atTop (𝓝 (D k)) ∧
      HasSum (S.invBornTerm K_SR
        ((w k)⁻¹ • limUnder atTop (fun c => gaussRecover c (pulseSynth w D) k))) η ∧
      ∀ s : ℝ → ℝ → L2R 3, (∀ δ, AEStronglyMeasurable (s δ)) →
        (∀ δ > 0, ∀ t, ‖s δ t - pulseSynth w D t‖ ≤ δ) →
        Tendsto (fun δ => (w k)⁻¹ • gaussRecover δ⁻¹ (s δ) k) (𝓝[>] 0) (𝓝 (D k)) := by
  have hα0 : 0 ≤ (1 - α)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hα).le
  have hband1 : ∀ k ∈ tsupport w, k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ < 1 := by
    intro k hk
    have h := hband k hk
    have hle := sharpDataRadius_le_one hα0
    linarith
  have hcont := continuous_pulse_nonlinearData hw.continuous θ hX hY hR hXsub η hband1
  have hint := hcont.integrable_of_hasCompactSupport (μ := volume) hwc.smul_right
  exact pulseSynthesized_nonlinear_inversion θ hX hY hR hXsub hnorm hα η hk
    (hband k (subset_tsupport w hk)) hint hcont.continuousAt

end WavenumberContinuity

end MathlibExt.Analysis.Scattering.TimeDomainWaveRadonTomography
