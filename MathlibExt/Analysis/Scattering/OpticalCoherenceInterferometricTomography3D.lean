/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Optical coherence (interferometric) tomography: coherence, A-scans, deconvolution, dispersion

Low-coherence interferometry (OCT) in the spectral-domain model. Frequencies `ν` and round-trip
delays `τ` are real; `𝓕 f ν = ∫ e^{-2πiτν} f(τ) dτ` is Mathlib's Fourier transform on `ℝ` and
`𝐞 x = e^{2πix}`. A source has spectral amplitude `a(ν)` and power spectrum `S = |a|²`; a sample
column with reflectivity profile `r(τ)` (in delay) has spectral response `H = 𝓕 r`; the reference
arm is a mirror at zero delay carrying a unimodular phase factor `c`.

## Main results (no hypotheses beyond those stated)

1. **Wolf coherence theory.** For finite-energy fields the mutual coherence
   `Γ₁₂(τ) = ∫ e₁(t) conj(e₂(t − τ)) dt` is a convolution, and its Fourier transform is the
   cross-spectral density `W₁₂ = 𝓕e₁ · conj 𝓕e₂` (`fourier_mutualCoherence`, generalised
   Wiener–Khinchin); `𝓕Γ₁₁ = |𝓕e₁|²` (`fourier_selfCoherence`); `|W₁₂|² = W₁₁ W₂₂`
   (deterministic fields are spectrally fully coherent, `normSq_crossSpectralDensity`).
   For a stationary source the coherence function is `Γ = 𝓕⁻ S`: Hermitian
   (`coherence_neg`), `Γ(0) = ∫ S` (`coherence_zero`) and `|Γ(τ)| ≤ Γ(0)`
   (`norm_coherence_le`).
2. **Interferometry.** The detected spectrum `|a c + a H|²` = DC + autocorrelation + cross term
   (`interferogram_eq`); four-step phase shifting `c ∈ {1, −1, i, −i}` (phases `0, π, π/2, 3π/2`,
   `refPhase_*`) returns exactly the complex cross spectrum `4 S H` (`phaseStepped_eq`).
   A single real-reference interferogram cannot tell `r` from its mirror image
   `conj r(−τ)` (`interferogram_mirror`), phase-stepped data can (`phaseStepped_mirror`).
3. **A-scan = reflectivity ⋆ coherence function.** The inverse transform of the cross spectrum is
   `r ⋆ Γ` (`aScan_eq_convolution`); for discrete reflectors it is `Σ ρ_j Γ(τ − τ_j)`
   (`aScan_reflectors`), so each interface leaves a copy of the source coherence function.
4. **Recovery = deconvolution where `S ≠ 0`.** Pointwise recovery of `𝓕 r` on `{S ≠ 0}`
   (`recover_spectrum`), with noise bound `δ / (4 s₀)` where `S ≥ s₀` (`norm_recover_sub_le`);
   spectral holes are invisible (`phaseStepped_eq_of_eqOn`); for an everywhere non-zero spectrum the
   reflectivity is unique (`reflectivity_unique`) — in particular for a Gaussian source.
5. **Gaussian source, axial resolution.** For `S(ν) = exp(−π((ν − ν₀)/Δ)²)`,
   `Γ(τ) = Δ e^{2πiν₀τ} e^{−πΔ²τ²}` (`coherence_gaussSpectrum`), so `|Γ|` halves exactly at
   `|τ| = √(log 2 / π) / Δ` (`norm_gaussCoherence_eq_half_iff`), decays strictly in `|τ|`
   (`norm_gaussCoherence_lt`), and a single reflector's depth is the unique maximiser of `|A|`
   (`norm_aScan_single_gauss_eq_iff`).
6. **Dispersion (quadratic spectral phase `𝐞(β(ν − ν₀)²/2)`).** It leaves `|cross spectrum|`
   unchanged (`norm_phaseStepped_disperse`), is removed exactly by numerical compensation when `β`
   is known (`compensate_disperse`), and is **not identifiable** jointly with an arbitrary
   reflectivity (`disperse_not_identifiable`). For a single reflector the second-difference ratio of
   the data is `𝐞(βh²)` (`secondRatio_single`), so `β` is identified modulo `1/h²`
   (`dispersion_identified`), uniquely within a window `|β − β'| h² < 1`, and then the delay modulo
   `1/h` (`delay_identified`, the spectral-domain depth-range ambiguity).
7. **3D.** A volume is a family of A-scan columns over lateral positions; volumes are unique from
   phase-stepped data (`volume_unique`), and the round-trip delay `2 n z / c` sees only the optical
   path `n z` (`roundTripDelay_scale`).

## Scope (honest)

Spectral-domain, single-scattering (first Born / weak reflection) model: the sample response is
linear in `r` and multiple reflections inside the sample are not modelled. Lateral resolution
(beam focusing, confocal gating) is not modelled: the lateral variable is a parameter. Detector
noise appears only as a deterministic bound. Dispersion is the quadratic (group-velocity) term
only; dispersion-induced broadening of the Gaussian A-scan is not computed here.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D

open MeasureTheory Complex FourierTransform
open scoped ComplexConjugate Real Convolution

/-! ## Wolf coherence theory of finite-energy fields -/

/-- Mutual coherence `Γ₁₂(τ) = ∫ e₁(t) conj(e₂(t − τ)) dt` of two finite-energy fields. -/
def mutualCoherence (e₁ e₂ : ℝ → ℂ) (τ : ℝ) : ℂ := ∫ t, e₁ t * conj (e₂ (t - τ))

/-- Conjugate reflection `f̃(x) = conj(f(−x))` (the mirror image of a reflectivity profile). -/
def reflConj (f : ℝ → ℂ) (x : ℝ) : ℂ := conj (f (-x))

/-- Wolf's cross-spectral density `W₁₂(ν) = 𝓕e₁(ν) conj(𝓕e₂(ν))`. -/
def crossSpectralDensity (e₁ e₂ : ℝ → ℂ) (ν : ℝ) : ℂ := 𝓕 e₁ ν * conj (𝓕 e₂ ν)

theorem mutualCoherence_eq_convolution (e₁ e₂ : ℝ → ℂ) :
    mutualCoherence e₁ e₂ = e₁ ⋆[ContinuousLinearMap.mul ℂ ℂ] reflConj e₂ := by
  ext x
  simp [mutualCoherence, convolution, reflConj, neg_sub]

theorem integrable_reflConj {f : ℝ → ℂ} (hf : Integrable f) : Integrable (reflConj f) := by
  have h := hf.comp_neg
  refine h.norm.mono' (continuous_star.comp_aestronglyMeasurable h.1) ?_
  filter_upwards with v using by simp [reflConj]

theorem fourier_reflConj (f : ℝ → ℂ) (ν : ℝ) : 𝓕 (reflConj f) ν = conj (𝓕 f ν) := by
  simp only [Real.fourier_eq, reflConj]
  rw [← integral_conj, ← integral_neg_eq_self]
  congr 1
  ext v
  simp [Circle.smul_def, ← Circle.coe_inv_eq_conj, AddChar.map_neg_eq_inv]

/-- **Generalised Wiener–Khinchin (Wolf)**: `𝓕 Γ₁₂ = W₁₂` for finite-energy integrable fields. -/
theorem fourier_mutualCoherence {e₁ e₂ : ℝ → ℂ} (h₁ : Integrable e₁) (h₂ : Integrable e₂)
    (ν : ℝ) : 𝓕 (mutualCoherence e₁ e₂) ν = crossSpectralDensity e₁ e₂ ν := by
  rw [mutualCoherence_eq_convolution, Real.fourier_mul_convolution_eq h₁ (integrable_reflConj h₂),
    fourier_reflConj, crossSpectralDensity]

/-- **Wiener–Khinchin**: the self-coherence has Fourier transform the power spectrum `|𝓕e|²`. -/
theorem fourier_selfCoherence {e : ℝ → ℂ} (h : Integrable e) (ν : ℝ) :
    𝓕 (mutualCoherence e e) ν = (normSq (𝓕 e ν) : ℂ) := by
  rw [fourier_mutualCoherence h h, crossSpectralDensity, mul_conj]

/-- Deterministic fields are spectrally fully coherent: `|W₁₂|² = W₁₁ W₂₂`. -/
theorem normSq_crossSpectralDensity (e₁ e₂ : ℝ → ℂ) (ν : ℝ) :
    normSq (crossSpectralDensity e₁ e₂ ν) = normSq (𝓕 e₁ ν) * normSq (𝓕 e₂ ν) := by
  rw [crossSpectralDensity, normSq_mul, normSq_conj]

/-! ## Stationary source: coherence function from the power spectrum -/

/-- Temporal coherence function of a stationary source of power spectrum `S`:
`Γ = 𝓕⁻ S` (Wiener–Khinchin). -/
def coherence (S : ℝ → ℝ) : ℝ → ℂ := 𝓕⁻ (fun ν => (S ν : ℂ))

theorem coherence_eq_integral (S : ℝ → ℝ) (τ : ℝ) :
    coherence S τ = ∫ ν, 𝐞 (ν * τ) • (S ν : ℂ) := by
  rw [coherence, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq]
  simp_rw [mul_neg, neg_neg]

theorem coherence_zero (S : ℝ → ℝ) : coherence S 0 = ((∫ ν, S ν : ℝ) : ℂ) := by
  rw [coherence_eq_integral]
  simp [integral_complex_ofReal]

/-- The coherence function is Hermitian: `Γ(−τ) = conj Γ(τ)`. -/
theorem coherence_neg (S : ℝ → ℝ) (τ : ℝ) : coherence S (-τ) = conj (coherence S τ) := by
  rw [coherence_eq_integral, coherence_eq_integral, ← integral_conj]
  congr 1
  ext ν
  simp [Circle.smul_def, mul_neg, ← Circle.coe_inv_eq_conj, AddChar.map_neg_eq_inv]

/-- Coherence is maximal at zero delay: `|Γ(τ)| ≤ ∫ S = Γ(0)` for a non-negative spectrum. -/
theorem norm_coherence_le {S : ℝ → ℝ} (hS : ∀ ν, 0 ≤ S ν) (τ : ℝ) :
    ‖coherence S τ‖ ≤ ∫ ν, S ν := by
  rw [coherence_eq_integral]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1
  ext ν
  rw [Circle.norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hS ν)]

theorem integrable_char_smul {f : ℝ → ℂ} (hf : Integrable f) (x : ℝ) :
    Integrable fun ν => 𝐞 (ν * x) • f ν := by
  have hc : Continuous fun ν : ℝ => 𝐞 (ν * x) :=
    Real.continuous_fourierChar.comp (continuous_id.mul continuous_const)
  refine hf.norm.mono' (hc.aestronglyMeasurable.smul hf.1) ?_
  filter_upwards with ν using (Circle.norm_smul _ _).le

/-! ## Spectral interferometry -/

/-- Power spectrum `S = |a|²` of a source of spectral amplitude `a`. -/
def spectrum (a : ℝ → ℂ) (ν : ℝ) : ℝ := normSq (a ν)

/-- Detected spectral interferogram with reference factor `c` (a phase shift `c = e^{iφ}`):
`|a(ν) c + a(ν) H(ν)|²`. -/
def interferogram (a H : ℝ → ℂ) (c : ℂ) (ν : ℝ) : ℝ := normSq (a ν * c + a ν * H ν)

/-- Four-step phase-shifted combination `(I₀ − I_π) + i (I_{π/2} − I_{3π/2})`. -/
def phaseStepped (a H : ℝ → ℂ) (ν : ℝ) : ℂ :=
  ((interferogram a H 1 ν - interferogram a H (-1) ν : ℝ) : ℂ) +
    I * ((interferogram a H I ν - interferogram a H (-I) ν : ℝ) : ℂ)

/-- The four reference factors are the phases `0, π, π/2, 3π/2`. -/
theorem refPhase_values :
    cexp (0 * I) = 1 ∧ cexp (π * I) = -1 ∧ cexp (π / 2 * I) = I ∧ cexp (3 * π / 2 * I) = -I := by
  refine ⟨by simp, by simp [exp_pi_mul_I], ?_, ?_⟩
  · rw [show (π : ℂ) / 2 * I = (π / 2 : ℝ) * I by push_cast; ring, exp_mul_I]
    rw [← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  · rw [show 3 * (π : ℂ) / 2 * I = π * I + π / 2 * I by ring, exp_add, exp_pi_mul_I]
    rw [show (π : ℂ) / 2 * I = (π / 2 : ℝ) * I by push_cast; ring, exp_mul_I]
    rw [← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp

/-- The interferogram is DC + autocorrelation + cross term. -/
theorem interferogram_eq (a H : ℝ → ℂ) {c : ℂ} (hc : normSq c = 1) (ν : ℝ) :
    interferogram a H c ν =
      spectrum a ν * (1 + normSq (H ν)) + 2 * spectrum a ν * (conj c * H ν).re := by
  rw [interferogram, spectrum, ← mul_add, normSq_mul, normSq_add, hc]
  have : (c * conj (H ν)).re = (conj c * H ν).re := by
    simp [mul_re]
  rw [this]
  ring

/-- **Phase-shifting interferometry**: the four-step combination is exactly `4 S H`; the DC,
autocorrelation and mirror terms cancel. -/
theorem phaseStepped_eq (a H : ℝ → ℂ) (ν : ℝ) :
    phaseStepped a H ν = 4 * (spectrum a ν : ℂ) * H ν := by
  have h1 : normSq (1 : ℂ) = 1 := by simp
  have h2 : normSq (-1 : ℂ) = 1 := by simp
  have h3 : normSq I = 1 := by simp
  have h4 : normSq (-I) = 1 := by simp
  rw [phaseStepped, interferogram_eq a H h1, interferogram_eq a H h2, interferogram_eq a H h3,
    interferogram_eq a H h4]
  apply Complex.ext <;> simp <;> ring

/-- A single real-reference interferogram cannot distinguish `r` from its mirror `conj r(−τ)`. -/
theorem interferogram_mirror (a r : ℝ → ℂ) (ν : ℝ) :
    interferogram a (𝓕 (reflConj r)) 1 ν = interferogram a (𝓕 r) 1 ν := by
  have h1 : normSq (1 : ℂ) = 1 := by simp
  rw [interferogram_eq _ _ h1, interferogram_eq _ _ h1, fourier_reflConj, normSq_conj]
  simp

/-- Phase-stepped data of the mirror image are the conjugate data. -/
theorem phaseStepped_mirror (a r : ℝ → ℂ) (ν : ℝ) :
    phaseStepped a (𝓕 (reflConj r)) ν = conj (phaseStepped a (𝓕 r) ν) := by
  rw [phaseStepped_eq, phaseStepped_eq, fourier_reflConj, map_mul, map_mul, conj_ofReal]
  simp [map_ofNat]

/-! ## Recovery: deconvolution where the spectrum does not vanish -/

/-- Pointwise recovery of the sample spectrum where `S ≠ 0`. -/
theorem recover_spectrum (a H : ℝ → ℂ) {ν : ℝ} (hS : spectrum a ν ≠ 0) :
    H ν = phaseStepped a H ν / (4 * (spectrum a ν : ℂ)) := by
  rw [phaseStepped_eq]
  have : (spectrum a ν : ℂ) ≠ 0 := ofReal_ne_zero.mpr hS
  field_simp

/-- Spectral holes are invisible: responses agreeing on `{S ≠ 0}` give identical data. -/
theorem phaseStepped_eq_of_eqOn (a : ℝ → ℂ) {H₁ H₂ : ℝ → ℂ}
    (h : ∀ ν, spectrum a ν ≠ 0 → H₁ ν = H₂ ν) : phaseStepped a H₁ = phaseStepped a H₂ := by
  ext ν
  rw [phaseStepped_eq, phaseStepped_eq]
  by_cases hν : spectrum a ν = 0
  · simp [hν]
  · rw [h ν hν]

/-- Noisy deconvolution: data within `δ` of the cross spectrum, on `S ≥ s₀ > 0`, give the sample
spectrum within `δ / (4 s₀)`. -/
theorem norm_recover_sub_le (a H : ℝ → ℂ) {ν s₀ δ : ℝ} (X : ℂ) (hs₀ : 0 < s₀)
    (hS : s₀ ≤ spectrum a ν) (hX : ‖X - phaseStepped a H ν‖ ≤ δ) :
    ‖X / (4 * (spectrum a ν : ℂ)) - H ν‖ ≤ δ / (4 * s₀) := by
  have hpos : 0 < spectrum a ν := hs₀.trans_le hS
  have hne : (4 * (spectrum a ν : ℂ)) ≠ 0 := by
    have : (spectrum a ν : ℂ) ≠ 0 := ofReal_ne_zero.mpr hpos.ne'
    exact mul_ne_zero (by norm_num) this
  have hrw : X / (4 * (spectrum a ν : ℂ)) - H ν =
      (X - phaseStepped a H ν) / (4 * (spectrum a ν : ℂ)) := by
    rw [phaseStepped_eq, eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne]; ring
  have hn : ‖(4 * (spectrum a ν : ℂ))‖ = 4 * spectrum a ν := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]; norm_num
  rw [hrw, norm_div, hn]
  calc ‖X - phaseStepped a H ν‖ / (4 * spectrum a ν) ≤ δ / (4 * spectrum a ν) := by
        gcongr
    _ ≤ δ / (4 * s₀) := by
        have hδ : 0 ≤ δ := (norm_nonneg _).trans hX
        gcongr

theorem fourier_eq_of_phaseStepped (a : ℝ → ℂ) {r₁ r₂ : ℝ → ℂ} (hS : ∀ ν, spectrum a ν ≠ 0)
    (h : ∀ ν, phaseStepped a (𝓕 r₁) ν = phaseStepped a (𝓕 r₂) ν) : 𝓕 r₁ = 𝓕 r₂ := by
  ext ν
  rw [recover_spectrum a (𝓕 r₁) (hS ν), recover_spectrum a (𝓕 r₂) (hS ν), h ν]

/-- **Uniqueness**: for an everywhere non-zero source spectrum, phase-stepped data determine every
continuous integrable reflectivity profile with integrable spectrum. -/
theorem reflectivity_unique (a : ℝ → ℂ) {r₁ r₂ : ℝ → ℂ} (hS : ∀ ν, spectrum a ν ≠ 0)
    (hc₁ : Continuous r₁) (hi₁ : Integrable r₁) (hF₁ : Integrable (𝓕 r₁))
    (hc₂ : Continuous r₂) (hi₂ : Integrable r₂) (hF₂ : Integrable (𝓕 r₂))
    (h : ∀ ν, phaseStepped a (𝓕 r₁) ν = phaseStepped a (𝓕 r₂) ν) : r₁ = r₂ := by
  rw [← hc₁.fourierInv_fourier_eq hi₁ hF₁, ← hc₂.fourierInv_fourier_eq hi₂ hF₂,
    fourier_eq_of_phaseStepped a hS h]

/-! ## A-scans -/

/-- The A-scan: inverse Fourier transform of the cross spectrum `S H`. -/
def aScan (S : ℝ → ℝ) (H : ℝ → ℂ) : ℝ → ℂ := 𝓕⁻ (fun ν => (S ν : ℂ) * H ν)

/-- The A-scan is the inverse transform of a quarter of the phase-stepped data. -/
theorem aScan_of_phaseStepped (a H : ℝ → ℂ) :
    𝓕⁻ (fun ν => phaseStepped a H ν / 4) = aScan (spectrum a) H := by
  rw [aScan]
  congr 1
  ext ν
  rw [phaseStepped_eq]
  ring

theorem fourier_coherence {S : ℝ → ℝ} (hSc : Continuous S) (hSi : Integrable S)
    (hΓ : Integrable (coherence S)) : 𝓕 (coherence S) = fun ν => (S ν : ℂ) := by
  have hF : Integrable (𝓕 (fun ν => (S ν : ℂ))) := by
    have : 𝓕 (fun ν => (S ν : ℂ)) = fun v => coherence S (-v) := by
      ext v; rw [coherence, Real.fourierInv_eq_fourier_neg, neg_neg]
    rw [this]; exact hΓ.comp_neg
  exact (continuous_ofReal.comp hSc).fourier_fourierInv_eq hSi.ofReal hF

/-- **A-scan = reflectivity ⋆ coherence function** (the OCT point-spread law). -/
theorem aScan_eq_convolution {S : ℝ → ℝ} {r : ℝ → ℂ} (hSc : Continuous S) (hSi : Integrable S)
    (hΓ : Integrable (coherence S)) (hr : Integrable r)
    (hc : Continuous (r ⋆[ContinuousLinearMap.mul ℂ ℂ] coherence S))
    (hX : Integrable fun ν => (S ν : ℂ) * 𝓕 r ν) :
    aScan S (𝓕 r) = r ⋆[ContinuousLinearMap.mul ℂ ℂ] coherence S := by
  have hconv : 𝓕 (r ⋆[ContinuousLinearMap.mul ℂ ℂ] coherence S) =
      fun ν => (S ν : ℂ) * 𝓕 r ν := by
    ext ν
    rw [Real.fourier_mul_convolution_eq hr hΓ, fourier_coherence hSc hSi hΓ, mul_comm]
  rw [aScan, ← hconv]
  exact hc.fourierInv_fourier_eq (hr.integrable_convolution _ hΓ) (hconv ▸ hX)

/-- Spectral response of discrete reflectors `ρ_j` at round-trip delays `τ_j`. -/
def reflectorSpectrum {n : ℕ} (ρ : Fin n → ℂ) (τs : Fin n → ℝ) (ν : ℝ) : ℂ :=
  ∑ j, ρ j * 𝐞 (-(τs j * ν))

/-- **Discrete reflectors**: the A-scan is `Σ_j ρ_j Γ(τ − τ_j)`, a copy of the source coherence
function at every interface. -/
theorem aScan_reflectors {S : ℝ → ℝ} (hS : Integrable S) {n : ℕ} (ρ : Fin n → ℂ)
    (τs : Fin n → ℝ) (τ : ℝ) :
    aScan S (reflectorSpectrum ρ τs) τ = ∑ j, ρ j * coherence S (τ - τs j) := by
  simp_rw [coherence_eq_integral]
  rw [aScan, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq]
  have hterm : ∀ ν : ℝ, 𝐞 (-(ν * -τ)) • ((S ν : ℂ) * reflectorSpectrum ρ τs ν) =
      ∑ j, ρ j * 𝐞 (ν * (τ - τs j)) • (S ν : ℂ) := by
    intro ν
    simp only [reflectorSpectrum, Finset.mul_sum, Finset.smul_sum, Circle.smul_def]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (𝐞 (ν * (τ - τs j)) : ℂ) = 𝐞 (-(ν * -τ)) * 𝐞 (-(τs j * ν)) := by
      rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]; congr 2; ring
    rw [this]; ring
  simp_rw [hterm]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    exact integral_const_mul _ _
  · intro j _
    exact (integrable_char_smul hS.ofReal (τ - τs j)).const_mul (ρ j)

/-- A single reflector: `A(τ) = ρ Γ(τ − τ₀)`. -/
theorem aScan_single {S : ℝ → ℝ} (hS : Integrable S) (ρ : ℂ) (τ₀ τ : ℝ) :
    aScan S (fun ν => ρ * 𝐞 (-(τ₀ * ν))) τ = ρ * coherence S (τ - τ₀) := by
  have h : (fun ν => ρ * (𝐞 (-(τ₀ * ν)) : ℂ)) =
      reflectorSpectrum (fun _ : Fin 1 => ρ) (fun _ => τ₀) := by
    ext ν; simp [reflectorSpectrum]
  rw [h, aScan_reflectors hS]
  simp

/-- The single-reflector A-scan peaks at the reflector: `|A(τ)| ≤ |ρ| ∫ S = |A(τ₀)|`. -/
theorem norm_aScan_single_le {S : ℝ → ℝ} (hS : Integrable S) (hS0 : ∀ ν, 0 ≤ S ν) (ρ : ℂ)
    (τ₀ τ : ℝ) :
    ‖aScan S (fun ν => ρ * 𝐞 (-(τ₀ * ν))) τ‖ ≤ ‖ρ‖ * ∫ ν, S ν ∧
      aScan S (fun ν => ρ * 𝐞 (-(τ₀ * ν))) τ₀ = ρ * ((∫ ν, S ν : ℝ) : ℂ) := by
  refine ⟨?_, ?_⟩
  · rw [aScan_single hS, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_coherence_le hS0 _) (norm_nonneg _)
  · rw [aScan_single hS, sub_self, coherence_zero]

/-! ## Gaussian source: coherence length and axial resolution -/

/-- Gaussian power spectrum centred at `ν₀` of width `Δ`. -/
def gaussSpectrum (ν₀ Δ : ℝ) (ν : ℝ) : ℝ := Real.exp (-π * ((ν - ν₀) / Δ) ^ 2)

theorem gaussSpectrum_pos (ν₀ Δ ν : ℝ) : 0 < gaussSpectrum ν₀ Δ ν := Real.exp_pos _

theorem cpow_sq_half {Δ : ℝ} (hΔ : 0 < Δ) : ((Δ : ℂ) ^ 2) ^ (1 / 2 : ℂ) = Δ := by
  have h : ((Δ : ℂ) ^ 2) = ((Δ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cpow (sq_nonneg Δ), ← Real.sqrt_eq_rpow, Real.sqrt_sq hΔ.le]

/-- **Gaussian coherence function**: `Γ(τ) = Δ e^{2πiν₀τ} e^{−πΔ²τ²}`. -/
theorem coherence_gaussSpectrum (ν₀ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (τ : ℝ) :
    coherence (gaussSpectrum ν₀ Δ) τ =
      Δ * cexp (2 * π * I * ν₀ * τ) * cexp (-π * Δ ^ 2 * τ ^ 2) := by
  have hΔ' : (Δ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hΔ.ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  set b : ℂ := -π / Δ ^ 2 with hb
  set c : ℂ := 2 * π * I * τ + 2 * π * ν₀ / Δ ^ 2 with hc
  set d : ℂ := -π * ν₀ ^ 2 / Δ ^ 2 with hd
  have hbre : b.re < 0 := by
    have : b = ((-π / Δ ^ 2 : ℝ) : ℂ) := by rw [hb]; push_cast; ring
    rw [this, ofReal_re]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) (pow_pos hΔ 2)
  have hint : ∀ ν : ℝ, 𝐞 (ν * τ) • ((gaussSpectrum ν₀ Δ ν : ℝ) : ℂ) =
      cexp (b * ν ^ 2 + c * ν + d) := by
    intro ν
    rw [Circle.smul_def, Real.fourierChar_apply, gaussSpectrum, ofReal_exp, smul_eq_mul,
      ← Complex.exp_add]
    congr 1
    rw [hb, hc, hd]
    push_cast
    field_simp
    ring
  rw [coherence_eq_integral]
  simp_rw [hint]
  rw [integral_cexp_quadratic hbre]
  have h1 : (π : ℂ) / -b = (Δ : ℂ) ^ 2 := by rw [hb]; field_simp
  have h2 : d - c ^ 2 / (4 * b) = 2 * π * I * ν₀ * τ + -π * Δ ^ 2 * τ ^ 2 := by
    rw [hb, hc, hd]
    field_simp
    ring_nf
    rw [I_sq]
    ring
  rw [h1, cpow_sq_half hΔ, h2, Complex.exp_add]
  ring

/-- `|Γ(τ)| = Δ e^{−πΔ²τ²}` for the Gaussian source. -/
theorem norm_gaussCoherence (ν₀ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (τ : ℝ) :
    ‖coherence (gaussSpectrum ν₀ Δ) τ‖ = Δ * Real.exp (-π * Δ ^ 2 * τ ^ 2) := by
  rw [coherence_gaussSpectrum ν₀ hΔ, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hΔ, Complex.norm_exp, Complex.norm_exp]
  have h1 : (2 * π * I * ν₀ * τ : ℂ).re = 0 := by simp
  have h2 : (-π * Δ ^ 2 * τ ^ 2 : ℂ) = ((-π * Δ ^ 2 * τ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h1, h2, ofReal_re, Real.exp_zero, mul_one]

/-- The Gaussian coherence envelope decays strictly with `|τ|`. -/
theorem norm_gaussCoherence_lt (ν₀ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) {τ τ' : ℝ} (h : |τ| < |τ'|) :
    ‖coherence (gaussSpectrum ν₀ Δ) τ'‖ < ‖coherence (gaussSpectrum ν₀ Δ) τ‖ := by
  rw [norm_gaussCoherence ν₀ hΔ, norm_gaussCoherence ν₀ hΔ]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hΔ
  have hsq : τ ^ 2 < τ' ^ 2 := sq_lt_sq.mpr h
  have : 0 < π * Δ ^ 2 := mul_pos Real.pi_pos (pow_pos hΔ 2)
  nlinarith

/-- **Axial resolution** of a Gaussian source: `|Γ|` falls to half its peak exactly at
`|τ| = √(log 2 / π) / Δ` (full width at half maximum `2 √(log 2 / π) / Δ` in delay). -/
theorem norm_gaussCoherence_eq_half_iff (ν₀ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (τ : ℝ) :
    ‖coherence (gaussSpectrum ν₀ Δ) τ‖ = ‖coherence (gaussSpectrum ν₀ Δ) 0‖ / 2 ↔
      |τ| = Real.sqrt (Real.log 2 / π) / Δ := by
  rw [norm_gaussCoherence ν₀ hΔ, norm_gaussCoherence ν₀ hΔ]
  have hπ := Real.pi_pos
  have key : Δ * Real.exp (-π * Δ ^ 2 * τ ^ 2) = Δ * Real.exp (-π * Δ ^ 2 * 0 ^ 2) / 2 ↔
      π * Δ ^ 2 * τ ^ 2 = Real.log 2 := by
    rw [show (0 : ℝ) ^ 2 = 0 by ring, mul_zero, Real.exp_zero, mul_one]
    constructor
    · intro h
      have he : Real.exp (-π * Δ ^ 2 * τ ^ 2) = 2⁻¹ := by
        field_simp at h ⊢; linarith
      have := congrArg Real.log he
      rw [Real.log_exp, Real.log_inv] at this
      linarith
    · intro h
      have he : Real.exp (-π * Δ ^ 2 * τ ^ 2) = 2⁻¹ := by
        rw [show -π * Δ ^ 2 * τ ^ 2 = -Real.log 2 by linarith, Real.exp_neg,
          Real.exp_log two_pos]
      rw [he]; ring
  rw [key]
  have hl : 0 ≤ Real.log 2 / π := div_nonneg (Real.log_nonneg one_le_two) hπ.le
  constructor
  · intro h
    have hτ : |τ| ^ 2 = (Real.sqrt (Real.log 2 / π) / Δ) ^ 2 := by
      rw [sq_abs, div_pow, Real.sq_sqrt hl]
      field_simp
      linarith
    exact (pow_left_inj₀ (abs_nonneg τ) (div_nonneg (Real.sqrt_nonneg _) hΔ.le)
      two_ne_zero).mp hτ
  · intro h
    have hτ : τ ^ 2 = Real.log 2 / π / Δ ^ 2 := by
      rw [← sq_abs, h, div_pow, Real.sq_sqrt hl]
    rw [hτ]
    field_simp

/-- **Depth localisation**: for a Gaussian source and `ρ ≠ 0`, `|A(τ)| = |A(τ₀)|` iff `τ = τ₀`;
the reflector delay is the unique maximiser of the A-scan envelope. -/
theorem norm_aScan_single_gauss_eq_iff (ν₀ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (hS : Integrable
    (gaussSpectrum ν₀ Δ)) {ρ : ℂ} (hρ : ρ ≠ 0) (τ₀ τ : ℝ) :
    ‖aScan (gaussSpectrum ν₀ Δ) (fun ν => ρ * 𝐞 (-(τ₀ * ν))) τ‖ =
        ‖aScan (gaussSpectrum ν₀ Δ) (fun ν => ρ * 𝐞 (-(τ₀ * ν))) τ₀‖ ↔ τ = τ₀ := by
  rw [aScan_single hS, aScan_single hS, norm_mul, norm_mul]
  constructor
  · intro h
    by_contra hne
    have hlt : |(0 : ℝ)| < |τ - τ₀| := by
      rw [abs_zero]; exact abs_pos.mpr (sub_ne_zero.mpr hne)
    have := norm_gaussCoherence_lt ν₀ hΔ hlt
    rw [sub_self] at h
    have hρn : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
    have := mul_lt_mul_of_pos_left this hρn
    linarith
  · intro h; rw [h]

/-! ## Dispersion: a quadratic spectral phase -/

/-- Group-velocity dispersion of strength `β` about `ν₀`: `H ↦ 𝐞(β(ν − ν₀)²/2) H`. -/
def disperse (β ν₀ : ℝ) (H : ℝ → ℂ) (ν : ℝ) : ℂ := 𝐞 (β * (ν - ν₀) ^ 2 / 2) * H ν

theorem norm_circle_coe (z : Circle) : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z

theorem fourierChar_add (x y : ℝ) : (𝐞 (x + y) : ℂ) = 𝐞 x * 𝐞 y := by
  rw [AddChar.map_add_eq_mul, Circle.coe_mul]

/-- Dispersion does not change the modulus of the cross spectrum. -/
theorem norm_phaseStepped_disperse (a H : ℝ → ℂ) (β ν₀ ν : ℝ) :
    ‖phaseStepped a (disperse β ν₀ H) ν‖ = ‖phaseStepped a H ν‖ := by
  rw [phaseStepped_eq, phaseStepped_eq, disperse]
  simp only [norm_mul, norm_circle_coe, one_mul]

/-- With `β` known, numerical dispersion compensation is exact. -/
theorem compensate_disperse (a H : ℝ → ℂ) (β ν₀ ν : ℝ) :
    conj (𝐞 (β * (ν - ν₀) ^ 2 / 2) : ℂ) * phaseStepped a (disperse β ν₀ H) ν =
      phaseStepped a H ν := by
  rw [phaseStepped_eq, phaseStepped_eq, disperse]
  have h : conj (𝐞 (β * (ν - ν₀) ^ 2 / 2) : ℂ) * (𝐞 (β * (ν - ν₀) ^ 2 / 2) : ℂ) = 1 := by
    rw [mul_comm, mul_conj, Circle.normSq_coe, ofReal_one]
  linear_combination (4 * (spectrum a ν : ℂ) * H ν) * h

theorem disperse_add (β β' ν₀ : ℝ) (H : ℝ → ℂ) :
    disperse β ν₀ (disperse β' ν₀ H) = disperse (β + β') ν₀ H := by
  ext ν
  simp only [disperse]
  rw [← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]
  congr 3
  ring

/-- **Dispersion is not identifiable jointly with an unknown reflectivity**: data with dispersion
`β` are explained, for every `β'`, by dispersion `β'` and the re-dispersed response. -/
theorem disperse_not_identifiable (a H : ℝ → ℂ) (β β' ν₀ : ℝ) :
    phaseStepped a (disperse β ν₀ H) =
      phaseStepped a (disperse β' ν₀ (disperse (β - β') ν₀ H)) := by
  rw [disperse_add, add_sub_cancel]

/-- Dispersed single-reflector cross spectrum, explicit form. -/
theorem phaseStepped_single (a : ℝ → ℂ) (ρ : ℂ) (τ₀ β ν₀ ν : ℝ) :
    phaseStepped a (disperse β ν₀ fun ν => ρ * 𝐞 (-(τ₀ * ν))) ν =
      4 * (spectrum a ν : ℂ) * ρ * 𝐞 (-(τ₀ * ν) + β * (ν - ν₀) ^ 2 / 2) := by
  rw [phaseStepped_eq, disperse, AddChar.map_add_eq_mul, Circle.coe_mul]
  ring

/-- **Second-difference ratio**: for a single reflector seen at `ν, ν ± h` with `S ≠ 0`, the data
ratio `X(ν+h) X(ν−h) S(ν)² / (X(ν)² S(ν+h) S(ν−h))` equals `𝐞(βh²)`, independent of `ρ, τ₀`. -/
theorem secondRatio_single (a : ℝ → ℂ) {ρ : ℂ} (hρ : ρ ≠ 0) (τ₀ β ν₀ ν h : ℝ)
    (h0 : spectrum a ν ≠ 0) (hp : spectrum a (ν + h) ≠ 0) (hm : spectrum a (ν - h) ≠ 0) :
    let X := phaseStepped a (disperse β ν₀ fun ν => ρ * 𝐞 (-(τ₀ * ν)))
    X (ν + h) * X (ν - h) * (spectrum a ν : ℂ) ^ 2 /
        (X ν ^ 2 * (spectrum a (ν + h) : ℂ) * (spectrum a (ν - h) : ℂ)) = 𝐞 (β * h ^ 2) := by
  intro X
  simp only [X, phaseStepped_single]
  have e0 : (𝐞 (-(τ₀ * ν) + β * (ν - ν₀) ^ 2 / 2) : ℂ) ≠ 0 := Circle.coe_ne_zero _
  have hφ : (𝐞 (-(τ₀ * (ν + h)) + β * (ν + h - ν₀) ^ 2 / 2) : ℂ) *
      𝐞 (-(τ₀ * (ν - h)) + β * (ν - h - ν₀) ^ 2 / 2) =
      (𝐞 (-(τ₀ * ν) + β * (ν - ν₀) ^ 2 / 2) : ℂ) ^ 2 * 𝐞 (β * h ^ 2) := by
    set A := -(τ₀ * ν) + β * (ν - ν₀) ^ 2 / 2
    have hA : (𝐞 A : ℂ) ^ 2 * 𝐞 (β * h ^ 2) = 𝐞 (A + A + β * h ^ 2) := by
      rw [fourierChar_add (A + A), fourierChar_add A A]; ring
    rw [hA, ← fourierChar_add]
    congr 2
    ring
  have s0 : (spectrum a ν : ℂ) ≠ 0 := ofReal_ne_zero.mpr h0
  have sp : (spectrum a (ν + h) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp
  have sm : (spectrum a (ν - h) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm
  rw [div_eq_iff (by simp [s0, sp, sm, hρ, e0])]
  linear_combination (16 * (spectrum a (ν + h) : ℂ) * (spectrum a (ν - h) : ℂ) * ρ ^ 2 *
    (spectrum a ν : ℂ) ^ 2) * hφ

/-- First-difference ratio of a dispersed single reflector: `𝐞(−τ₀h + βh(ν−ν₀) + βh²/2)`. -/
theorem firstRatio_single (a : ℝ → ℂ) {ρ : ℂ} (hρ : ρ ≠ 0) (τ₀ β ν₀ ν h : ℝ)
    (h0 : spectrum a ν ≠ 0) (hp : spectrum a (ν + h) ≠ 0) :
    let X := phaseStepped a (disperse β ν₀ fun ν => ρ * 𝐞 (-(τ₀ * ν)))
    X (ν + h) * (spectrum a ν : ℂ) / (X ν * (spectrum a (ν + h) : ℂ)) =
      𝐞 (-(τ₀ * h) + β * h * (ν - ν₀) + β * h ^ 2 / 2) := by
  intro X
  simp only [X, phaseStepped_single]
  have e0 : (𝐞 (-(τ₀ * ν) + β * (ν - ν₀) ^ 2 / 2) : ℂ) ≠ 0 := Circle.coe_ne_zero _
  have hφ : (𝐞 (-(τ₀ * (ν + h)) + β * (ν + h - ν₀) ^ 2 / 2) : ℂ) =
      𝐞 (-(τ₀ * ν) + β * (ν - ν₀) ^ 2 / 2) * 𝐞 (-(τ₀ * h) + β * h * (ν - ν₀) + β * h ^ 2 / 2) := by
    rw [← fourierChar_add]
    congr 2
    ring
  have s0 : (spectrum a ν : ℂ) ≠ 0 := ofReal_ne_zero.mpr h0
  have sp : (spectrum a (ν + h) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp
  rw [div_eq_iff (by simp [s0, sp, hρ, e0])]
  linear_combination (4 * (spectrum a (ν + h) : ℂ) * ρ * (spectrum a ν : ℂ)) * hφ

theorem fourierChar_eq_iff (x y : ℝ) : (𝐞 x : ℂ) = 𝐞 y ↔ ∃ m : ℤ, x = y + m := by
  rw [Real.fourierChar_apply, Real.fourierChar_apply]
  constructor
  · intro h
    have h' : cexp (↑(2 * π * x) * I - ↑(2 * π * y) * I) = 1 := by
      rw [Complex.exp_sub, h, div_self (Complex.exp_ne_zero _)]
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h'
    refine ⟨m, ?_⟩
    have hm' : ((2 * π * (x - y) : ℝ) : ℂ) * I = ((2 * π * m : ℝ) : ℂ) * I := by
      push_cast at hm ⊢; linear_combination hm
    have := ofReal_injective (mul_right_cancel₀ I_ne_zero hm')
    have hπ : (2 * π : ℝ) ≠ 0 := by positivity
    have : x - y = m := mul_left_cancel₀ hπ (by linarith)
    linarith
  · rintro ⟨m, rfl⟩
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨m, by push_cast; ring⟩

/-- **Dispersion is identified modulo `1/h²`** from single-reflector data at `ν, ν ± h`: two
single-reflector models (any `ρ, τ₀`) with equal data there have `(β − β') h² ∈ ℤ`. -/
theorem dispersion_identified (a : ℝ → ℂ) {ρ ρ' : ℂ} (hρ : ρ ≠ 0) (hρ' : ρ' ≠ 0)
    (τ₀ τ₀' β β' ν₀ ν h : ℝ)
    (h0 : spectrum a ν ≠ 0) (hp : spectrum a (ν + h) ≠ 0) (hm : spectrum a (ν - h) ≠ 0)
    (hX : ∀ μ ∈ ({ν - h, ν, ν + h} : Set ℝ),
      phaseStepped a (disperse β ν₀ fun ν => ρ * 𝐞 (-(τ₀ * ν))) μ =
        phaseStepped a (disperse β' ν₀ fun ν => ρ' * 𝐞 (-(τ₀' * ν))) μ) :
    ∃ m : ℤ, β * h ^ 2 = β' * h ^ 2 + m := by
  have r1 := secondRatio_single a hρ τ₀ β ν₀ ν h h0 hp hm
  have r2 := secondRatio_single a hρ' τ₀' β' ν₀ ν h h0 hp hm
  simp only at r1 r2
  rw [hX (ν + h) (by simp), hX (ν - h) (by simp), hX ν (by simp)] at r1
  exact (fourierChar_eq_iff _ _).mp (r1.symm.trans r2)

/-- Within a window `|β − β'| h² < 1` the dispersion is unique. -/
theorem dispersion_unique_of_window {β β' h : ℝ} (hh : h ≠ 0) (hw : |β - β'| * h ^ 2 < 1)
    (hm : ∃ m : ℤ, β * h ^ 2 = β' * h ^ 2 + m) : β = β' := by
  obtain ⟨m, hm⟩ := hm
  have hm' : |(m : ℝ)| < 1 := by
    have : (m : ℝ) = (β - β') * h ^ 2 := by linarith
    rw [this, abs_mul, abs_of_nonneg (sq_nonneg h)]; exact hw
  have hm0 : m = 0 := by
    have : |m| < 1 := by exact_mod_cast hm'
    have := abs_lt.mp this
    omega
  subst hm0
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  have h0 : (β - β') * h ^ 2 = 0 := by push_cast at hm; linarith
  rcases mul_eq_zero.mp h0 with h1 | h1
  · linarith
  · exact absurd h1 hh2

/-- **Delay identified modulo `1/h`** once the dispersion is known (the spectral-domain depth-range
ambiguity): equal single-reflector data at `ν, ν + h` force `(τ₀ − τ₀') h ∈ ℤ`. -/
theorem delay_identified (a : ℝ → ℂ) {ρ ρ' : ℂ} (hρ : ρ ≠ 0) (hρ' : ρ' ≠ 0)
    (τ₀ τ₀' β ν₀ ν h : ℝ) (h0 : spectrum a ν ≠ 0) (hp : spectrum a (ν + h) ≠ 0)
    (hX : ∀ μ ∈ ({ν, ν + h} : Set ℝ),
      phaseStepped a (disperse β ν₀ fun ν => ρ * 𝐞 (-(τ₀ * ν))) μ =
        phaseStepped a (disperse β ν₀ fun ν => ρ' * 𝐞 (-(τ₀' * ν))) μ) :
    ∃ m : ℤ, τ₀' * h = τ₀ * h + m := by
  have r1 := firstRatio_single a hρ τ₀ β ν₀ ν h h0 hp
  have r2 := firstRatio_single a hρ' τ₀' β ν₀ ν h h0 hp
  simp only at r1 r2
  rw [hX (ν + h) (by simp), hX ν (by simp)] at r1
  obtain ⟨m, hm⟩ := (fourierChar_eq_iff _ _).mp (r1.symm.trans r2)
  exact ⟨m, by linarith⟩

/-! ## Three dimensions: lateral columns and optical path -/

/-- Round-trip group delay of a reflector at depth `z` in a medium of group index `n`. -/
def roundTripDelay (c n z : ℝ) : ℝ := 2 * n * z / c

/-- Only the optical path `n z` is seen: `(n, z) ↦ (n t, z / t)` leaves every delay unchanged. -/
theorem roundTripDelay_scale (c n z : ℝ) {t : ℝ} (ht : t ≠ 0) :
    roundTripDelay c (n * t) (z / t) = roundTripDelay c n z := by
  unfold roundTripDelay
  field_simp

/-- Phase-stepped data of a volume `r : lateral position → reflectivity column`. -/
def volumeData (a : ℝ → ℂ) (r : ℝ × ℝ → ℝ → ℂ) (p : ℝ × ℝ) (ν : ℝ) : ℂ :=
  phaseStepped a (𝓕 (r p)) ν

/-- **3D uniqueness**: with an everywhere non-zero source spectrum, phase-stepped data determine
every volume whose columns are continuous, integrable and have integrable spectra. -/
theorem volume_unique (a : ℝ → ℂ) {r₁ r₂ : ℝ × ℝ → ℝ → ℂ} (hS : ∀ ν, spectrum a ν ≠ 0)
    (h₁ : ∀ p, Continuous (r₁ p) ∧ Integrable (r₁ p) ∧ Integrable (𝓕 (r₁ p)))
    (h₂ : ∀ p, Continuous (r₂ p) ∧ Integrable (r₂ p) ∧ Integrable (𝓕 (r₂ p)))
    (h : volumeData a r₁ = volumeData a r₂) : r₁ = r₂ := by
  funext p
  exact reflectivity_unique a hS (h₁ p).1 (h₁ p).2.1 (h₁ p).2.2 (h₂ p).1 (h₂ p).2.1 (h₂ p).2.2
    fun ν => congrFun (congrFun h p) ν

/-- Gaussian sources have an everywhere non-zero spectrum, so `volume_unique` applies. -/
theorem volume_unique_gauss (a : ℝ → ℂ) (ν₀ Δ : ℝ) (ha : spectrum a = gaussSpectrum ν₀ Δ)
    {r₁ r₂ : ℝ × ℝ → ℝ → ℂ}
    (h₁ : ∀ p, Continuous (r₁ p) ∧ Integrable (r₁ p) ∧ Integrable (𝓕 (r₁ p)))
    (h₂ : ∀ p, Continuous (r₂ p) ∧ Integrable (r₂ p) ∧ Integrable (𝓕 (r₂ p)))
    (h : volumeData a r₁ = volumeData a r₂) : r₁ = r₂ :=
  volume_unique a (fun ν => by rw [ha]; exact (gaussSpectrum_pos ν₀ Δ ν).ne') h₁ h₂ h

end MathlibExt.Analysis.Scattering.OpticalCoherenceInterferometricTomography3D
