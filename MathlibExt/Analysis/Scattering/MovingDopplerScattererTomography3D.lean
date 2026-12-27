/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.InverseBornSeries

/-!
# Moving Doppler Scatterer Tomography in `ℝ³`

Track H, rung H4. A scattering contrast `η : ℝ³ → ℂ` translating rigidly with constant velocity
`v ∈ ℝ³` occupies `x ↦ η (x - t • v)` at time `t`.

## The data model (stated, not derived)

We use the **quasi-static first-Born Doppler model**: the far-field datum recorded at time `t`
for wavenumber `k`, incident direction `θ` and observation direction `ω` is the static first-Born
amplitude (`InverseBornSeries.bornAmplitude`, the Fourier Diffraction Theorem convention
`∫ exp(-i k ⟨x, ω - θ⟩) η(x) dx`) of the scatterer frozen at its time-`t` position:

`dopplerBornData k η v ω θ t = bornAmplitude k (x ↦ η (x - t • v)) ω θ`.

This is the standard slow-motion model: it is first order in `|v| / c` (units `c = 1`), it
neglects relativistic and acceleration corrections and the travel time of the wave across the
object, and it is linear in `η` (single scattering). Nothing below claims more than this model.

## Main results

1. **Exact Doppler law** (`dopplerBornData_eq`, `receivedSignal_eq`): the time series is a pure
   tone, `D(t) = exp(-i f t) · bornAmplitude k η ω θ` with bistatic Doppler frequency
   `f = dopplerFrequency k v ω θ = k ⟨ω - θ, v⟩`; with the carrier `exp(-i k t)` the received
   angular frequency is `k (1 + ⟨ω - θ, v⟩)`, the classical first-order bistatic Doppler shift.
2. **Closed-form Doppler frequency** from the time derivative (`dopplerFrequency_eq_deriv`) and
   from two snapshots (`dopplerFrequency_eq_arg`, valid while `|f τ| < π`: no aliasing).
3. **Closed-form velocity** from three backscatter Doppler frequencies along the coordinate axes
   (`velocity_eq_backscatter_sum`) and its **Lipschitz stability**
   (`norm_velocity_sub_le_backscatter`, constant `(2k)⁻¹`).
4. **Joint uniqueness of `(η, v)` from multi-frequency multi-angle Doppler Born data**
   (`joint_recovery`) for `η` in the Fourier-inversion class (continuous, integrable, integrable
   Fourier transform) and `η ≠ 0`; the hypothesis `η ≠ 0` is necessary
   (`dopplerBornData_of_eta_zero`).
5. **Single-frequency velocity uniqueness** (`velocity_eq_of_singleFrequency`): at one fixed `k`,
   the velocity is determined as soon as `𝓕 η` is nonzero somewhere inside the open Ewald ball;
   the contrast itself is then only determined on the Ewald ball (`fourier_eq_on_ewaldBall`).
6. **Stability** of demodulation under data noise and frequency error
   (`norm_demodulated_sub_le`) and a sup-norm stability for the contrast
   (`norm_sub_le_integral_fourier_sub`, `norm_sub_le_of_measured_spectrum`).

## Scope (honest)

* Velocity *stability* is proved for the explicit backscatter triple only; for a general spanning
  triple only uniqueness is proved.
* Stability of the two-snapshot phase estimator (the `arg` formula) under noise is not proved.
* At a single frequency the contrast is determined only through `𝓕 η` on the Ewald ball.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.MovingDopplerScattererTomography3D

open MeasureTheory FourierTransform Metric Set Filter
open scoped RealInnerProductSpace

open MathlibExt.Analysis.Scattering.InverseBornSeries

/-- Euclidean three-space. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-! ### Section 1: The moving scatterer and its Doppler Born data -/

section Model

/-- The contrast `η` translated rigidly with velocity `v`, frozen at time `t`:
`x ↦ η (x - t • v)`. -/
def movingScatterer (η : R3 → ℂ) (v : R3) (t : ℝ) (x : R3) : ℂ :=
  η (x - t • v)

theorem movingScatterer_eq (η : R3 → ℂ) (v : R3) (t : ℝ) :
    movingScatterer η v t = fun x => η (x - t • v) := rfl

/-- **Quasi-static first-Born Doppler data** at time `t`: the first-Born far-field amplitude of
the scatterer frozen at its time-`t` position. -/
def dopplerBornData (k : ℝ) (η : R3 → ℂ) (v ω θ : R3) (t : ℝ) : ℂ :=
  bornAmplitude k (movingScatterer η v t) ω θ

/-- **Bistatic Doppler frequency** `k ⟨ω - θ, v⟩` (units `c = 1`). -/
def dopplerFrequency (k : ℝ) (v ω θ : R3) : ℝ :=
  k * ⟪ω - θ, v⟫

theorem dopplerFrequency_eq_inner (k : ℝ) (v ω θ : R3) :
    dopplerFrequency k v ω θ = ⟪k • (ω - θ), v⟫ := by
  rw [dopplerFrequency, real_inner_smul_left]

/-- **Fourier shift law** for the Fourier transform on `ℝ³`, with no integrability hypothesis:
`𝓕 (x ↦ f (x - a)) ξ = exp(-2πi ⟨a, ξ⟩) 𝓕 f ξ`. -/
theorem fourier_comp_sub_right (f : R3 → ℂ) (a ξ : R3) :
    𝓕 (fun x => f (x - a)) ξ =
      Complex.exp (↑(-2 * Real.pi * ⟪a, ξ⟫) * Complex.I) * 𝓕 f ξ := by
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_const_mul]
  have h := integral_add_right_eq_self (μ := (volume : Measure R3))
    (fun x => Complex.exp (↑(-2 * Real.pi * ⟪x, ξ⟫) * Complex.I) • f (x - a)) a
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul, add_sub_cancel_right, inner_add_left]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- At time `0` the Doppler datum is the static first-Born amplitude. -/
theorem dopplerBornData_zero_time (k : ℝ) (η : R3 → ℂ) (v ω θ : R3) :
    dopplerBornData k η v ω θ 0 = bornAmplitude k η ω θ := by
  rw [dopplerBornData, movingScatterer_eq]
  simp

/-- **Exact Doppler law**: under the quasi-static Born model the time series at fixed
`(k, ω, θ)` is the pure tone `exp(-i f t) · bornAmplitude k η ω θ`, `f = k ⟨ω - θ, v⟩`. -/
theorem dopplerBornData_eq (k : ℝ) (η : R3 → ℂ) (v ω θ : R3) (t : ℝ) :
    dopplerBornData k η v ω θ t =
      Complex.exp (-(Complex.I * ((dopplerFrequency k v ω θ * t : ℝ) : ℂ))) *
        bornAmplitude k η ω θ := by
  rw [dopplerBornData, bornAmplitude, bornAmplitude, movingScatterer_eq, fourier_comp_sub_right]
  congr 2
  rw [real_inner_smul_left, real_inner_smul_right, dopplerFrequency, real_inner_comm]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

/-- **Received frequency (first-order bistatic Doppler shift)**: with the incident carrier
`exp(-i k t)` the received signal oscillates at angular frequency `k (1 + ⟨ω - θ, v⟩)`. -/
theorem receivedSignal_eq (k : ℝ) (η : R3 → ℂ) (v ω θ : R3) (t : ℝ) :
    Complex.exp (-(Complex.I * ((k * t : ℝ) : ℂ))) * dopplerBornData k η v ω θ t =
      Complex.exp (-(Complex.I * ((k * (1 + ⟪ω - θ, v⟫) * t : ℝ) : ℂ))) *
        bornAmplitude k η ω θ := by
  rw [dopplerBornData_eq, ← mul_assoc, ← Complex.exp_add, dopplerFrequency]
  congr 2
  push_cast
  ring

/-- **Non-identifiability without a scatterer**: the zero contrast produces zero data for every
velocity, so `η ≠ 0` is necessary for velocity recovery. -/
theorem dopplerBornData_of_eta_zero (k : ℝ) (v ω θ : R3) (t : ℝ) :
    dopplerBornData k (fun _ => 0) v ω θ t = 0 := by
  rw [dopplerBornData, movingScatterer_eq]
  simp [bornAmplitude, Real.fourier_eq]

/-- **Blind configurations**: if `ω - θ ⟂ v` the datum does not move in time. -/
theorem dopplerBornData_const_of_inner_eq_zero (k : ℝ) (η : R3 → ℂ) {v ω θ : R3}
    (h : ⟪ω - θ, v⟫ = 0) (t : ℝ) :
    dopplerBornData k η v ω θ t = bornAmplitude k η ω θ := by
  rw [dopplerBornData_eq, dopplerFrequency, h]
  simp

end Model

/-! ### Section 2: Closed-form Doppler frequency -/

section Frequency

/-- Derivative of a pure tone `t ↦ exp(-i a t) c`. -/
theorem hasDerivAt_tone (a : ℝ) (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (-(Complex.I * ((a * s : ℝ) : ℂ))) * c)
      (-(Complex.I * (a : ℂ)) * (Complex.exp (-(Complex.I * ((a * t : ℝ) : ℂ))) * c)) t := by
  have h1 : HasDerivAt (fun s : ℝ => ((a * s : ℝ) : ℂ)) (a : ℂ) t := by
    simpa using ((hasDerivAt_id t).const_mul a).ofReal_comp
  have h2 := ((h1.const_mul Complex.I).neg.cexp).mul_const c
  simp only [Pi.neg_apply] at h2
  convert h2 using 1
  ring

/-- **Time derivative of the Doppler data**: `D'(t) = -i f D(t)`. -/
theorem hasDerivAt_dopplerBornData (k : ℝ) (η : R3 → ℂ) (v ω θ : R3) (t : ℝ) :
    HasDerivAt (fun s => dopplerBornData k η v ω θ s)
      (-(Complex.I * (dopplerFrequency k v ω θ : ℂ)) * dopplerBornData k η v ω θ t) t := by
  have hfun : (fun s => dopplerBornData k η v ω θ s) = fun s : ℝ =>
      Complex.exp (-(Complex.I * ((dopplerFrequency k v ω θ * s : ℝ) : ℂ))) *
        bornAmplitude k η ω θ := funext fun s => dopplerBornData_eq k η v ω θ s
  rw [hfun, dopplerBornData_eq]
  exact hasDerivAt_tone _ _ t

/-- **Closed-form Doppler frequency from the time derivative**:
`f = i D'(0) / D(0)` whenever the static amplitude is nonzero. -/
theorem dopplerFrequency_eq_deriv (k : ℝ) (η : R3 → ℂ) (v ω θ : R3)
    (h0 : bornAmplitude k η ω θ ≠ 0) :
    (dopplerFrequency k v ω θ : ℂ) =
      Complex.I * deriv (fun s => dopplerBornData k η v ω θ s) 0 /
        dopplerBornData k η v ω θ 0 := by
  rw [(hasDerivAt_dopplerBornData k η v ω θ 0).deriv, dopplerBornData_zero_time]
  field_simp
  rw [Complex.I_sq]
  ring

/-- **Closed-form Doppler frequency from two snapshots** (no aliasing: `|f τ| < π`):
`f = - arg (D(τ) · conj D(0)) / τ`. -/
theorem dopplerFrequency_eq_arg (k : ℝ) (η : R3 → ℂ) (v ω θ : R3) {τ : ℝ} (hτ : 0 < τ)
    (h0 : bornAmplitude k η ω θ ≠ 0) (halias : |dopplerFrequency k v ω θ * τ| < Real.pi) :
    dopplerFrequency k v ω θ =
      -Complex.arg (dopplerBornData k η v ω θ τ * (starRingEnd ℂ) (dopplerBornData k η v ω θ 0))
        / τ := by
  set f := dopplerFrequency k v ω θ
  set A := bornAmplitude k η ω θ
  have hprod : dopplerBornData k η v ω θ τ * (starRingEnd ℂ) (dopplerBornData k η v ω θ 0) =
      ((Complex.normSq A : ℝ) : ℂ) * Complex.exp (((-(f * τ) : ℝ) : ℂ) * Complex.I) := by
    rw [dopplerBornData_eq, dopplerBornData_zero_time, mul_assoc, Complex.mul_conj]
    simp only [f, A]
    push_cast
    ring
  have hpos : 0 < Complex.normSq A := Complex.normSq_pos.mpr h0
  rw [hprod, Complex.arg_real_mul _ hpos, Complex.arg_exp_mul_I,
    (toIocMod_eq_self Real.two_pi_pos).mpr]
  · field_simp
  · rw [abs_lt] at halias
    constructor <;> linarith

end Frequency

/-! ### Section 3: Velocity from Doppler frequencies -/

section Velocity

/-- An inner product vanishing on a ball forces the vector to vanish. -/
theorem eq_zero_of_inner_eq_zero_on_ball {q₀ w : R3} {r : ℝ} (hr : 0 < r)
    (h : ∀ q ∈ ball q₀ r, ⟪q, w⟫ = 0) : w = 0 := by
  set s : ℝ := r / (2 * (‖w‖ + 1))
  have hw1 : 0 < ‖w‖ + 1 := by positivity
  have hs : 0 < s := by positivity
  have hmem : q₀ + s • w ∈ ball q₀ r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    have hsw : s * (‖w‖ + 1) = r / 2 := by
      simp only [s]
      field_simp
    nlinarith
  have h1 := h _ hmem
  rw [inner_add_left, h q₀ (mem_ball_self hr), zero_add, real_inner_smul_left,
    mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact absurd h1 hs.ne'
  · exact inner_self_eq_zero.mp h1

/-- Two pure tones with the same nonzero amplitude coincide for all times only if their
frequencies coincide. -/
theorem freq_eq_of_tone_eq {a b : ℝ} {c : ℂ} (hc : c ≠ 0)
    (h : ∀ t : ℝ, Complex.exp (-(Complex.I * ((a * t : ℝ) : ℂ))) * c =
      Complex.exp (-(Complex.I * ((b * t : ℝ) : ℂ))) * c) : a = b := by
  have hfun : (fun s : ℝ => Complex.exp (-(Complex.I * ((a * s : ℝ) : ℂ))) * c) =
      fun s : ℝ => Complex.exp (-(Complex.I * ((b * s : ℝ) : ℂ))) * c := funext h
  have ha := hasDerivAt_tone a c 0
  rw [hfun] at ha
  have huniq := ha.unique (hasDerivAt_tone b c 0)
  simp only [mul_zero, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero,
    one_mul] at huniq
  have h2 := mul_right_cancel₀ hc huniq
  rw [neg_inj] at h2
  exact_mod_cast mul_left_cancel₀ Complex.I_ne_zero h2

/-- **One configuration, one velocity component**: if the static amplitude at `(k, ω, θ)` is
nonzero and two moving scatterers give the same Doppler time series there, the static amplitudes
agree and the velocities agree along the momentum transfer `k • (ω - θ)`. -/
theorem inner_eq_of_dopplerBornData_eq {k : ℝ} {η η' : R3 → ℂ} {v v' ω θ : R3}
    (h0 : bornAmplitude k η ω θ ≠ 0)
    (h : ∀ t : ℝ, dopplerBornData k η v ω θ t = dopplerBornData k η' v' ω θ t) :
    bornAmplitude k η ω θ = bornAmplitude k η' ω θ ∧
      ⟪k • (ω - θ), v⟫ = ⟪k • (ω - θ), v'⟫ := by
  have hA : bornAmplitude k η ω θ = bornAmplitude k η' ω θ := by
    have := h 0
    rwa [dopplerBornData_zero_time, dopplerBornData_zero_time] at this
  refine ⟨hA, ?_⟩
  rw [← dopplerFrequency_eq_inner, ← dopplerFrequency_eq_inner]
  refine freq_eq_of_tone_eq h0 fun t => ?_
  have := h t
  rw [dopplerBornData_eq, dopplerBornData_eq, ← hA] at this
  exact this

/-- Every nonzero `ξ` is a Born frequency: with `k = π ‖ξ‖ > 0` there are unit directions with
`(k / 2π) • (ω - θ) = ξ`. -/
theorem exists_born_config {ξ : R3} (hξ : ξ ≠ 0) :
    ∃ k : ℝ, 0 < k ∧ ∃ ω θ : R3, ‖ω‖ = 1 ∧ ‖θ‖ = 1 ∧
      (k / (2 * Real.pi)) • (ω - θ) = ξ ∧ k • (ω - θ) = (2 * Real.pi) • ξ := by
  have hk : 0 < Real.pi * ‖ξ‖ := mul_pos Real.pi_pos (norm_pos_iff.mpr hξ)
  have h2 : ‖(2 * Real.pi) • ξ‖ ≤ 2 * (Real.pi * ‖ξ‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    linarith
  obtain ⟨ω, θ, hω, hθ, hcov⟩ := ewald_ball_coverage (by norm_num : 2 ≤ 3) hk h2
  refine ⟨_, hk, ω, θ, hω, hθ, ?_, hcov⟩
  calc ((Real.pi * ‖ξ‖) / (2 * Real.pi)) • (ω - θ)
      = (2 * Real.pi)⁻¹ • ((Real.pi * ‖ξ‖) • (ω - θ)) := by rw [smul_smul]; ring_nf
    _ = (2 * Real.pi)⁻¹ • ((2 * Real.pi) • ξ) := by rw [hcov]
    _ = ξ := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity : (2 * Real.pi) ≠ 0), one_smul]

/-- Every `ξ` in the closed Ewald ball `‖ξ‖ ≤ k / π` is a Born frequency at the fixed `k`. -/
theorem exists_born_config_ewald {k : ℝ} (hk : 0 < k) {ξ : R3} (hξ : ‖ξ‖ ≤ k / Real.pi) :
    ∃ ω θ : R3, ‖ω‖ = 1 ∧ ‖θ‖ = 1 ∧
      (k / (2 * Real.pi)) • (ω - θ) = ξ ∧ k • (ω - θ) = (2 * Real.pi) • ξ := by
  have h2 : ‖(2 * Real.pi) • ξ‖ ≤ 2 * k := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have := (le_div_iff₀ Real.pi_pos).mp hξ
    linarith
  obtain ⟨ω, θ, hω, hθ, hcov⟩ := ewald_ball_coverage (by norm_num : 2 ≤ 3) hk h2
  refine ⟨ω, θ, hω, hθ, ?_, hcov⟩
  calc (k / (2 * Real.pi)) • (ω - θ)
      = (2 * Real.pi)⁻¹ • (k • (ω - θ)) := by rw [smul_smul]; ring_nf
    _ = (2 * Real.pi)⁻¹ • ((2 * Real.pi) • ξ) := by rw [hcov]
    _ = ξ := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity : (2 * Real.pi) ≠ 0), one_smul]

/-- **Velocity uniqueness from a ball of visible frequencies**: if `𝓕 η ≠ 0` on a ball and every
nonzero frequency of the ball is a Born frequency at which the two Doppler time series agree,
then `v = v'`. -/
theorem velocity_eq_of_ball {η η' : R3 → ℂ} {v v' ξ₀ : R3} {r : ℝ} (hr : 0 < r)
    (hne : ∀ ξ ∈ ball ξ₀ r, 𝓕 η ξ ≠ 0)
    (hcfg : ∀ ξ ∈ ball ξ₀ r, ξ ≠ 0 → ∃ k : ℝ, ∃ ω θ : R3,
      (k / (2 * Real.pi)) • (ω - θ) = ξ ∧ k • (ω - θ) = (2 * Real.pi) • ξ ∧
      ∀ t : ℝ, dopplerBornData k η v ω θ t = dopplerBornData k η' v' ω θ t) :
    v = v' := by
  rw [← sub_eq_zero]
  refine eq_zero_of_inner_eq_zero_on_ball (q₀ := ξ₀) hr fun ξ hξ => ?_
  by_cases h0 : ξ = 0
  · rw [h0, inner_zero_left]
  obtain ⟨k, ω, θ, hfreq, hk2, hdat⟩ := hcfg ξ hξ h0
  have hA : bornAmplitude k η ω θ ≠ 0 := by
    rw [bornAmplitude, hfreq]
    exact hne ξ hξ
  have h := (inner_eq_of_dopplerBornData_eq hA hdat).2
  rw [hk2, real_inner_smul_left, real_inner_smul_left] at h
  rw [inner_sub_right]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have := mul_left_cancel₀ hpi h
  linarith

end Velocity

/-! ### Section 4: Joint recovery of `(η, v)` -/

section Joint

/-- **Fourier-inversion class** of contrasts: continuous, integrable, with integrable Fourier
transform (e.g. every Schwartz function). -/
structure DopplerInversionClass (η : R3 → ℂ) : Prop where
  continuous : Continuous η
  integrable : Integrable η
  integrable_fourier : Integrable (𝓕 η)

/-- The Fourier transform of an integrable contrast is continuous. -/
theorem continuous_fourier_of_integrable {η : R3 → ℂ} (hη : Integrable η) :
    Continuous (𝓕 η) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hη

/-- Fourier transforms agreeing off the origin determine contrasts of the inversion class. -/
theorem eq_of_fourier_eq_of_ne_zero {η η' : R3 → ℂ} (hη : DopplerInversionClass η)
    (hη' : DopplerInversionClass η') (h : ∀ ξ : R3, ξ ≠ 0 → 𝓕 η ξ = 𝓕 η' ξ) : η = η' := by
  have hae : 𝓕 η =ᵐ[volume] 𝓕 η' :=
    Filter.mem_of_superset (compl_mem_ae_iff.mpr (measure_singleton (0 : R3)))
      fun ξ hξ => h ξ hξ
  have hinv : 𝓕⁻ (𝓕 η) = 𝓕⁻ (𝓕 η') := by
    funext x
    rw [Real.fourierInv_eq, Real.fourierInv_eq]
    exact integral_congr_ae (hae.mono fun ξ hξ => by simp only [hξ])
  rw [← hη.continuous.fourierInv_fourier_eq hη.integrable hη.integrable_fourier,
    ← hη'.continuous.fourierInv_fourier_eq hη'.integrable hη'.integrable_fourier, hinv]

/-- A nonzero contrast of the inversion class has a nonvanishing Fourier transform somewhere. -/
theorem exists_fourier_ne_zero {η : R3 → ℂ} (hη : DopplerInversionClass η) (hne : η ≠ 0) :
    ∃ ξ : R3, 𝓕 η ξ ≠ 0 := by
  by_contra hall
  push Not at hall
  apply hne
  rw [← hη.continuous.fourierInv_fourier_eq hη.integrable hη.integrable_fourier]
  funext x
  rw [Real.fourierInv_eq]
  simp [hall]

/-- **Joint recovery of contrast and velocity from multi-frequency, multi-angle Doppler Born
data.** If two moving scatterers in the Fourier-inversion class, the first nonzero, give the same
quasi-static first-Born Doppler data for every wavenumber `k > 0`, every pair of unit directions
and every time, then the contrasts and the velocities coincide. -/
theorem joint_recovery {η η' : R3 → ℂ} {v v' : R3} (hη : DopplerInversionClass η)
    (hη' : DopplerInversionClass η') (hne : η ≠ 0)
    (hdata : ∀ k : ℝ, 0 < k → ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → ∀ t : ℝ,
      dopplerBornData k η v ω θ t = dopplerBornData k η' v' ω θ t) :
    η = η' ∧ v = v' := by
  have heq : η = η' := by
    refine eq_of_fourier_eq_of_ne_zero hη hη' fun ξ hξ => ?_
    obtain ⟨k, hk, ω, θ, hω, hθ, hfreq, -⟩ := exists_born_config hξ
    have h := hdata k hk ω θ hω hθ 0
    rwa [dopplerBornData_zero_time, dopplerBornData_zero_time, bornAmplitude, bornAmplitude,
      hfreq] at h
  refine ⟨heq, ?_⟩
  obtain ⟨ξ₀, hξ₀⟩ := exists_fourier_ne_zero hη hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_ne_fun (continuous_fourier_of_integrable hη.integrable) continuous_const) ξ₀ hξ₀
  refine velocity_eq_of_ball (η := η) (η' := η') hr (fun ξ hξ => hball hξ) fun ξ _ hξ0 => ?_
  obtain ⟨k, hk, ω, θ, hω, hθ, hfreq, hk2⟩ := exists_born_config hξ0
  exact ⟨k, ω, θ, hfreq, hk2, hdata k hk ω θ hω hθ⟩

/-- **Single-frequency data determine `𝓕 η` on the Ewald ball** `‖ξ‖ ≤ k / π` (and nothing
more is claimed at one frequency). -/
theorem fourier_eq_on_ewaldBall {k : ℝ} (hk : 0 < k) {η η' : R3 → ℂ} {v v' : R3}
    (hdata : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → ∀ t : ℝ,
      dopplerBornData k η v ω θ t = dopplerBornData k η' v' ω θ t)
    {ξ : R3} (hξ : ‖ξ‖ ≤ k / Real.pi) : 𝓕 η ξ = 𝓕 η' ξ := by
  obtain ⟨ω, θ, hω, hθ, hfreq, -⟩ := exists_born_config_ewald hk hξ
  have h := hdata ω θ hω hθ 0
  rwa [dopplerBornData_zero_time, dopplerBornData_zero_time, bornAmplitude, bornAmplitude,
    hfreq] at h

/-- **Single-frequency velocity uniqueness.** At one fixed wavenumber `k > 0`, if `η` is
integrable and `𝓕 η` does not vanish at some point of the open Ewald ball `‖ξ‖ < k / π`, equal
Doppler Born data over all unit direction pairs and all times force `v = v'` (with `η'`
arbitrary). -/
theorem velocity_eq_of_singleFrequency {k : ℝ} (hk : 0 < k) {η η' : R3 → ℂ} {v v' : R3}
    (hη : Integrable η) {ξ₀ : R3} (hξ₀ : ‖ξ₀‖ < k / Real.pi) (hne : 𝓕 η ξ₀ ≠ 0)
    (hdata : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → ∀ t : ℝ,
      dopplerBornData k η v ω θ t = dopplerBornData k η' v' ω θ t) :
    v = v' := by
  obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_ne_fun (continuous_fourier_of_integrable hη) continuous_const) ξ₀ hne
  set r := min r₁ (k / Real.pi - ‖ξ₀‖)
  have hr : 0 < r := lt_min hr₁ (by linarith)
  refine velocity_eq_of_ball (η := η) (η' := η') hr
    (fun ξ hξ => hball (ball_subset_ball (min_le_left _ _) hξ)) fun ξ hξ _ => ?_
  have hξk : ‖ξ‖ ≤ k / Real.pi := by
    have h1 : dist ξ ξ₀ < k / Real.pi - ‖ξ₀‖ :=
      lt_of_lt_of_le (mem_ball.mp hξ) (min_le_right _ _)
    rw [dist_eq_norm] at h1
    have h2 := norm_le_norm_add_norm_sub' ξ ξ₀
    rw [← norm_neg (ξ - ξ₀), neg_sub] at h1
    have h3 : ‖ξ‖ ≤ ‖ξ₀‖ + ‖ξ - ξ₀‖ := by
      calc ‖ξ‖ = ‖ξ₀ + (ξ - ξ₀)‖ := by rw [add_sub_cancel]
        _ ≤ ‖ξ₀‖ + ‖ξ - ξ₀‖ := norm_add_le _ _
    rw [← norm_neg (ξ - ξ₀), neg_sub] at h3
    linarith
  obtain ⟨ω, θ, hω, hθ, hfreq, hk2⟩ := exists_born_config_ewald hk hξk
  exact ⟨k, ω, θ, hfreq, hk2, hdata ω θ hω hθ⟩

/-- **3D headline**: joint recovery together with the explicit Doppler law. -/
theorem moving_doppler_scatterer_tomography {η η' : R3 → ℂ} {v v' : R3}
    (hη : DopplerInversionClass η) (hη' : DopplerInversionClass η') (hne : η ≠ 0)
    (hdata : ∀ k : ℝ, 0 < k → ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → ∀ t : ℝ,
      dopplerBornData k η v ω θ t = dopplerBornData k η' v' ω θ t) :
    η = η' ∧ v = v' ∧ ∀ (k : ℝ) (ω θ : R3) (t : ℝ),
      dopplerBornData k η v ω θ t =
        Complex.exp (-(Complex.I * ((k * ⟪ω - θ, v⟫ * t : ℝ) : ℂ))) * bornAmplitude k η ω θ := by
  obtain ⟨h1, h2⟩ := joint_recovery hη hη' hne hdata
  exact ⟨h1, h2, fun k ω θ t => dopplerBornData_eq k η v ω θ t⟩

end Joint

/-! ### Section 5: Closed-form velocity and stability -/

section Stability

/-- The `j`-th coordinate unit vector of `ℝ³`. -/
def unitVec (j : Fin 3) : R3 :=
  EuclideanSpace.single j 1

theorem norm_unitVec (j : Fin 3) : ‖unitVec j‖ = 1 := by
  simp [unitVec]

/-- **Backscatter Doppler frequency along an axis**: incident direction `-e_j`, observation
`e_j` (monostatic backscatter) gives `f_j = 2 k v_j`. -/
theorem dopplerFrequency_backscatter (k : ℝ) (v : R3) (j : Fin 3) :
    dopplerFrequency k v (unitVec j) (-unitVec j) = 2 * k * v j := by
  rw [dopplerFrequency, sub_neg_eq_add, ← two_smul ℝ, real_inner_smul_left, unitVec,
    EuclideanSpace.inner_single_left]
  simp only [map_one, one_mul]
  ring

/-- **Closed-form velocity from three backscatter Doppler frequencies**:
`v = Σ_j (2k)⁻¹ f_j e_j`. -/
theorem velocity_eq_backscatter_sum {k : ℝ} (hk : 0 < k) (v : R3) :
    v = ∑ j : Fin 3, ((2 * k)⁻¹ * dopplerFrequency k v (unitVec j) (-unitVec j)) • unitVec j := by
  simp_rw [dopplerFrequency_backscatter]
  have hk2 : (2 * k) ≠ 0 := by positivity
  ext i
  simp [unitVec, Pi.single_apply]
  field_simp

/-- `‖w‖ ≤ Σ_j |w_j|` on `ℝ³`. -/
theorem norm_le_sum_abs (w : R3) : ‖w‖ ≤ ∑ j : Fin 3, |w j| := by
  have hw : w = ∑ j : Fin 3, w j • unitVec j := by
    ext i
    simp [unitVec, Pi.single_apply]
  calc ‖w‖ = ‖∑ j : Fin 3, w j • unitVec j‖ := by rw [← hw]
    _ ≤ ∑ j : Fin 3, ‖w j • unitVec j‖ := norm_sum_le _ _
    _ = ∑ j : Fin 3, |w j| := by
      simp [norm_smul, norm_unitVec]

/-- **Lipschitz stability of the velocity** from backscatter Doppler frequencies:
`‖v - v'‖ ≤ (2k)⁻¹ Σ_j |f_j - f'_j|`. -/
theorem norm_velocity_sub_le_backscatter {k : ℝ} (hk : 0 < k) (v v' : R3) :
    ‖v - v'‖ ≤ (2 * k)⁻¹ * ∑ j : Fin 3,
      |dopplerFrequency k v (unitVec j) (-unitVec j) -
        dopplerFrequency k v' (unitVec j) (-unitVec j)| := by
  simp_rw [dopplerFrequency_backscatter]
  have hsum : ∑ j : Fin 3, |2 * k * v j - 2 * k * v' j| =
      (2 * k) * ∑ j : Fin 3, |(v - v') j| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 * k)]
    simp
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ (by positivity : (2 * k) ≠ 0), one_mul]
  exact norm_le_sum_abs _

/-- **Stability of demodulation**: if the measured time series `D` is within `δ` of the tone
`exp(-i f t) c` and the Doppler frequency is estimated by `f̂`, the demodulated datum
`exp(i f̂ t) D` is within `δ + ‖c‖ |f - f̂| |t|` of the static amplitude `c`. -/
theorem norm_demodulated_sub_le {f fhat t δ : ℝ} {c D : ℂ}
    (hD : ‖D - Complex.exp (-(Complex.I * ((f * t : ℝ) : ℂ))) * c‖ ≤ δ) :
    ‖Complex.exp (Complex.I * ((fhat * t : ℝ) : ℂ)) * D - c‖ ≤ δ + ‖c‖ * (|f - fhat| * |t|) := by
  have hsplit : Complex.exp (Complex.I * ((fhat * t : ℝ) : ℂ)) * D - c =
      Complex.exp (Complex.I * ((fhat * t : ℝ) : ℂ)) *
          (D - Complex.exp (-(Complex.I * ((f * t : ℝ) : ℂ))) * c) +
        (Complex.exp (Complex.I * (((fhat - f) * t : ℝ) : ℂ)) - 1) * c := by
    have he : Complex.exp (Complex.I * ((fhat * t : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * ((f * t : ℝ) : ℂ))) =
          Complex.exp (Complex.I * (((fhat - f) * t : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [mul_sub, ← mul_assoc, he]
    ring
  have hnorm : ‖Complex.exp (Complex.I * ((fhat * t : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I _
  have hphase : ‖Complex.exp (Complex.I * (((fhat - f) * t : ℝ) : ℂ)) - 1‖ ≤
      |f - fhat| * |t| := by
    calc _ ≤ ‖((fhat - f) * t : ℝ)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
      _ = |f - fhat| * |t| := by
        rw [Real.norm_eq_abs, abs_mul, abs_sub_comm]
  rw [hsplit]
  calc _ ≤ ‖Complex.exp (Complex.I * ((fhat * t : ℝ) : ℂ)) *
          (D - Complex.exp (-(Complex.I * ((f * t : ℝ) : ℂ))) * c)‖ +
        ‖(Complex.exp (Complex.I * (((fhat - f) * t : ℝ) : ℂ)) - 1) * c‖ := norm_add_le _ _
    _ ≤ δ + ‖c‖ * (|f - fhat| * |t|) := by
      rw [norm_mul, norm_mul, hnorm, one_mul, mul_comm _ ‖c‖]
      gcongr

/-- **Sup-norm stability of the contrast** in the Fourier-inversion class:
`|η x - η' x| ≤ ∫ ‖𝓕 η - 𝓕 η'‖`. -/
theorem norm_sub_le_integral_fourier_sub {η η' : R3 → ℂ} (hη : DopplerInversionClass η)
    (hη' : DopplerInversionClass η') (x : R3) :
    ‖η x - η' x‖ ≤ ∫ ξ, ‖𝓕 η ξ - 𝓕 η' ξ‖ := by
  have hinv : ∀ g : R3 → ℂ, DopplerInversionClass g → g x = 𝓕 (𝓕 g) (-x) := fun g hg => by
    rw [← Real.fourierInv_eq_fourier_neg,
      hg.continuous.fourierInv_fourier_eq hg.integrable hg.integrable_fourier]
  have hsub : 𝓕 (𝓕 η) (-x) - 𝓕 (𝓕 η') (-x) = 𝓕 (fun ξ => 𝓕 η ξ - 𝓕 η' ξ) (-x) := by
    have hadd := VectorFourier.fourierIntegral_add (μ := (volume : Measure R3))
      Real.continuous_fourierChar (innerSL ℝ).continuous₂
      (hη.integrable_fourier.sub hη'.integrable_fourier) hη'.integrable_fourier
    have h := congrFun hadd (-x)
    simp only [Pi.add_apply, sub_add_cancel] at h
    change 𝓕 (𝓕 η) (-x) = 𝓕 (𝓕 η - 𝓕 η') (-x) + 𝓕 (𝓕 η') (-x) at h
    rw [h, add_sub_cancel_right]
    rfl
  rw [hinv η hη, hinv η' hη', hsub]
  exact Real.norm_fourier_le_integral_norm _ _

/-- **Stability against a measured spectrum**: if the Born spectra of two contrasts of the
inversion class are each within `ε` in `L¹` of the same measured (demodulated) spectrum `S`, the
contrasts are within `2ε` uniformly. -/
theorem norm_sub_le_of_measured_spectrum {η η' : R3 → ℂ} (hη : DopplerInversionClass η)
    (hη' : DopplerInversionClass η') {S : R3 → ℂ} (hS : Integrable S) {ε : ℝ}
    (h1 : ∫ ξ, ‖𝓕 η ξ - S ξ‖ ≤ ε) (h2 : ∫ ξ, ‖𝓕 η' ξ - S ξ‖ ≤ ε) (x : R3) :
    ‖η x - η' x‖ ≤ 2 * ε := by
  refine (norm_sub_le_integral_fourier_sub hη hη' x).trans ?_
  have hi1 : Integrable fun ξ => ‖𝓕 η ξ - S ξ‖ := (hη.integrable_fourier.sub hS).norm
  have hi2 : Integrable fun ξ => ‖𝓕 η' ξ - S ξ‖ := (hη'.integrable_fourier.sub hS).norm
  calc ∫ ξ, ‖𝓕 η ξ - 𝓕 η' ξ‖ ≤ ∫ ξ, (‖𝓕 η ξ - S ξ‖ + ‖𝓕 η' ξ - S ξ‖) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (hi1.add hi2) (Eventually.of_forall fun ξ => ?_)
        calc ‖𝓕 η ξ - 𝓕 η' ξ‖ = ‖(𝓕 η ξ - S ξ) - (𝓕 η' ξ - S ξ)‖ := by
              rw [sub_sub_sub_cancel_right]
          _ ≤ _ := norm_sub_le _ _
    _ = (∫ ξ, ‖𝓕 η ξ - S ξ‖) + ∫ ξ, ‖𝓕 η' ξ - S ξ‖ := integral_add hi1 hi2
    _ ≤ 2 * ε := by linarith

end Stability

end MathlibExt.Analysis.Scattering.MovingDopplerScattererTomography3D
