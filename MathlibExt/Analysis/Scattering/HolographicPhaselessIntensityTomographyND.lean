/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SpatialSensorArrayDFTTomographyND

/-!
# Holographic Phaseless Intensity Tomography (phase-shifting holography, every `d`)

Track T, rung **T1**. A detector records only intensities. Superposing the unknown scattered field
`s = u_s(x)` with a known reference `r = u_ref(x)` whose phase is stepped by `φ` gives the hologram
`I(φ) = |s + e^{iφ} r|²`. This file proves, pointwise (so at every sensor of any array in any
dimension), the exact algebra of phase-shifting holography and carries the intensity noise into
the complex-field sensor noise consumed by the Track A Step 29 spatial-DFT pipeline.

## Main results

* `holoIntensityAt_eq`: `I = |s|² + |r|² + conj u · conj r · s + u · r · conj s`
  (DC term, object term, twin-image term).
* `fourStep_eq`: **four-step formula** `I(0) - I(π) + i (I(π/2) - I(3π/2)) = 4 conj(r) s`;
  the DC and twin terms cancel exactly. `holoRecover_eq`: exact recovery
  `s = (I(0) - I(π) + i (I(π/2) - I(3π/2))) / (4 conj r)` whenever `r ≠ 0`;
  `holoIntensity_injective`.
* `nStep_eq`: for any `N ≥ 3` equally spaced phase steps `ζᵏ`, `ζ = e^{2πi/N}`,
  `∑ₖ ζᵏ I(ζᵏ) = N conj(r) s`.
* Obstructions: `holoIntensity_zero_ref` (no reference, no phase); `holoIntensity_twinImage`:
  the twin `u² conj(s) r / conj(r)` has the same intensity at `φ` and at `φ + π`;
  `two_step_not_injective`: two antipodal steps never determine `s`.
* Noise transfer: `holoRecover_sub` (exact error), `norm_holoRecover_sub_sq_le`
  (`|ŝ - s|² ≤ ∑ eₖ² / (8 |r|²)`), `norm_holoRecover_sub_le` (`|eₖ| ≤ δ ⇒ |ŝ - s| ≤ δ/(√2 |r|)`),
  `norm_holoRecover_sub_sharp` (the constant is attained), `sum_norm_holoRecover_sub_sq_le`
  (sensor-array `ℓ²` form with `|r| ≥ a`).
* Into the inverse-Born pipeline: `norm_spatialDFTND_holoRecover_sub_le` (intensity noise `δ`
  ⇒ spatial-DFT error `≤ L^d δ / (√2 a)`), `norm_spatialDFTND_holoRecover_sub_fourier_le`
  (aliasing + intensity noise against `𝓕 g (m / L)`), and the plane-wave reference
  `planeWaveRef k x = e^{2πi⟪k, x⟫}` in every dimension (`holoRecover_planeWaveRef`,
  `norm_spatialDFTND_holoRecover_planeWave_sub_le`).

## Scope

The reference `r` is assumed known (amplitude and phase) and the phase steps exact. The Born
model itself is not re-derived here: the output of this file is the complex sensor field with an
explicit error bound, which is exactly the input hypothesis of Step 29's
`norm_spatialDFTND_sub_le` / `norm_spatialDFTND_sub_fourier_le`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.HolographicPhaselessIntensityTomographyND

open _root_.Complex _root_.Real
open scoped ComplexConjugate RealInnerProductSpace FourierTransform

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.FullyDiscreteFiniteSumReconND
open MathlibExt.Analysis.Scattering.SpatialSensorArrayDFTTomographyND

section PhaseShifting

/-- Intensity of object wave `s` superposed with reference `r` carrying unit phasor `u`. -/
def holoIntensityAt (r s u : ℂ) : ℝ := ‖s + u * r‖ ^ 2

/-- Phase-shifted hologram intensity `I(φ) = |u_s + e^{iφ} u_ref|²`. -/
def holoIntensity (r s : ℂ) (φ : ℝ) : ℝ := holoIntensityAt r s (cexp (φ * I))

/-- Four-step combination `I₀ - I₂ + i (I₁ - I₃)`. -/
def fourStepCombo (I₀ I₁ I₂ I₃ : ℝ) : ℂ := ((I₀ - I₂ : ℝ) : ℂ) + I * ((I₁ - I₃ : ℝ) : ℂ)

/-- Reconstruction `ŝ = (I₀ - I₂ + i (I₁ - I₃)) / (4 conj r)`. -/
def holoRecover (r : ℂ) (I₀ I₁ I₂ I₃ : ℝ) : ℂ := fourStepCombo I₀ I₁ I₂ I₃ / (4 * conj r)

/-- The twin image of `s` for the unit phasor `u`. -/
def twinImage (r s u : ℂ) : ℂ := u ^ 2 * conj s * r / conj r

theorem holoIntensityAt_eq (r s u : ℂ) (hu : ‖u‖ = 1) :
    (holoIntensityAt r s u : ℂ) =
      (normSq s : ℂ) + (normSq r : ℂ) + conj u * (conj r * s) + u * (r * conj s) := by
  have hu' : u * conj u = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, hu]; simp
  unfold holoIntensityAt
  rw [Complex.sq_norm, ← mul_conj]
  simp only [map_add, map_mul]
  rw [← mul_conj s, ← mul_conj r]
  linear_combination (r * conj r) * hu'

theorem exp_zero_mul_I : cexp ((0 : ℝ) * I) = 1 := by simp

theorem exp_three_pi_div_two_mul_I : cexp (((3 * π / 2 : ℝ) : ℂ) * I) = -I := by
  have : ((3 * π / 2 : ℝ) : ℂ) * I = π * I + π / 2 * I := by push_cast; ring
  rw [this, Complex.exp_add, exp_pi_mul_I, exp_pi_div_two_mul_I]; ring

theorem fourStep_eq (r s : ℂ) :
    fourStepCombo (holoIntensity r s 0) (holoIntensity r s (π / 2))
      (holoIntensity r s π) (holoIntensity r s (3 * π / 2)) = 4 * conj r * s := by
  unfold fourStepCombo holoIntensity
  have h1 : cexp (((π / 2 : ℝ) : ℂ) * I) = I := by
    push_cast; exact exp_pi_div_two_mul_I
  rw [exp_zero_mul_I, h1, exp_pi_mul_I, exp_three_pi_div_two_mul_I]
  push_cast
  rw [holoIntensityAt_eq r s 1 (by simp), holoIntensityAt_eq r s I (by simp),
    holoIntensityAt_eq r s (-1) (by simp), holoIntensityAt_eq r s (-I) (by simp)]
  simp only [map_one, map_neg, conj_I]
  ring_nf
  rw [I_sq]
  ring

theorem holoRecover_eq (r s : ℂ) (hr : r ≠ 0) :
    holoRecover r (holoIntensity r s 0) (holoIntensity r s (π / 2))
      (holoIntensity r s π) (holoIntensity r s (3 * π / 2)) = s := by
  unfold holoRecover
  rw [fourStep_eq]
  have : conj r ≠ 0 := (map_ne_zero _).mpr hr
  field_simp

theorem holoIntensity_injective (r s s' : ℂ) (hr : r ≠ 0)
    (h₀ : holoIntensity r s 0 = holoIntensity r s' 0)
    (h₁ : holoIntensity r s (π / 2) = holoIntensity r s' (π / 2))
    (h₂ : holoIntensity r s π = holoIntensity r s' π)
    (h₃ : holoIntensity r s (3 * π / 2) = holoIntensity r s' (3 * π / 2)) :
    s = s' := by
  rw [← holoRecover_eq r s hr, ← holoRecover_eq r s' hr, h₀, h₁, h₂, h₃]

theorem holoIntensity_zero_ref (s : ℂ) (φ : ℝ) : holoIntensity 0 s φ = ‖s‖ ^ 2 := by
  simp [holoIntensity, holoIntensityAt]

theorem holoIntensityAt_add_neg (r s u : ℂ) (hu : ‖u‖ = 1) :
    holoIntensityAt r s u + holoIntensityAt r s (-u) = 2 * (‖s‖ ^ 2 + ‖r‖ ^ 2) := by
  have h := holoIntensityAt_eq r s u hu
  have h' := holoIntensityAt_eq r s (-u) (by rw [norm_neg, hu])
  have key : ((holoIntensityAt r s u + holoIntensityAt r s (-u) : ℝ) : ℂ) =
      ((2 * (‖s‖ ^ 2 + ‖r‖ ^ 2) : ℝ) : ℂ) := by
    push_cast
    rw [h, h', normSq_eq_norm_sq, normSq_eq_norm_sq]
    simp only [map_neg]
    push_cast; ring
  exact_mod_cast key

theorem twinImage_add (r s u : ℂ) (hu : ‖u‖ = 1) (hr : r ≠ 0) :
    twinImage r s u + u * r = (u ^ 2 * r / conj r) * conj (s + u * r) := by
  have hu' : u * conj u = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, hu]; simp
  have hc : conj r ≠ 0 := (map_ne_zero _).mpr hr
  unfold twinImage
  rw [map_add, map_mul]
  field_simp
  linear_combination (-(u * conj r)) * hu'

theorem holoIntensityAt_twinImage (r s u : ℂ) (hu : ‖u‖ = 1) (hr : r ≠ 0) :
    holoIntensityAt r (twinImage r s u) u = holoIntensityAt r s u := by
  unfold holoIntensityAt
  rw [twinImage_add r s u hu hr, norm_mul, norm_div, norm_mul, norm_pow, hu, Complex.norm_conj,
    Complex.norm_conj, one_pow, one_mul, div_self (norm_ne_zero_iff.mpr hr), one_mul]

theorem twinImage_neg (r s u : ℂ) : twinImage r s (-u) = twinImage r s u := by
  simp [twinImage]

theorem norm_exp_ofReal_mul_I' (φ : ℝ) : ‖cexp (φ * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I φ

theorem exp_add_pi_mul_I (φ : ℝ) : cexp (((φ + π : ℝ) : ℂ) * I) = -cexp (φ * I) := by
  push_cast
  rw [add_mul, Complex.exp_add, exp_pi_mul_I]; ring

/-- A single hologram, and even the antipodal pair `{φ, φ + π}`, cannot separate `s` from its
twin. -/
theorem holoIntensity_twinImage (r s : ℂ) (hr : r ≠ 0) (φ : ℝ) :
    holoIntensity r (twinImage r s (cexp (φ * I))) φ = holoIntensity r s φ ∧
      holoIntensity r (twinImage r s (cexp (φ * I))) (φ + π) =
        holoIntensity r s (φ + π) := by
  refine ⟨holoIntensityAt_twinImage r s _ (norm_exp_ofReal_mul_I' φ) hr, ?_⟩
  unfold holoIntensity
  rw [exp_add_pi_mul_I, ← twinImage_neg r s (cexp (φ * I))]
  exact holoIntensityAt_twinImage r s _ (by rw [norm_neg, norm_exp_ofReal_mul_I']) hr

theorem two_step_not_injective (φ : ℝ) :
    ∃ r s s' : ℂ, r ≠ 0 ∧ s ≠ s' ∧ holoIntensity r s φ = holoIntensity r s' φ ∧
      holoIntensity r s (φ + π) = holoIntensity r s' (φ + π) := by
  set u := cexp (φ * I)
  have hu : ‖u‖ = 1 := norm_exp_ofReal_mul_I' φ
  have hu' : u * conj u = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, hu]; simp
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; exact zero_ne_one hu
  refine ⟨1, u * I, twinImage 1 (u * I) u, one_ne_zero, ?_, ?_⟩
  · have ht : twinImage 1 (u * I) u = -(u * I) := by
      unfold twinImage
      simp only [map_mul, conj_I, map_one, div_one, mul_one]
      linear_combination (-(u * I)) * hu'
    rw [ht]
    intro h
    have : u * I = 0 := by linear_combination h / 2
    exact mul_ne_zero hu0 I_ne_zero this
  · have := holoIntensity_twinImage 1 (u * I) one_ne_zero φ
    exact ⟨this.1.symm, this.2.symm⟩

theorem fourStepCombo_add (a₀ a₁ a₂ a₃ e₀ e₁ e₂ e₃ : ℝ) :
    fourStepCombo (a₀ + e₀) (a₁ + e₁) (a₂ + e₂) (a₃ + e₃) =
      fourStepCombo a₀ a₁ a₂ a₃ + fourStepCombo e₀ e₁ e₂ e₃ := by
  unfold fourStepCombo; push_cast; ring

theorem norm_fourStepCombo_sq (e₀ e₁ e₂ e₃ : ℝ) :
    ‖fourStepCombo e₀ e₁ e₂ e₃‖ ^ 2 = (e₀ - e₂) ^ 2 + (e₁ - e₃) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [fourStepCombo]
  ring

/-- Exact error of the four-step reconstruction under intensity errors `eₖ`. -/
theorem holoRecover_sub (r s : ℂ) (hr : r ≠ 0) (e₀ e₁ e₂ e₃ : ℝ) :
    holoRecover r (holoIntensity r s 0 + e₀) (holoIntensity r s (π / 2) + e₁)
        (holoIntensity r s π + e₂) (holoIntensity r s (3 * π / 2) + e₃) - s =
      fourStepCombo e₀ e₁ e₂ e₃ / (4 * conj r) := by
  have hc : conj r ≠ 0 := (map_ne_zero _).mpr hr
  unfold holoRecover
  rw [fourStepCombo_add, fourStep_eq]
  field_simp
  ring

/-- Energy form of the noise transfer: `|ŝ - s|² ≤ (e₀² + e₁² + e₂² + e₃²) / (8 |r|²)`. -/
theorem norm_holoRecover_sub_sq_le (r s : ℂ) (hr : r ≠ 0) (e₀ e₁ e₂ e₃ : ℝ) :
    ‖holoRecover r (holoIntensity r s 0 + e₀) (holoIntensity r s (π / 2) + e₁)
        (holoIntensity r s π + e₂) (holoIntensity r s (3 * π / 2) + e₃) - s‖ ^ 2 ≤
      (e₀ ^ 2 + e₁ ^ 2 + e₂ ^ 2 + e₃ ^ 2) / (8 * ‖r‖ ^ 2) := by
  have hr' : 0 < ‖r‖ := norm_pos_iff.mpr hr
  rw [holoRecover_sub r s hr, norm_div, norm_mul, Complex.norm_conj, div_pow,
    norm_fourStepCombo_sq]
  rw [show ‖(4 : ℂ)‖ = 4 by norm_num, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (e₀ + e₂), sq_nonneg (e₁ + e₃), sq_nonneg ‖r‖]

/-- Pointwise noise transfer: intensity errors `≤ δ` give field error `≤ δ / (√2 |r|)`. -/
theorem norm_holoRecover_sub_le (r s : ℂ) (hr : r ≠ 0) {δ : ℝ} (e₀ e₁ e₂ e₃ : ℝ)
    (h₀ : |e₀| ≤ δ) (h₁ : |e₁| ≤ δ) (h₂ : |e₂| ≤ δ) (h₃ : |e₃| ≤ δ) :
    ‖holoRecover r (holoIntensity r s 0 + e₀) (holoIntensity r s (π / 2) + e₁)
        (holoIntensity r s π + e₂) (holoIntensity r s (3 * π / 2) + e₃) - s‖ ≤
      δ / (√2 * ‖r‖) := by
  have hr' : 0 < ‖r‖ := norm_pos_iff.mpr hr
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h₀
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq := norm_holoRecover_sub_sq_le r s hr e₀ e₁ e₂ e₃
  have hb : (e₀ ^ 2 + e₁ ^ 2 + e₂ ^ 2 + e₃ ^ 2) / (8 * ‖r‖ ^ 2) ≤ (δ / (√2 * ‖r‖)) ^ 2 := by
    rw [div_pow, mul_pow, hs2, div_le_div_iff₀ (by positivity) (by positivity)]
    have := sq_le_sq' (abs_le.mp h₀).1 (abs_le.mp h₀).2
    have := sq_le_sq' (abs_le.mp h₁).1 (abs_le.mp h₁).2
    have := sq_le_sq' (abs_le.mp h₂).1 (abs_le.mp h₂).2
    have := sq_le_sq' (abs_le.mp h₃).1 (abs_le.mp h₃).2
    nlinarith [sq_nonneg ‖r‖]
  exact le_of_sq_le_sq (hsq.trans hb) (by positivity)

/-- The constant `1 / √2` is sharp: errors `(δ, δ, -δ, -δ)` attain it. -/
theorem norm_holoRecover_sub_sharp (r s : ℂ) (hr : r ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖holoRecover r (holoIntensity r s 0 + δ) (holoIntensity r s (π / 2) + δ)
        (holoIntensity r s π + -δ) (holoIntensity r s (3 * π / 2) + -δ) - s‖ =
      δ / (√2 * ‖r‖) := by
  have hr' : 0 < ‖r‖ := norm_pos_iff.mpr hr
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < √2 := by positivity
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), holoRecover_sub r s hr, norm_div, norm_mul,
    Complex.norm_conj, div_pow, norm_fourStepCombo_sq, div_pow, mul_pow (√2), hs2,
    show ‖(4 : ℂ)‖ = 4 by norm_num]
  field_simp
  ring

/-- Sensor-array `ℓ²` noise transfer with a reference bounded below by `a > 0`. -/
theorem sum_norm_holoRecover_sub_sq_le {P : Type*} [Fintype P] (r s : P → ℂ) {a : ℝ}
    (ha : 0 < a) (hr : ∀ p, a ≤ ‖r p‖) (e₀ e₁ e₂ e₃ : P → ℝ) :
    ∑ p, ‖holoRecover (r p) (holoIntensity (r p) (s p) 0 + e₀ p)
        (holoIntensity (r p) (s p) (π / 2) + e₁ p) (holoIntensity (r p) (s p) π + e₂ p)
        (holoIntensity (r p) (s p) (3 * π / 2) + e₃ p) - s p‖ ^ 2 ≤
      (∑ p, (e₀ p ^ 2 + e₁ p ^ 2 + e₂ p ^ 2 + e₃ p ^ 2)) / (8 * a ^ 2) := by
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun p _ => ?_
  have hrp : r p ≠ 0 := norm_pos_iff.mp (ha.trans_le (hr p))
  refine (norm_holoRecover_sub_sq_le (r p) (s p) hrp _ _ _ _).trans ?_
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have := hr p
  nlinarith

/-- `N`-step phase shifting (`N ≥ 3` equally spaced phases): `∑ ζᵏ I(ζᵏ) = N conj r s`. -/
theorem nStep_eq {N : ℕ} (hN : 3 ≤ N) (r s : ℂ) :
    ∑ k ∈ Finset.range N, cexp (2 * π * I / N) ^ k *
        (holoIntensityAt r s (cexp (2 * π * I / N) ^ k) : ℂ) = N * conj r * s := by
  set ζ := cexp (2 * π * I / N)
  have hN0 : N ≠ 0 := by omega
  have hζ : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N hN0
  have hnorm : ∀ k : ℕ, ‖ζ ^ k‖ = 1 := fun k => by
    rw [norm_pow, hζ.norm'_eq_one hN0, one_pow]
  have hconj : ∀ k : ℕ, ζ ^ k * conj (ζ ^ k) = 1 := fun k => by
    rw [mul_conj, normSq_eq_norm_sq, hnorm]; simp
  have hs1 : ∑ k ∈ Finset.range N, ζ ^ k = 0 := hζ.geom_sum_eq_zero (by omega)
  have hζ2 : ζ ^ 2 ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by omega)
  have hs2 : ∑ k ∈ Finset.range N, (ζ ^ 2) ^ k = 0 := by
    rw [geom_sum_eq hζ2, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
      zero_div]
  have hterm : ∀ k ∈ Finset.range N, ζ ^ k * (holoIntensityAt r s (ζ ^ k) : ℂ) =
      ((normSq s : ℂ) + (normSq r : ℂ)) * ζ ^ k + conj r * s + (r * conj s) * (ζ ^ 2) ^ k := by
    intro k _
    rw [holoIntensityAt_eq r s _ (hnorm k)]
    have := hconj k
    rw [← pow_mul, mul_comm 2 k, pow_mul]
    linear_combination (conj r * s) * this
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hs1, hs2, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  ring

end PhaseShifting

section IntoBornPipeline

/-- Intensity noise `δ` at every sensor of the Step 29 grid, reference `|r| ≥ a`: the spatial DFT
of the holographic reconstruction is within `L^d δ / (√2 a)` of that of the true field. -/
theorem norm_spatialDFTND_holoRecover_sub_le {d : ℕ} {L : ℝ} (hL : 0 < L) {N_s : ℕ}
    (hNs : 0 < N_s) (r s : (Fin d → Fin N_s) → ℂ) {a δ : ℝ} (ha : 0 < a)
    (hr : ∀ p, a ≤ ‖r p‖) (e₀ e₁ e₂ e₃ : (Fin d → Fin N_s) → ℝ)
    (h₀ : ∀ p, |e₀ p| ≤ δ) (h₁ : ∀ p, |e₁ p| ≤ δ) (h₂ : ∀ p, |e₂ p| ≤ δ)
    (h₃ : ∀ p, |e₃ p| ≤ δ) (m : Fin d → ℤ) :
    ‖spatialDFTND L N_s (fun p => holoRecover (r p) (holoIntensity (r p) (s p) 0 + e₀ p)
        (holoIntensity (r p) (s p) (π / 2) + e₁ p) (holoIntensity (r p) (s p) π + e₂ p)
        (holoIntensity (r p) (s p) (3 * π / 2) + e₃ p)) m - spatialDFTND L N_s s m‖ ≤
      L ^ d * (δ / (√2 * a)) := by
  refine norm_spatialDFTND_sub_le hL hNs (fun p => ?_) m
  have hrp : r p ≠ 0 := norm_pos_iff.mp (ha.trans_le (hr p))
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (h₀ p)
  refine (norm_holoRecover_sub_le (r p) (s p) hrp _ _ _ _ (h₀ p) (h₁ p) (h₂ p) (h₃ p)).trans ?_
  exact div_le_div_of_nonneg_left hδ (by positivity) (by gcongr; exact hr p)

/-- End to end: holographic intensities of a field `g` sampled on the Step 29 grid, with intensity
noise `δ` and reference `|r| ≥ a`, give `𝓕 g (m / L)` up to aliasing plus `L^d δ / (√2 a)`. -/
theorem norm_spatialDFTND_holoRecover_sub_fourier_le {d : ℕ} (hd : 1 ≤ d)
    {R L β S_meas : ℝ} (hR : 0 < R) (hRL : 2 * R < L) (hβ : (d : ℝ) / 2 < β)
    (hSm : 0 ≤ S_meas) {g : Rd d → ℂ} (hg_cont : Continuous g)
    (hg_supp : ∀ x : Rd d, R < ‖x‖ → g x = 0)
    (hsob_sum : Summable (fun n : Fin d → ℤ =>
      ‖latticeFreqND L n‖ ^ (2 * β) * ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 g (latticeFreqND L n)‖ ^ 2))
    (hsob_le : L ^ d * ∑' n : Fin d → ℤ,
      ‖latticeFreqND L n‖ ^ (2 * β) * ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 g (latticeFreqND L n)‖ ^ 2 ≤
      S_meas ^ 2)
    {K_s N_s : ℕ} (hNs : 2 * K_s + 1 ≤ N_s) (r : (Fin d → Fin N_s) → ℂ) {a δ : ℝ}
    (ha : 0 < a) (hr : ∀ p, a ≤ ‖r p‖) (e₀ e₁ e₂ e₃ : (Fin d → Fin N_s) → ℝ)
    (h₀ : ∀ p, |e₀ p| ≤ δ) (h₁ : ∀ p, |e₁ p| ≤ δ) (h₂ : ∀ p, |e₂ p| ≤ δ)
    (h₃ : ∀ p, |e₃ p| ≤ δ) {m : Fin d → ℤ} (hm : m ∈ latticeCubeND d K_s) :
    ‖spatialDFTND L N_s (fun p => holoRecover (r p)
        (holoIntensity (r p) (g (spatialGridPointND L N_s p)) 0 + e₀ p)
        (holoIntensity (r p) (g (spatialGridPointND L N_s p)) (π / 2) + e₁ p)
        (holoIntensity (r p) (g (spatialGridPointND L N_s p)) π + e₂ p)
        (holoIntensity (r p) (g (spatialGridPointND L N_s p)) (3 * π / 2) + e₃ p)) m -
        𝓕 g (latticeFreqND L m)‖ ≤
      spatialDFTAliasingConstND d β * L ^ (β + (d : ℝ) / 2) * S_meas / (N_s : ℝ) ^ β +
        L ^ d * (δ / (√2 * a)) := by
  refine norm_spatialDFTND_sub_fourier_le hd hR hRL hβ hSm hg_cont hg_supp hsob_sum hsob_le hNs
    _ (fun p => ?_) hm
  have hrp : r p ≠ 0 := norm_pos_iff.mp (ha.trans_le (hr p))
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (h₀ p)
  refine (norm_holoRecover_sub_le (r p) _ hrp _ _ _ _ (h₀ p) (h₁ p) (h₂ p) (h₃ p)).trans ?_
  exact div_le_div_of_nonneg_left hδ (by positivity) (by gcongr; exact hr p)

/-- Plane-wave reference `x ↦ e^{2πi⟪k, x⟫}` on `ℝ^d`. -/
def planeWaveRef {d : ℕ} (k x : Rd d) : ℂ := cexp ((2 * π * ⟪k, x⟫ : ℝ) * I)

theorem norm_planeWaveRef {d : ℕ} (k x : Rd d) : ‖planeWaveRef k x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- With a plane-wave reference, four-step holography recovers the field at every point of `ℝ^d`,
and intensity noise `δ` costs at most `δ / √2`. -/
theorem holoRecover_planeWaveRef {d : ℕ} (k : Rd d) (s : Rd d → ℂ) (x : Rd d) :
    holoRecover (planeWaveRef k x) (holoIntensity (planeWaveRef k x) (s x) 0)
        (holoIntensity (planeWaveRef k x) (s x) (π / 2))
        (holoIntensity (planeWaveRef k x) (s x) π)
        (holoIntensity (planeWaveRef k x) (s x) (3 * π / 2)) = s x ∧
      ∀ {δ : ℝ} (e₀ e₁ e₂ e₃ : ℝ), |e₀| ≤ δ → |e₁| ≤ δ → |e₂| ≤ δ → |e₃| ≤ δ →
        ‖holoRecover (planeWaveRef k x) (holoIntensity (planeWaveRef k x) (s x) 0 + e₀)
            (holoIntensity (planeWaveRef k x) (s x) (π / 2) + e₁)
            (holoIntensity (planeWaveRef k x) (s x) π + e₂)
            (holoIntensity (planeWaveRef k x) (s x) (3 * π / 2) + e₃) - s x‖ ≤ δ / √2 := by
  have hr : planeWaveRef k x ≠ 0 := by
    intro h; have := norm_planeWaveRef k x; rw [h, norm_zero] at this; exact zero_ne_one this
  refine ⟨holoRecover_eq _ _ hr, fun e₀ e₁ e₂ e₃ h₀ h₁ h₂ h₃ => ?_⟩
  have := norm_holoRecover_sub_le _ (s x) hr e₀ e₁ e₂ e₃ h₀ h₁ h₂ h₃
  rwa [norm_planeWaveRef, mul_one] at this

/-- Plane-wave reference on the Step 29 sensor grid: spatial-DFT error `≤ L^d δ / √2`. -/
theorem norm_spatialDFTND_holoRecover_planeWave_sub_le {d : ℕ} {L : ℝ} (hL : 0 < L) {N_s : ℕ}
    (hNs : 0 < N_s) (k : Rd d) (s : (Fin d → Fin N_s) → ℂ) {δ : ℝ}
    (e₀ e₁ e₂ e₃ : (Fin d → Fin N_s) → ℝ)
    (h₀ : ∀ p, |e₀ p| ≤ δ) (h₁ : ∀ p, |e₁ p| ≤ δ) (h₂ : ∀ p, |e₂ p| ≤ δ)
    (h₃ : ∀ p, |e₃ p| ≤ δ) (m : Fin d → ℤ) :
    ‖spatialDFTND L N_s (fun p =>
        holoRecover (planeWaveRef k (spatialGridPointND L N_s p))
          (holoIntensity (planeWaveRef k (spatialGridPointND L N_s p)) (s p) 0 + e₀ p)
          (holoIntensity (planeWaveRef k (spatialGridPointND L N_s p)) (s p) (π / 2) + e₁ p)
          (holoIntensity (planeWaveRef k (spatialGridPointND L N_s p)) (s p) π + e₂ p)
          (holoIntensity (planeWaveRef k (spatialGridPointND L N_s p)) (s p) (3 * π / 2) +
            e₃ p)) m - spatialDFTND L N_s s m‖ ≤ L ^ d * (δ / √2) := by
  have := norm_spatialDFTND_holoRecover_sub_le hL hNs
    (fun p => planeWaveRef k (spatialGridPointND L N_s p)) s one_pos
    (fun p => (norm_planeWaveRef k _).ge) e₀ e₁ e₂ e₃ h₀ h₁ h₂ h₃ m
  rwa [mul_one] at this

end IntoBornPipeline

end MathlibExt.Analysis.Scattering.HolographicPhaselessIntensityTomographyND
