/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Resonance Poles and Breit–Wigner Tomography

Track K, rung K1. A resonance is a pole `p = ω - iΓ/2` (`Γ > 0`) of a scattering amplitude in the
lower half of the complex wavenumber plane. This file proves, for a single isolated pole:

1. **Pole geometry.** `pole_im_neg_iff`: `Im p < 0 ↔ 0 < Γ`; `normSq_sub_pole`:
   `|k - p|² = (k - ω)² + Γ² / 4` for real `k`.
2. **Breit–Wigner Lorentzian.** `lorentz A ω Γ k = A / ((k - ω)² + Γ² / 4) = A · |k - p|⁻²`
   (`lorentz_eq_normSq_inv`); peak value `4A / Γ²` at `k = ω` (`lorentz_center`,
   `lorentz_le_center`, `lorentz_lt_center`); half maximum at `ω ± Γ / 2` and full width at half
   maximum exactly `Γ` (`lorentz_half_le_iff`).
3. **Single-pole S-matrix and 3D partial-wave cross section.** `sMatrix = (k - p̄) / (k - p)` is
   unitary on the real axis (`norm_sMatrix_ofReal`), has its zero at `p̄` (`sMatrix_conj_pole`), and
   `S = 1 - iΓ / (k - p)` (`sMatrix_eq_one_sub`). The amplitude `T = (S - 1) / (2i)` is
   `(-Γ/2) / (k - p)` (`tAmp_eq`) and `|T|²` is the unitarity-limited Breit–Wigner Lorentzian
   (`normSq_tAmp`, `normSq_tAmp_le_one`, `normSq_tAmp_center`). The 3D partial-wave cross section
   `σ_l = 4π(2l+1)/k² · |T|²` has the Breit–Wigner form (`crossSection_breitWigner`), obeys the
   unitarity bound (`crossSection_le_unitarity`) and saturates it at `k = ω`.
4. **Closed-form recovery from three intensity samples.** `1 / lorentz` is a quadratic in `k`, so
   its divided differences at three distinct real samples give `(ω, Γ, A)` exactly
   (`recover_exact`) and three samples determine the resonance (`params_unique_of_three`). Two
   samples do NOT: `two_samples_not_enough` gives two different resonances that agree at any two
   prescribed wavenumbers. With complex amplitude data two samples suffice for the pole and residue
   (`poleOfTwo_eq`, `residueOfTwo_eq`, `pole_recovered_from_tAmp`), and three cross-section samples
   recover `(ω, Γ)` (`crossSection_recover`).
5. **Perturbation stability.** The intensity recovery map is continuous at exact data
   (`continuousAt_recovery`), hence an `ε`–`δ` stability theorem (`recovery_stable`); the reciprocal
   samples obey the explicit bound `|1/y' - 1/y| ≤ 2δ / y²` for `δ ≤ y / 2`
   (`abs_inv_sub_inv_le`), and the curvature coefficient is Lipschitz in the reciprocal samples
   with an explicit constant (`abs_coefA_sub_le`).

Scope: one isolated pole with no background. Three real samples carry three real parameters, so the
three-sample theorems are about a single resonance; several overlapping poles need more data.
-/

@[expose] public section
noncomputable section

namespace MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D

open Complex

/-! ### Pole geometry -/

/-- The resonance pole `ω - iΓ/2` in the complex wavenumber plane. -/
def pole (ω Γ : ℝ) : ℂ := ⟨ω, -(Γ / 2)⟩

theorem pole_re (ω Γ : ℝ) : (pole ω Γ).re = ω := rfl

theorem pole_im (ω Γ : ℝ) : (pole ω Γ).im = -(Γ / 2) := rfl

theorem pole_eq (ω Γ : ℝ) : pole ω Γ = (ω : ℂ) - I * ((Γ / 2 : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [pole]

/-- A resonance pole lies in the open lower half-plane exactly when its width is positive. -/
theorem pole_im_neg_iff (ω Γ : ℝ) : (pole ω Γ).im < 0 ↔ 0 < Γ := by
  rw [pole_im]; constructor <;> intro h <;> linarith

theorem normSq_sub_pole (ω Γ k : ℝ) :
    normSq ((k : ℂ) - pole ω Γ) = (k - ω) ^ 2 + Γ ^ 2 / 4 := by
  rw [normSq_apply]; simp [pole]; ring

theorem denom_pos {Γ : ℝ} (hΓ : Γ ≠ 0) (ω k : ℝ) : 0 < (k - ω) ^ 2 + Γ ^ 2 / 4 := by
  positivity

theorem sub_pole_ne_zero {ω Γ : ℝ} (hΓ : Γ ≠ 0) (k : ℝ) : (k : ℂ) - pole ω Γ ≠ 0 := by
  intro h
  have := normSq_sub_pole ω Γ k
  rw [h, map_zero] at this
  linarith [denom_pos hΓ ω k]

/-! ### The Breit–Wigner Lorentzian -/

/-- The Breit–Wigner line shape with amplitude `A`, centre `ω` and width `Γ`. -/
def lorentz (A ω Γ k : ℝ) : ℝ := A / ((k - ω) ^ 2 + Γ ^ 2 / 4)

theorem lorentz_eq_normSq_inv (A ω Γ k : ℝ) :
    lorentz A ω Γ k = A * normSq (((k : ℂ) - pole ω Γ)⁻¹) := by
  rw [map_inv₀, normSq_sub_pole, lorentz, div_eq_mul_inv]

theorem lorentz_center (A ω Γ : ℝ) : lorentz A ω Γ ω = 4 * A / Γ ^ 2 := by
  unfold lorentz
  rw [sub_self, zero_pow two_ne_zero, zero_add, div_div_eq_mul_div]
  ring

theorem lorentz_le_center {A Γ : ℝ} (hA : 0 ≤ A) (hΓ : Γ ≠ 0) (ω k : ℝ) :
    lorentz A ω Γ k ≤ lorentz A ω Γ ω := by
  unfold lorentz
  apply div_le_div_of_nonneg_left hA (denom_pos hΓ ω ω)
  nlinarith [sq_nonneg (k - ω)]

theorem lorentz_lt_center {A Γ : ℝ} (hA : 0 < A) (hΓ : Γ ≠ 0) {ω k : ℝ} (hk : k ≠ ω) :
    lorentz A ω Γ k < lorentz A ω Γ ω := by
  unfold lorentz
  have h : 0 < (k - ω) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hk)))
  apply div_lt_div_of_pos_left hA (denom_pos hΓ ω ω)
  rw [sub_self]
  linarith

theorem lorentz_pos {A Γ : ℝ} (hA : 0 < A) (hΓ : Γ ≠ 0) (ω k : ℝ) : 0 < lorentz A ω Γ k :=
  div_pos hA (denom_pos hΓ ω k)

theorem lorentz_add_half (A ω Γ : ℝ) :
    lorentz A ω Γ (ω + Γ / 2) = lorentz A ω Γ ω / 2 := by
  unfold lorentz
  rw [sub_self, add_sub_cancel_left, div_div]
  congr 1
  ring

theorem lorentz_sub_half (A ω Γ : ℝ) :
    lorentz A ω Γ (ω - Γ / 2) = lorentz A ω Γ ω / 2 := by
  unfold lorentz
  rw [sub_self, sub_sub_cancel_left, div_div]
  congr 1
  ring

/-- Full width at half maximum: the Lorentzian is at least half its peak exactly on
`[ω - Γ/2, ω + Γ/2]`, an interval of length `Γ`. -/
theorem lorentz_half_le_iff {A Γ : ℝ} (hA : 0 < A) (hΓ : 0 < Γ) (ω k : ℝ) :
    lorentz A ω Γ ω / 2 ≤ lorentz A ω Γ k ↔ |k - ω| ≤ Γ / 2 := by
  have hc : lorentz A ω Γ ω / 2 = A / (Γ ^ 2 / 2) := by
    unfold lorentz; rw [sub_self, div_div]; congr 1; ring
  rw [hc, lorentz, div_le_div_iff_of_pos_left hA (by positivity) (denom_pos hΓ.ne' ω k)]
  rw [show Γ / 2 = |Γ / 2| by rw [abs_of_pos (by positivity)], ← sq_le_sq]
  constructor <;> intro h <;> nlinarith

/-! ### Single-pole S-matrix, amplitude and 3D partial-wave cross section -/

/-- The single-pole S-matrix `(k - p̄) / (k - p)`. -/
def sMatrix (ω Γ : ℝ) (k : ℂ) : ℂ := (k - (starRingEnd ℂ) (pole ω Γ)) / (k - pole ω Γ)

theorem pole_sub_conj (ω Γ : ℝ) : pole ω Γ - (starRingEnd ℂ) (pole ω Γ) = -(I * Γ) := by
  apply Complex.ext
  · simp [pole]
  · simp [pole]; ring

theorem sMatrix_eq_one_sub {ω Γ : ℝ} {k : ℂ} (hk : k - pole ω Γ ≠ 0) :
    sMatrix ω Γ k = 1 - I * Γ / (k - pole ω Γ) := by
  have h : k - (starRingEnd ℂ) (pole ω Γ) = (k - pole ω Γ) - I * Γ := by
    linear_combination pole_sub_conj ω Γ
  rw [sMatrix, h, sub_div, div_self hk]

/-- Unitarity on the real axis. -/
theorem norm_sMatrix_ofReal {Γ : ℝ} (hΓ : Γ ≠ 0) (ω k : ℝ) : ‖sMatrix ω Γ k‖ = 1 := by
  have hz := sub_pole_ne_zero (ω := ω) hΓ k
  have hc : (k : ℂ) - (starRingEnd ℂ) (pole ω Γ) = (starRingEnd ℂ) ((k : ℂ) - pole ω Γ) := by
    simp [map_sub, Complex.conj_ofReal]
  rw [sMatrix, hc, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hz)]

/-- The S-matrix vanishes at the mirror point `p̄` of the pole. -/
theorem sMatrix_conj_pole (ω Γ : ℝ) : sMatrix ω Γ ((starRingEnd ℂ) (pole ω Γ)) = 0 := by
  simp [sMatrix]

/-- The scattering amplitude `T = (S - 1) / (2i)`. -/
def tAmp (ω Γ : ℝ) (k : ℂ) : ℂ := (sMatrix ω Γ k - 1) / (2 * I)

theorem tAmp_eq {ω Γ : ℝ} {k : ℂ} (hk : k - pole ω Γ ≠ 0) :
    tAmp ω Γ k = (-(Γ : ℂ) / 2) / (k - pole ω Γ) := by
  rw [tAmp, sMatrix_eq_one_sub hk]
  field_simp
  ring_nf

theorem normSq_tAmp {Γ : ℝ} (hΓ : Γ ≠ 0) (ω k : ℝ) :
    normSq (tAmp ω Γ k) = lorentz (Γ ^ 2 / 4) ω Γ k := by
  rw [tAmp_eq (sub_pole_ne_zero hΓ k), map_div₀, normSq_sub_pole, lorentz]
  congr 1
  rw [map_div₀, normSq_neg, normSq_ofReal]
  norm_num
  ring

theorem normSq_tAmp_center {Γ : ℝ} (hΓ : Γ ≠ 0) (ω : ℝ) : normSq (tAmp ω Γ ω) = 1 := by
  rw [normSq_tAmp hΓ, lorentz_center]
  field_simp

theorem normSq_tAmp_le_one {Γ : ℝ} (hΓ : Γ ≠ 0) (ω k : ℝ) : normSq (tAmp ω Γ k) ≤ 1 := by
  rw [normSq_tAmp hΓ, ← normSq_tAmp_center hΓ ω, normSq_tAmp hΓ]
  exact lorentz_le_center (by positivity) hΓ ω k

/-- The `l`-th partial-wave cross section in 3D, `σ_l = 4π(2l+1)/k² · |T|²`. -/
def crossSection (l : ℕ) (ω Γ k : ℝ) : ℝ :=
  4 * Real.pi * (2 * l + 1) / k ^ 2 * normSq (tAmp ω Γ k)

/-- The 3D Breit–Wigner formula. -/
theorem crossSection_breitWigner {Γ : ℝ} (hΓ : Γ ≠ 0) (l : ℕ) (ω k : ℝ) :
    crossSection l ω Γ k =
      4 * Real.pi * (2 * l + 1) / k ^ 2 * ((Γ ^ 2 / 4) / ((k - ω) ^ 2 + Γ ^ 2 / 4)) := by
  rw [crossSection, normSq_tAmp hΓ, lorentz]

/-- The partial-wave unitarity bound. -/
theorem crossSection_le_unitarity {Γ : ℝ} (hΓ : Γ ≠ 0) (l : ℕ) (ω k : ℝ) :
    crossSection l ω Γ k ≤ 4 * Real.pi * (2 * l + 1) / k ^ 2 := by
  rw [crossSection]
  exact mul_le_of_le_one_right (by positivity) (normSq_tAmp_le_one hΓ ω k)

/-- The unitarity bound is attained at the resonance. -/
theorem crossSection_center {Γ : ℝ} (hΓ : Γ ≠ 0) (l : ℕ) (ω : ℝ) :
    crossSection l ω Γ ω = 4 * Real.pi * (2 * l + 1) / ω ^ 2 := by
  rw [crossSection, normSq_tAmp_center hΓ, mul_one]

/-! ### Closed-form recovery from three intensity samples -/

/-- Second divided difference of `z` at `k₁, k₂, k₃`: the leading coefficient of the interpolating
quadratic. -/
def coefA (k₁ k₂ k₃ z₁ z₂ z₃ : ℝ) : ℝ :=
  ((z₃ - z₂) / (k₃ - k₂) - (z₂ - z₁) / (k₂ - k₁)) / (k₃ - k₁)

/-- Linear coefficient of the interpolating quadratic. -/
def coefB (k₁ k₂ k₃ z₁ z₂ z₃ : ℝ) : ℝ :=
  (z₂ - z₁) / (k₂ - k₁) - coefA k₁ k₂ k₃ z₁ z₂ z₃ * (k₁ + k₂)

/-- Constant coefficient of the interpolating quadratic. -/
def coefC (k₁ k₂ k₃ z₁ z₂ z₃ : ℝ) : ℝ :=
  z₁ - coefA k₁ k₂ k₃ z₁ z₂ z₃ * k₁ ^ 2 - coefB k₁ k₂ k₃ z₁ z₂ z₃ * k₁

theorem slope_quadratic (a b c : ℝ) {x y : ℝ} (h : x ≠ y) :
    ((a * x ^ 2 + b * x + c) - (a * y ^ 2 + b * y + c)) / (x - y) = a * (x + y) + b := by
  rw [div_eq_iff (sub_ne_zero.mpr h)]; ring

/-- Divided differences recover an exact quadratic from three distinct nodes. -/
theorem coef_quadratic (a b c : ℝ) {k₁ k₂ k₃ : ℝ} (h12 : k₁ ≠ k₂) (h13 : k₁ ≠ k₃)
    (h23 : k₂ ≠ k₃) :
    let q := fun k => a * k ^ 2 + b * k + c
    coefA k₁ k₂ k₃ (q k₁) (q k₂) (q k₃) = a ∧ coefB k₁ k₂ k₃ (q k₁) (q k₂) (q k₃) = b ∧
      coefC k₁ k₂ k₃ (q k₁) (q k₂) (q k₃) = c := by
  intro q
  have hA : coefA k₁ k₂ k₃ (q k₁) (q k₂) (q k₃) = a := by
    unfold coefA
    rw [slope_quadratic a b c h23.symm, slope_quadratic a b c h12.symm,
      div_eq_iff (sub_ne_zero.mpr h13.symm)]
    ring
  have hB : coefB k₁ k₂ k₃ (q k₁) (q k₂) (q k₃) = b := by
    unfold coefB; rw [hA, slope_quadratic a b c h12.symm]; ring
  refine ⟨hA, hB, ?_⟩
  unfold coefC; rw [hA, hB]; ring

/-- `1 / lorentz` is the quadratic `A⁻¹ k² - 2ωA⁻¹ k + (ω² + Γ²/4) A⁻¹`. -/
theorem inv_lorentz (A ω Γ k : ℝ) :
    (lorentz A ω Γ k)⁻¹ = A⁻¹ * k ^ 2 + (-2 * ω * A⁻¹) * k + (ω ^ 2 + Γ ^ 2 / 4) * A⁻¹ := by
  rw [lorentz, inv_div]; ring

/-- Recovered curvature `a`, from intensity samples `y`. -/
def recA (k₁ k₂ k₃ y₁ y₂ y₃ : ℝ) : ℝ := coefA k₁ k₂ k₃ y₁⁻¹ y₂⁻¹ y₃⁻¹

/-- Recovered linear coefficient `b`. -/
def recB (k₁ k₂ k₃ y₁ y₂ y₃ : ℝ) : ℝ := coefB k₁ k₂ k₃ y₁⁻¹ y₂⁻¹ y₃⁻¹

/-- Recovered constant coefficient `c`. -/
def recC (k₁ k₂ k₃ y₁ y₂ y₃ : ℝ) : ℝ := coefC k₁ k₂ k₃ y₁⁻¹ y₂⁻¹ y₃⁻¹

/-- Recovered resonance position `ω = -b / (2a)`. -/
def recOmega (k₁ k₂ k₃ y₁ y₂ y₃ : ℝ) : ℝ :=
  -recB k₁ k₂ k₃ y₁ y₂ y₃ / (2 * recA k₁ k₂ k₃ y₁ y₂ y₃)

/-- Recovered width `Γ = √(4ac - b²) / a`. -/
def recGamma (k₁ k₂ k₃ y₁ y₂ y₃ : ℝ) : ℝ :=
  √(4 * recA k₁ k₂ k₃ y₁ y₂ y₃ * recC k₁ k₂ k₃ y₁ y₂ y₃ - recB k₁ k₂ k₃ y₁ y₂ y₃ ^ 2) /
    recA k₁ k₂ k₃ y₁ y₂ y₃

/-- Recovered amplitude `A = 1 / a`. -/
def recAmp (k₁ k₂ k₃ y₁ y₂ y₃ : ℝ) : ℝ := (recA k₁ k₂ k₃ y₁ y₂ y₃)⁻¹

theorem recCoefs_exact (A ω Γ : ℝ) {k₁ k₂ k₃ : ℝ} (h12 : k₁ ≠ k₂) (h13 : k₁ ≠ k₃)
    (h23 : k₂ ≠ k₃) :
    let y := lorentz A ω Γ
    recA k₁ k₂ k₃ (y k₁) (y k₂) (y k₃) = A⁻¹ ∧
      recB k₁ k₂ k₃ (y k₁) (y k₂) (y k₃) = -2 * ω * A⁻¹ ∧
      recC k₁ k₂ k₃ (y k₁) (y k₂) (y k₃) = (ω ^ 2 + Γ ^ 2 / 4) * A⁻¹ := by
  intro y
  have hq : ∀ k, (y k)⁻¹ = A⁻¹ * k ^ 2 + (-2 * ω * A⁻¹) * k + (ω ^ 2 + Γ ^ 2 / 4) * A⁻¹ :=
    inv_lorentz A ω Γ
  simp only [recA, recB, recC, hq]
  exact coef_quadratic _ _ _ h12 h13 h23

/-- **Exact recovery.** Three distinct real samples of a Breit–Wigner Lorentzian determine its
centre, width and amplitude in closed form. -/
theorem recover_exact {A Γ : ℝ} (hA : 0 < A) (hΓ : 0 < Γ) (ω : ℝ) {k₁ k₂ k₃ : ℝ}
    (h12 : k₁ ≠ k₂) (h13 : k₁ ≠ k₃) (h23 : k₂ ≠ k₃) :
    let y := lorentz A ω Γ
    recOmega k₁ k₂ k₃ (y k₁) (y k₂) (y k₃) = ω ∧ recGamma k₁ k₂ k₃ (y k₁) (y k₂) (y k₃) = Γ ∧
      recAmp k₁ k₂ k₃ (y k₁) (y k₂) (y k₃) = A := by
  intro y
  obtain ⟨ha, hb, hc⟩ := recCoefs_exact A ω Γ h12 h13 h23
  have hA0 : A ≠ 0 := hA.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [recOmega, ha, hb]; field_simp
  · rw [recGamma, ha, hb, hc]
    have hd : 4 * A⁻¹ * ((ω ^ 2 + Γ ^ 2 / 4) * A⁻¹) - (-2 * ω * A⁻¹) ^ 2 = (Γ * A⁻¹) ^ 2 := by
      ring
    rw [hd, Real.sqrt_sq (by positivity)]
    field_simp
  · rw [recAmp, ha, inv_inv]

/-- **Uniqueness.** Two resonances whose line shapes agree at three distinct wavenumbers have the
same centre, width and amplitude. -/
theorem params_unique_of_three {A A' Γ Γ' : ℝ} (hA : 0 < A) (hA' : 0 < A') (hΓ : 0 < Γ)
    (hΓ' : 0 < Γ') (ω ω' : ℝ) {k₁ k₂ k₃ : ℝ} (h12 : k₁ ≠ k₂) (h13 : k₁ ≠ k₃) (h23 : k₂ ≠ k₃)
    (e₁ : lorentz A ω Γ k₁ = lorentz A' ω' Γ' k₁) (e₂ : lorentz A ω Γ k₂ = lorentz A' ω' Γ' k₂)
    (e₃ : lorentz A ω Γ k₃ = lorentz A' ω' Γ' k₃) : ω = ω' ∧ Γ = Γ' ∧ A = A' := by
  obtain ⟨o, g, a⟩ := recover_exact hA hΓ ω h12 h13 h23
  obtain ⟨o', g', a'⟩ := recover_exact hA' hΓ' ω' h12 h13 h23
  simp only [e₁, e₂, e₃] at o g a
  exact ⟨o.symm.trans o', g.symm.trans g', a.symm.trans a'⟩

/-- **Two samples are not enough.** For any two wavenumbers there are two different positive-width
resonances (same centre, widths `2` and `4`) whose line shapes agree at both. -/
theorem two_samples_not_enough (k₁ k₂ : ℝ) :
    let m := (k₁ + k₂) / 2
    let h := ((k₂ - k₁) / 2) ^ 2
    lorentz (h + 1) m 2 k₁ = lorentz (h + 4) m 4 k₁ ∧
      lorentz (h + 1) m 2 k₂ = lorentz (h + 4) m 4 k₂ ∧ (h + 1, (2 : ℝ)) ≠ (h + 4, 4) := by
  intro m h
  have hh : 0 ≤ h := sq_nonneg _
  have s₁ : (k₁ - m) ^ 2 = h := by simp only [m, h]; ring
  have s₂ : (k₂ - m) ^ 2 = h := by simp only [m, h]; ring
  refine ⟨?_, ?_, ?_⟩
  · unfold lorentz; rw [s₁]; field_simp; ring
  · unfold lorentz; rw [s₂]; field_simp; ring
  · intro e; have := congrArg Prod.snd e; norm_num at this

/-- Pole from two complex amplitude samples `T(kᵢ) = r / (kᵢ - p)`. -/
def poleOfTwo (k₁ k₂ T₁ T₂ : ℂ) : ℂ := (T₁ * k₁ - T₂ * k₂) / (T₁ - T₂)

/-- Residue from two complex amplitude samples. -/
def residueOfTwo (k₁ k₂ T₁ T₂ : ℂ) : ℂ := T₁ * (k₁ - poleOfTwo k₁ k₂ T₁ T₂)

theorem poleOfTwo_eq {p r k₁ k₂ : ℂ} (hr : r ≠ 0) (h12 : k₁ ≠ k₂) (h1 : k₁ - p ≠ 0)
    (h2 : k₂ - p ≠ 0) : poleOfTwo k₁ k₂ (r / (k₁ - p)) (r / (k₂ - p)) = p := by
  unfold poleOfTwo
  have hT : r / (k₁ - p) - r / (k₂ - p) ≠ 0 := by
    rw [div_sub_div _ _ h1 h2]
    refine div_ne_zero ?_ (mul_ne_zero h1 h2)
    rw [show r * (k₂ - p) - (k₁ - p) * r = r * (k₂ - k₁) by ring]
    exact mul_ne_zero hr (sub_ne_zero.mpr h12.symm)
  rw [div_eq_iff hT]
  field_simp
  ring

theorem residueOfTwo_eq {p r k₁ k₂ : ℂ} (hr : r ≠ 0) (h12 : k₁ ≠ k₂) (h1 : k₁ - p ≠ 0)
    (h2 : k₂ - p ≠ 0) : residueOfTwo k₁ k₂ (r / (k₁ - p)) (r / (k₂ - p)) = r := by
  rw [residueOfTwo, poleOfTwo_eq hr h12 h1 h2, div_mul_cancel₀ _ h1]

/-- **Pole tomography from complex data.** Two real-wavenumber samples of the amplitude `T`
recover the resonance position and width exactly. -/
theorem pole_recovered_from_tAmp {Γ : ℝ} (hΓ : Γ ≠ 0) (ω : ℝ) {k₁ k₂ : ℝ} (h12 : k₁ ≠ k₂) :
    let p := poleOfTwo k₁ k₂ (tAmp ω Γ k₁) (tAmp ω Γ k₂)
    p.re = ω ∧ -2 * p.im = Γ := by
  intro p
  have hp : p = pole ω Γ := by
    simp only [p]
    rw [tAmp_eq (sub_pole_ne_zero hΓ k₁), tAmp_eq (sub_pole_ne_zero hΓ k₂)]
    exact poleOfTwo_eq (by simpa using hΓ) (by exact_mod_cast h12) (sub_pole_ne_zero hΓ k₁)
      (sub_pole_ne_zero hΓ k₂)
  rw [hp, pole_re, pole_im]
  exact ⟨rfl, by ring⟩

/-- Reduced cross-section data `k² σ_l / (4π(2l+1))`. -/
def reducedCross (l : ℕ) (ω Γ k : ℝ) : ℝ :=
  k ^ 2 * crossSection l ω Γ k / (4 * Real.pi * (2 * l + 1))

theorem reducedCross_eq {Γ : ℝ} (hΓ : Γ ≠ 0) (l : ℕ) (ω : ℝ) {k : ℝ} (hk : k ≠ 0) :
    reducedCross l ω Γ k = lorentz (Γ ^ 2 / 4) ω Γ k := by
  have hl : (4 * Real.pi * (2 * (l : ℝ) + 1)) ≠ 0 := by positivity
  rw [reducedCross, crossSection, normSq_tAmp hΓ]
  field_simp

/-- **Cross-section tomography.** Three nonzero distinct real wavenumbers of 3D partial-wave
cross-section data recover the resonance position and width. -/
theorem crossSection_recover {Γ : ℝ} (hΓ : 0 < Γ) (l : ℕ) (ω : ℝ) {k₁ k₂ k₃ : ℝ}
    (h1 : k₁ ≠ 0) (h2 : k₂ ≠ 0) (h3 : k₃ ≠ 0) (h12 : k₁ ≠ k₂) (h13 : k₁ ≠ k₃)
    (h23 : k₂ ≠ k₃) :
    let y := reducedCross l ω Γ
    recOmega k₁ k₂ k₃ (y k₁) (y k₂) (y k₃) = ω ∧ recGamma k₁ k₂ k₃ (y k₁) (y k₂) (y k₃) = Γ := by
  intro y
  simp only [y, reducedCross_eq hΓ.ne' l ω h1, reducedCross_eq hΓ.ne' l ω h2,
    reducedCross_eq hΓ.ne' l ω h3]
  obtain ⟨o, g, -⟩ := recover_exact (A := Γ ^ 2 / 4) (by positivity) hΓ ω h12 h13 h23
  exact ⟨o, g⟩

/-! ### Perturbation stability -/

/-- The full intensity-to-parameter recovery map for fixed sample wavenumbers. -/
def recovery (k₁ k₂ k₃ : ℝ) (y : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (recOmega k₁ k₂ k₃ y.1 y.2.1 y.2.2, recGamma k₁ k₂ k₃ y.1 y.2.1 y.2.2,
    recAmp k₁ k₂ k₃ y.1 y.2.1 y.2.2)

theorem continuous_coefA (k₁ k₂ k₃ : ℝ) :
    Continuous fun z : ℝ × ℝ × ℝ => coefA k₁ k₂ k₃ z.1 z.2.1 z.2.2 := by
  unfold coefA; fun_prop

theorem continuous_coefB (k₁ k₂ k₃ : ℝ) :
    Continuous fun z : ℝ × ℝ × ℝ => coefB k₁ k₂ k₃ z.1 z.2.1 z.2.2 := by
  unfold coefB coefA; fun_prop

theorem continuous_coefC (k₁ k₂ k₃ : ℝ) :
    Continuous fun z : ℝ × ℝ × ℝ => coefC k₁ k₂ k₃ z.1 z.2.1 z.2.2 := by
  unfold coefC coefB coefA; fun_prop

theorem continuousAt_inv3 {y : ℝ × ℝ × ℝ} (h1 : y.1 ≠ 0) (h2 : y.2.1 ≠ 0) (h3 : y.2.2 ≠ 0) :
    ContinuousAt (fun y : ℝ × ℝ × ℝ => (y.1⁻¹, y.2.1⁻¹, y.2.2⁻¹)) y := by
  refine ContinuousAt.prodMk (continuousAt_fst.inv₀ h1) (ContinuousAt.prodMk ?_ ?_)
  · exact (continuousAt_fst.comp continuousAt_snd).inv₀ h2
  · exact (continuousAt_snd.comp continuousAt_snd).inv₀ h3

/-- The recovery map is continuous at exact Breit–Wigner data. -/
theorem continuousAt_recovery {A Γ : ℝ} (hA : 0 < A) (hΓ : 0 < Γ) (ω : ℝ) {k₁ k₂ k₃ : ℝ}
    (h12 : k₁ ≠ k₂) (h13 : k₁ ≠ k₃) (h23 : k₂ ≠ k₃) :
    ContinuousAt (recovery k₁ k₂ k₃)
      (lorentz A ω Γ k₁, lorentz A ω Γ k₂, lorentz A ω Γ k₃) := by
  set y₀ := (lorentz A ω Γ k₁, lorentz A ω Γ k₂, lorentz A ω Γ k₃)
  have hinv := continuousAt_inv3 (y := y₀) (lorentz_pos hA hΓ.ne' ω k₁).ne'
    (lorentz_pos hA hΓ.ne' ω k₂).ne' (lorentz_pos hA hΓ.ne' ω k₃).ne'
  have ca : ContinuousAt (fun y : ℝ × ℝ × ℝ => recA k₁ k₂ k₃ y.1 y.2.1 y.2.2) y₀ :=
    (continuous_coefA k₁ k₂ k₃).continuousAt.comp hinv
  have cb : ContinuousAt (fun y : ℝ × ℝ × ℝ => recB k₁ k₂ k₃ y.1 y.2.1 y.2.2) y₀ :=
    (continuous_coefB k₁ k₂ k₃).continuousAt.comp hinv
  have cc : ContinuousAt (fun y : ℝ × ℝ × ℝ => recC k₁ k₂ k₃ y.1 y.2.1 y.2.2) y₀ :=
    (continuous_coefC k₁ k₂ k₃).continuousAt.comp hinv
  have ha0 : recA k₁ k₂ k₃ y₀.1 y₀.2.1 y₀.2.2 ≠ 0 := by
    rw [(recCoefs_exact A ω Γ h12 h13 h23).1]; exact inv_ne_zero hA.ne'
  refine ContinuousAt.prodMk ?_ (ContinuousAt.prodMk ?_ ?_)
  · exact cb.neg.div (continuousAt_const.mul ca) (mul_ne_zero two_ne_zero ha0)
  · exact (Real.continuous_sqrt.continuousAt.comp
      ((continuousAt_const.mul ca).mul cc |>.sub (cb.pow 2))).div ca ha0
  · exact ca.inv₀ ha0

/-- **Perturbation stability.** Noisy intensity samples within `δ` of exact Breit–Wigner data give
recovered centre, width and amplitude within `ε`. -/
theorem recovery_stable {A Γ : ℝ} (hA : 0 < A) (hΓ : 0 < Γ) (ω : ℝ) {k₁ k₂ k₃ : ℝ}
    (h12 : k₁ ≠ k₂) (h13 : k₁ ≠ k₃) (h23 : k₂ ≠ k₃) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y₁ y₂ y₃ : ℝ, |y₁ - lorentz A ω Γ k₁| < δ → |y₂ - lorentz A ω Γ k₂| < δ →
      |y₃ - lorentz A ω Γ k₃| < δ →
      |recOmega k₁ k₂ k₃ y₁ y₂ y₃ - ω| < ε ∧ |recGamma k₁ k₂ k₃ y₁ y₂ y₃ - Γ| < ε ∧
        |recAmp k₁ k₂ k₃ y₁ y₂ y₃ - A| < ε := by
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousAt_iff.mp (continuousAt_recovery hA hΓ ω h12 h13 h23) ε hε
  refine ⟨δ, hδ, fun y₁ y₂ y₃ e₁ e₂ e₃ => ?_⟩
  have hd := hball (x := (y₁, y₂, y₃)) (by
    simp only [Prod.dist_eq, Real.dist_eq]
    exact max_lt e₁ (max_lt e₂ e₃))
  obtain ⟨o, g, a⟩ := recover_exact hA hΓ ω h12 h13 h23
  simp only [recovery, Prod.dist_eq, Real.dist_eq, o, g, a, max_lt_iff] at hd
  exact ⟨hd.1, hd.2.1, hd.2.2⟩

/-- Explicit reciprocal-sample bound: `|1/y' - 1/y| ≤ 2δ / y²` when `|y' - y| ≤ δ ≤ y / 2`. -/
theorem abs_inv_sub_inv_le {y y' δ : ℝ} (hy : 0 < y) (hδ : δ ≤ y / 2) (h : |y' - y| ≤ δ) :
    |y'⁻¹ - y⁻¹| ≤ 2 * δ / y ^ 2 := by
  have hy' : y / 2 ≤ y' := by
    have := neg_abs_le (y' - y); linarith
  have hy'0 : 0 < y' := by linarith
  rw [inv_sub_inv hy'0.ne' hy.ne', abs_div, abs_sub_comm, abs_of_pos (mul_pos hy'0 hy)]
  rw [div_le_div_iff₀ (mul_pos hy'0 hy) (by positivity)]
  have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) h
  have hm : 0 ≤ y' - y / 2 := by linarith
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg y), mul_nonneg (mul_nonneg hδ0 hm) hy.le]

/-- The curvature coefficient as an explicit linear form in the reciprocal samples. -/
theorem coefA_eq_weights {k₁ k₂ k₃ : ℝ} (h12 : k₁ ≠ k₂) (h13 : k₁ ≠ k₃) (h23 : k₂ ≠ k₃)
    (z₁ z₂ z₃ : ℝ) :
    coefA k₁ k₂ k₃ z₁ z₂ z₃ = z₁ / ((k₁ - k₂) * (k₁ - k₃)) + z₂ / ((k₂ - k₁) * (k₂ - k₃)) +
      z₃ / ((k₃ - k₁) * (k₃ - k₂)) := by
  have a := sub_ne_zero.mpr h12; have b := sub_ne_zero.mpr h13; have c := sub_ne_zero.mpr h23
  have a' := sub_ne_zero.mpr h12.symm; have b' := sub_ne_zero.mpr h13.symm
  have c' := sub_ne_zero.mpr h23.symm
  unfold coefA
  field_simp
  ring

/-- **Explicit Lipschitz bound** for the curvature: if the reciprocal samples move by at most `η`,
then `a` moves by at most `W η` with `W` the sum of the Lagrange weights. -/
theorem abs_coefA_sub_le {k₁ k₂ k₃ : ℝ} (h12 : k₁ ≠ k₂) (h13 : k₁ ≠ k₃) (h23 : k₂ ≠ k₃)
    {z₁ z₂ z₃ z₁' z₂' z₃' η : ℝ} (e₁ : |z₁' - z₁| ≤ η) (e₂ : |z₂' - z₂| ≤ η)
    (e₃ : |z₃' - z₃| ≤ η) :
    |coefA k₁ k₂ k₃ z₁' z₂' z₃' - coefA k₁ k₂ k₃ z₁ z₂ z₃| ≤
      (1 / |(k₁ - k₂) * (k₁ - k₃)| + 1 / |(k₂ - k₁) * (k₂ - k₃)| +
        1 / |(k₃ - k₁) * (k₃ - k₂)|) * η := by
  rw [coefA_eq_weights h12 h13 h23, coefA_eq_weights h12 h13 h23]
  have key : z₁' / ((k₁ - k₂) * (k₁ - k₃)) + z₂' / ((k₂ - k₁) * (k₂ - k₃)) +
      z₃' / ((k₃ - k₁) * (k₃ - k₂)) -
      (z₁ / ((k₁ - k₂) * (k₁ - k₃)) + z₂ / ((k₂ - k₁) * (k₂ - k₃)) +
        z₃ / ((k₃ - k₁) * (k₃ - k₂))) =
      (z₁' - z₁) / ((k₁ - k₂) * (k₁ - k₃)) + (z₂' - z₂) / ((k₂ - k₁) * (k₂ - k₃)) +
        (z₃' - z₃) / ((k₃ - k₁) * (k₃ - k₂)) := by ring
  rw [key]
  have t : ∀ (e d : ℝ), |e| ≤ η → |e / d| ≤ 1 / |d| * η := by
    intro e d he
    rw [abs_div, div_eq_mul_inv, one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left he (inv_nonneg.mpr (abs_nonneg d))
  calc _ ≤ |(z₁' - z₁) / ((k₁ - k₂) * (k₁ - k₃)) + (z₂' - z₂) / ((k₂ - k₁) * (k₂ - k₃))| +
        |(z₃' - z₃) / ((k₃ - k₁) * (k₃ - k₂))| := abs_add_le _ _
    _ ≤ |(z₁' - z₁) / ((k₁ - k₂) * (k₁ - k₃))| + |(z₂' - z₂) / ((k₂ - k₁) * (k₂ - k₃))| +
        |(z₃' - z₃) / ((k₃ - k₁) * (k₃ - k₂))| := by gcongr; exact abs_add_le _ _
    _ ≤ _ := by
        have := t _ ((k₁ - k₂) * (k₁ - k₃)) e₁
        have := t _ ((k₂ - k₁) * (k₂ - k₃)) e₂
        have := t _ ((k₃ - k₁) * (k₃ - k₂)) e₃
        linarith

end MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D

end
