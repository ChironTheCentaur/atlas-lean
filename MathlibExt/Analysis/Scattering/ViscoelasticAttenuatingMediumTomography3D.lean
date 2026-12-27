/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Viscoelastic Attenuating-Medium Tomography in 3D

Track M, rung M5. A homogeneous linear viscoelastic (isotropic) medium at angular frequency
`ω > 0` has density `ρ > 0` and complex Lamé moduli `λ = λ(ω)`, `μ = μ(ω)`.

## Sign convention (pinned)

Time factor `e^{-iωt}`; a plane wave is `a e^{i k ⟨θ, x⟩}`. A modulus `M` is *passive* (lossy)
iff `Im M < 0`; the wavenumber is the principal root
`k = ω (ρ / M)^{1/2}` (`wavenumber`), so `k² = ρω²/M` and `Re k > 0`. With this convention
`Im k > 0 ↔ Im M < 0` (`wavenumber_im_pos_iff`): passivity is exactly attenuation along `θ`.
`wavenumber_conj` records that the opposite convention `e^{+iωt}` (modulus `conj M`) gives
`conj k`, i.e. `Im k < 0`.

## Main results

* `wavenumber_sq`, `wavenumber_re_pos`, `eq_wavenumber_of_sq`: `k` is the unique square root of
  `ρω²/M` with positive real part; `wavenumber_im_eq_zero`: lossless limit is real.
* `invQ_eq_invQOfWavenumber`: the exact identity `Q⁻¹ = -Im M / Re M = 2 Re k Im k / (Re²k − Im²k)`.
* `navier_planeWave`, `navierSymbol_split`, `navier_planeWave_eq_zero_iff`: the 3D frequency-domain
  Navier operator `μ Δu + (λ+μ) ∇(∇·u) + ρω² u` (coordinate derivatives along lines) acts on plane
  waves by its symbol, which splits as `(ρω² − μk²) a_⊥ + (ρω² − (λ+2μ)k²)(θ·a) θ`; a plane wave
  solves the equation iff it is a P-wave or an S-wave (scalar P/S reduction).
* `navier_pWave`, `navier_sWave`, `tendsto_norm_phase`: the P/S waves with `k_P`, `k_S` solve it
  and decay like `e^{-Im k · s}` along `θ`.
* `lame_recovery`, `lame_unique`, `invQ_recovery`: simultaneous stiffness + attenuation recovery
  `μ = ρω²/k_S²`, `λ = ρω²/k_P² − 2ρω²/k_S²`, both `Q⁻¹` from `(k_P, k_S)` at one frequency.
* `kelvinVoigt_recovery`: for Kelvin–Voigt moduli `M₀ − iωη` all four real constants
  (two stiffnesses, two viscosities) are read off one frequency.
* `density_not_identifiable`: without a density datum `(ρ,λ,μ)` and `(2ρ,2λ,2μ)` give identical
  wavenumbers; `density_recovery`: the plane-wave impedance `Z = Mk/ω` restores `ρ = Zk/ω`.
* `norm_modulusOf_sub_le`, `norm_recoverLam_sub_le`: Lipschitz stability of the recovery.
* `viscoelastic_tomography`: capstone for a passive Lamé pair; `field_recovery`: pointwise
  recovery of heterogeneous fields from local wavenumber data.

## Scope (honest)

Homogeneous medium / local wavenumber data only. Not attacked: ray (travel-time / `t*`) or Born
tomography of heterogeneous media, the elastic Green tensor, causality (Kramers–Kronig) of
`λ(ω)`, `μ(ω)`, and mode conversion at interfaces.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D

open Complex
open scoped ComplexConjugate

/-- Complex wavenumber of a mode with modulus `M`, principal branch: `k = ω (ρ / M)^{1/2}`. -/
def wavenumber (ρ ω : ℝ) (M : ℂ) : ℂ := (ω : ℂ) * ((ρ : ℂ) / M) ^ (1 / 2 : ℂ)

/-- Principal square root squares back: `(z^{1/2})² = z`. -/
theorem sq_cpow_half {z : ℂ} (hz : z ≠ 0) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  rw [sq, ← cpow_add _ _ hz]; norm_num

/-- Real part of the principal square root in polar form. -/
theorem re_cpow_half {z : ℂ} (hz : z ≠ 0) :
    (z ^ (1 / 2 : ℂ)).re = Real.exp ((log z).re / 2) * Real.cos (arg z / 2) := by
  rw [cpow_def_of_ne_zero hz, exp_re]
  congr 2 <;> simp [log_im] <;> ring

/-- Imaginary part of the principal square root in polar form. -/
theorem im_cpow_half {z : ℂ} (hz : z ≠ 0) :
    (z ^ (1 / 2 : ℂ)).im = Real.exp ((log z).re / 2) * Real.sin (arg z / 2) := by
  rw [cpow_def_of_ne_zero hz, exp_im]
  congr 2 <;> simp [log_im] <;> ring

/-- Off the closed negative real axis the principal root has positive real part. -/
theorem re_cpow_half_pos {z : ℂ} (hz : 0 < z.re ∨ z.im ≠ 0) : 0 < (z ^ (1 / 2 : ℂ)).re := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  rw [re_cpow_half hz0]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
  · linarith [neg_pi_lt_arg z]
  · have : arg z < Real.pi := arg_lt_pi_iff.2 (hz.imp le_of_lt id)
    linarith

/-- Off the closed negative real axis, `Im z^{1/2} > 0 ↔ Im z > 0`. -/
theorem im_cpow_half_pos_iff {z : ℂ} (hz : 0 < z.re ∨ z.im ≠ 0) :
    0 < (z ^ (1 / 2 : ℂ)).im ↔ 0 < z.im := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hlt : arg z < Real.pi := arg_lt_pi_iff.2 (hz.imp le_of_lt id)
  have hgt := neg_pi_lt_arg z
  rw [im_cpow_half hz0, mul_pos_iff_of_pos_left (Real.exp_pos _)]
  constructor
  · intro h
    by_contra hc
    have harg : arg z ≤ 0 := by
      rcases (not_lt.1 hc).lt_or_eq with him | him
      · exact (arg_neg_iff.2 him).le
      · have hre : 0 ≤ z.re := hz.elim le_of_lt (fun h' => absurd him h')
        exact (arg_eq_zero_iff.2 ⟨hre, him⟩).le
    linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith : arg z / 2 ≤ 0)
      (by linarith : -Real.pi ≤ arg z / 2)]
  · intro h
    have h1 : 0 < arg z := by
      rcases (arg_nonneg_iff.2 h.le).lt_or_eq with h2 | h2
      · exact h2
      · exact absurd (arg_eq_zero_iff.1 h2.symm).2 h.ne'
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)


/-- The square of the wavenumber: `k² = ρ ω² / M`. -/
theorem wavenumber_sq {ρ ω : ℝ} {M : ℂ} (hρ : ρ ≠ 0) (hM : M ≠ 0) :
    wavenumber ρ ω M ^ 2 = (ρ : ℂ) * (ω : ℂ) ^ 2 / M := by
  unfold wavenumber
  rw [mul_pow, sq_cpow_half (div_ne_zero (ofReal_ne_zero.2 hρ) hM)]; ring

/-- `Im (ρ / M) = -ρ Im M / |M|²`. -/
theorem im_ofReal_div {ρ : ℝ} {M : ℂ} : ((ρ : ℂ) / M).im = -ρ * M.im / normSq M := by
  simp [div_im]; ring

/-- `Re (ρ / M) = ρ Re M / |M|²`. -/
theorem re_ofReal_div {ρ : ℝ} {M : ℂ} : ((ρ : ℂ) / M).re = ρ * M.re / normSq M := by
  simp [div_re]

/-- `ρ / M` stays off the closed negative real axis when `M` does. -/
theorem ratio_admissible {ρ : ℝ} {M : ℂ} (hρ : 0 < ρ) (hM : 0 < M.re ∨ M.im ≠ 0) :
    0 < ((ρ : ℂ) / M).re ∨ ((ρ : ℂ) / M).im ≠ 0 := by
  have hM0 : M ≠ 0 := by rintro rfl; simp at hM
  have hn : 0 < normSq M := normSq_pos.2 hM0
  rcases hM with h | h
  · left; rw [re_ofReal_div]; positivity
  · right; rw [im_ofReal_div]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.2 hρ.ne') h) hn.ne'

/-- Positive phase: `0 < Re k`, for any modulus off the closed negative real axis. -/
theorem wavenumber_re_pos {ρ ω : ℝ} {M : ℂ} (hρ : 0 < ρ) (hω : 0 < ω)
    (hM : 0 < M.re ∨ M.im ≠ 0) : 0 < (wavenumber ρ ω M).re := by
  unfold wavenumber
  rw [re_ofReal_mul]
  exact mul_pos hω (re_cpow_half_pos (ratio_admissible hρ hM))

/-- **Passivity ⇔ attenuation**, `e^{-iωt}` convention: `Im k > 0 ↔ Im M < 0`. -/
theorem wavenumber_im_pos_iff {ρ ω : ℝ} {M : ℂ} (hρ : 0 < ρ) (hω : 0 < ω)
    (hM : 0 < M.re ∨ M.im ≠ 0) : 0 < (wavenumber ρ ω M).im ↔ M.im < 0 := by
  have hM0 : M ≠ 0 := by rintro rfl; simp at hM
  have hn : 0 < normSq M := normSq_pos.2 hM0
  unfold wavenumber
  rw [im_ofReal_mul, mul_pos_iff_of_pos_left hω, im_cpow_half_pos_iff (ratio_admissible hρ hM),
    im_ofReal_div, div_pos_iff_of_pos_right hn]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- Lossless limit: a real positive modulus gives a real positive wavenumber. -/
theorem wavenumber_im_eq_zero {ρ ω : ℝ} {M : ℂ} (hρ : 0 < ρ) (hM : 0 < M.re) (hMi : M.im = 0) :
    (wavenumber ρ ω M).im = 0 := by
  have hM0 : M ≠ 0 := by rintro rfl; simp at hM
  have hz : ((ρ : ℂ) / M) ≠ 0 := div_ne_zero (ofReal_ne_zero.2 hρ.ne') hM0
  have harg : arg ((ρ : ℂ) / M) = 0 := by
    rw [arg_eq_zero_iff, re_ofReal_div, im_ofReal_div, hMi]
    exact ⟨div_nonneg (mul_nonneg hρ.le hM.le) (normSq_nonneg _), by simp⟩
  unfold wavenumber
  rw [im_ofReal_mul, im_cpow_half hz, harg]; simp

/-- Uniqueness of the root with positive real part. -/
theorem eq_of_sq_eq_of_re_pos {z w : ℂ} (h : z ^ 2 = w ^ 2) (hz : 0 < z.re) (hw : 0 < w.re) :
    z = w := by
  have : (z - w) * (z + w) = 0 := by ring_nf; rw [h]; ring
  rcases mul_eq_zero.1 this with h1 | h1
  · exact sub_eq_zero.1 h1
  · have := congrArg re h1; simp at this; linarith

/-- The wavenumber is the unique square root of `ρω²/M` with positive real part. -/
theorem eq_wavenumber_of_sq {ρ ω : ℝ} {M z : ℂ} (hρ : 0 < ρ) (hω : 0 < ω)
    (hM : 0 < M.re ∨ M.im ≠ 0) (hz : z ^ 2 = (ρ : ℂ) * (ω : ℂ) ^ 2 / M) (hzr : 0 < z.re) :
    z = wavenumber ρ ω M := by
  have hM0 : M ≠ 0 := by rintro rfl; simp at hM
  exact eq_of_sq_eq_of_re_pos (by rw [hz, wavenumber_sq hρ.ne' hM0]) hzr
    (wavenumber_re_pos hρ hω hM)

/-- Sign-convention pin: the `e^{+iωt}` convention (modulus `conj M`) gives `conj k`. -/
theorem wavenumber_conj {ρ ω : ℝ} {M : ℂ} (hρ : 0 < ρ) (hω : 0 < ω)
    (hM : 0 < M.re ∨ M.im ≠ 0) : wavenumber ρ ω (conj M) = conj (wavenumber ρ ω M) := by
  have hM0 : M ≠ 0 := by rintro rfl; simp at hM
  have hc : 0 < (conj M).re ∨ (conj M).im ≠ 0 := by simpa using hM
  symm
  refine eq_wavenumber_of_sq hρ hω hc ?_ (by simpa using wavenumber_re_pos hρ hω hM)
  rw [← map_pow, wavenumber_sq hρ.ne' hM0]; simp


/-- Inverse quality factor of a complex modulus, `Q⁻¹ = -Im M / Re M`. -/
def invQ (M : ℂ) : ℝ := -M.im / M.re

/-- Inverse quality factor read off a complex wavenumber, `2 Re k Im k / (Re² k - Im² k)`. -/
def invQOfWavenumber (k : ℂ) : ℝ := 2 * k.re * k.im / (k.re ^ 2 - k.im ^ 2)

/-- **Exact Q identity**: `Q⁻¹(M) = 2 Re k Im k / (Re² k − Im² k)` (no low-loss approximation). -/
theorem invQ_eq_invQOfWavenumber {ρ ω : ℝ} {M : ℂ} (hρ : 0 < ρ) (hω : ω ≠ 0) (hM : M ≠ 0) :
    invQ M = invQOfWavenumber (wavenumber ρ ω M) := by
  have h := wavenumber_sq (ω := ω) hρ.ne' hM
  have hre := congrArg re h
  have him := congrArg im h
  set k := wavenumber ρ ω M
  have hn : normSq M ≠ 0 := (normSq_pos.2 hM).ne'
  have e1 : k.re ^ 2 - k.im ^ 2 = ρ * ω ^ 2 * M.re / normSq M := by
    have : (k ^ 2).re = k.re ^ 2 - k.im ^ 2 := by simp [sq]
    rw [← this, hre]; simp [div_re, sq]
  have e2 : 2 * k.re * k.im = -(ρ * ω ^ 2 * M.im) / normSq M := by
    have : (k ^ 2).im = 2 * k.re * k.im := by simp [sq]; ring
    rw [← this, him]; simp [div_im, sq]; ring
  unfold invQ invQOfWavenumber
  rw [e1, e2]
  have hc : ρ * ω ^ 2 ≠ 0 := by positivity
  rcases eq_or_ne M.re 0 with h0 | h0
  · simp [h0]
  · field_simp

/-- Lamé data: P-wave modulus `λ + 2μ`. -/
def pModulus (lam mu : ℂ) : ℂ := lam + 2 * mu

/-- Complex P-wavenumber. -/
def kP (ρ ω : ℝ) (lam mu : ℂ) : ℂ := wavenumber ρ ω (pModulus lam mu)

/-- Complex S-wavenumber. -/
def kS (ρ ω : ℝ) (mu : ℂ) : ℂ := wavenumber ρ ω mu

/-- Modulus from a wavenumber: `M = ρω²/k²`. -/
def modulusOf (ρ ω : ℝ) (k : ℂ) : ℂ := (ρ : ℂ) * (ω : ℂ) ^ 2 / k ^ 2

/-- Shear-modulus reconstruction from S data. -/
def recoverMu (ρ ω : ℝ) (kS : ℂ) : ℂ := modulusOf ρ ω kS

/-- First-Lamé reconstruction from P and S data. -/
def recoverLam (ρ ω : ℝ) (kP kS : ℂ) : ℂ := modulusOf ρ ω kP - 2 * modulusOf ρ ω kS

/-- The wavenumber of a nonzero modulus is nonzero. -/
theorem wavenumber_ne_zero {ρ ω : ℝ} {M : ℂ} (hρ : 0 < ρ) (hω : ω ≠ 0) (hM : M ≠ 0) :
    wavenumber ρ ω M ≠ 0 := by
  intro h
  have := wavenumber_sq (ω := ω) hρ.ne' hM
  rw [h] at this
  have h2 : (ρ : ℂ) * (ω : ℂ) ^ 2 / M ≠ 0 := by
    have : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
    have : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
    exact div_ne_zero (by positivity) hM
  exact h2 (by rw [← this]; ring)

/-- The modulus is recovered from its wavenumber: `ρω²/k² = M`. -/
theorem modulusOf_wavenumber {ρ ω : ℝ} {M : ℂ} (hρ : 0 < ρ) (hω : ω ≠ 0) (hM : M ≠ 0) :
    modulusOf ρ ω (wavenumber ρ ω M) = M := by
  unfold modulusOf
  rw [wavenumber_sq hρ.ne' hM]
  have : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  have : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
  field_simp

/-- **Simultaneous stiffness + attenuation recovery** of the complex Lamé pair from `(k_P, k_S)`
at one frequency with known density. -/
theorem lame_recovery {ρ ω : ℝ} {lam mu : ℂ} (hρ : 0 < ρ) (hω : ω ≠ 0) (hmu : mu ≠ 0)
    (hM : pModulus lam mu ≠ 0) :
    recoverMu ρ ω (kS ρ ω mu) = mu ∧ recoverLam ρ ω (kP ρ ω lam mu) (kS ρ ω mu) = lam := by
  refine ⟨modulusOf_wavenumber hρ hω hmu, ?_⟩
  unfold recoverLam kP kS
  rw [modulusOf_wavenumber hρ hω hM, modulusOf_wavenumber hρ hω hmu, pModulus]; ring

/-- Uniqueness: equal `(k_P, k_S)` at one frequency (known density) force equal Lamé pairs. -/
theorem lame_unique {ρ ω : ℝ} {lam mu lam' mu' : ℂ} (hρ : 0 < ρ) (hω : ω ≠ 0) (hmu : mu ≠ 0)
    (hmu' : mu' ≠ 0) (hM : pModulus lam mu ≠ 0) (hM' : pModulus lam' mu' ≠ 0)
    (hP : kP ρ ω lam mu = kP ρ ω lam' mu') (hS : kS ρ ω mu = kS ρ ω mu') :
    lam = lam' ∧ mu = mu' := by
  obtain ⟨h1, h2⟩ := lame_recovery hρ hω hmu hM
  obtain ⟨h1', h2'⟩ := lame_recovery hρ hω hmu' hM'
  rw [hS] at h1; rw [hP, hS] at h2
  exact ⟨h2.symm.trans h2', h1.symm.trans h1'⟩

/-- The `Q` factors of both wave types are read off the data. -/
theorem invQ_recovery {ρ ω : ℝ} {lam mu : ℂ} (hρ : 0 < ρ) (hω : ω ≠ 0) (hmu : mu ≠ 0)
    (hM : pModulus lam mu ≠ 0) :
    invQ (pModulus lam mu) = invQOfWavenumber (kP ρ ω lam mu) ∧
      invQ mu = invQOfWavenumber (kS ρ ω mu) :=
  ⟨invQ_eq_invQOfWavenumber hρ hω hM, invQ_eq_invQOfWavenumber hρ hω hmu⟩


/-- Kelvin–Voigt modulus `M(ω) = M₀ − iωη` (stiffness `M₀`, viscosity `η`), `e^{-iωt}`. -/
def kelvinVoigt (M₀ η ω : ℝ) : ℂ := (M₀ : ℂ) - I * (ω : ℂ) * η

/-- Real part of a Kelvin–Voigt modulus is the stiffness. -/
theorem kelvinVoigt_re (M₀ η ω : ℝ) : (kelvinVoigt M₀ η ω).re = M₀ := by simp [kelvinVoigt]

/-- Imaginary part of a Kelvin–Voigt modulus is `-ωη`. -/
theorem kelvinVoigt_im (M₀ η ω : ℝ) : (kelvinVoigt M₀ η ω).im = -(ω * η) := by
  simp [kelvinVoigt]

/-- Kelvin–Voigt passivity: for `ω > 0`, `Im M < 0 ↔ η > 0`. -/
theorem kelvinVoigt_im_neg_iff {M₀ η ω : ℝ} (hω : 0 < ω) : (kelvinVoigt M₀ η ω).im < 0 ↔ 0 < η := by
  rw [kelvinVoigt_im, neg_lt_zero]; exact mul_pos_iff_of_pos_left hω

/-- Kelvin–Voigt inverse quality factor `Q⁻¹ = ωη/M₀`. -/
theorem invQ_kelvinVoigt (M₀ η ω : ℝ) : invQ (kelvinVoigt M₀ η ω) = ω * η / M₀ := by
  simp [invQ, kelvinVoigt_re, kelvinVoigt_im]

/-- **Kelvin–Voigt stiffness + viscosity recovery from one frequency**: with
`λ = λ₀ − iωλ₁`, `μ = μ₀ − iωμ₁`, all four real constants are read off `(k_P, k_S)`. -/
theorem kelvinVoigt_recovery {ρ ω lam₀ lam₁ mu₀ mu₁ : ℝ} (hρ : 0 < ρ) (hω : ω ≠ 0)
    (hmu : kelvinVoigt mu₀ mu₁ ω ≠ 0)
    (hM : pModulus (kelvinVoigt lam₀ lam₁ ω) (kelvinVoigt mu₀ mu₁ ω) ≠ 0) :
    let kp := kP ρ ω (kelvinVoigt lam₀ lam₁ ω) (kelvinVoigt mu₀ mu₁ ω)
    let ks := kS ρ ω (kelvinVoigt mu₀ mu₁ ω)
    (recoverMu ρ ω ks).re = mu₀ ∧ -(recoverMu ρ ω ks).im / ω = mu₁ ∧
      (recoverLam ρ ω kp ks).re = lam₀ ∧ -(recoverLam ρ ω kp ks).im / ω = lam₁ := by
  obtain ⟨h1, h2⟩ := lame_recovery hρ hω hmu hM
  intro kp ks
  simp only [kp, ks, h1, h2, kelvinVoigt_re, kelvinVoigt_im]
  refine ⟨trivial, ?_, trivial, ?_⟩ <;> field_simp

/-- Density–modulus scaling: `(cρ, cM)` gives the same wavenumber as `(ρ, M)`. -/
theorem wavenumber_scale {ρ ω c : ℝ} {M : ℂ} (hc : c ≠ 0) :
    wavenumber (c * ρ) ω ((c : ℂ) * M) = wavenumber ρ ω M := by
  unfold wavenumber
  congr 2
  push_cast
  rw [mul_div_mul_left _ _ (ofReal_ne_zero.2 hc)]

/-- **Non-identifiability without density**: `(ρ, λ, μ)` and `(2ρ, 2λ, 2μ)` share `(k_P, k_S)`
at every frequency, so wavenumber data alone cannot fix the density. -/
theorem density_not_identifiable (ρ ω : ℝ) (lam mu : ℂ) :
    kP (2 * ρ) ω (2 * lam) (2 * mu) = kP ρ ω lam mu ∧ kS (2 * ρ) ω (2 * mu) = kS ρ ω mu := by
  constructor
  · unfold kP pModulus
    rw [← wavenumber_scale (c := 2) (by norm_num) (ρ := ρ)]; congr 1; push_cast; ring
  · unfold kS; exact_mod_cast wavenumber_scale (c := 2) (by norm_num)

/-- Plane-wave impedance `Z = M k / ω`. -/
def impedance (ω : ℝ) (M k : ℂ) : ℂ := M * k / ω

/-- `Z = ρ ω / k`. -/
theorem impedance_eq {ρ ω : ℝ} {M : ℂ} (hρ : 0 < ρ) (hω : ω ≠ 0) (hM : M ≠ 0) :
    impedance ω M (wavenumber ρ ω M) = (ρ : ℂ) * ω / wavenumber ρ ω M := by
  have hk := wavenumber_ne_zero hρ hω hM
  have h2 := wavenumber_sq (ω := ω) hρ.ne' hM
  unfold impedance
  have : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
  field_simp
  rw [h2]; field_simp

/-- **Density recovery from impedance**: `ρ = Z k / ω`; then `μ`, `λ` follow (`lame_recovery`). -/
theorem density_recovery {ρ ω : ℝ} {M : ℂ} (hρ : 0 < ρ) (hω : ω ≠ 0) (hM : M ≠ 0) :
    impedance ω M (wavenumber ρ ω M) * wavenumber ρ ω M / ω = ρ := by
  rw [impedance_eq hρ hω hM]
  have hk := wavenumber_ne_zero hρ hω hM
  have : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
  field_simp

/-- Exact error identity for the modulus map. -/
theorem modulusOf_sub {ρ ω : ℝ} {k k' : ℂ} (hk : k ≠ 0) (hk' : k' ≠ 0) :
    modulusOf ρ ω k - modulusOf ρ ω k' =
      (ρ : ℂ) * (ω : ℂ) ^ 2 * ((k' - k) * (k' + k)) / (k ^ 2 * k' ^ 2) := by
  unfold modulusOf; field_simp; ring

/-- **Lipschitz stability** of the modulus map: `‖M − M'‖ ≤ ρω²(‖k‖+‖k'‖)‖k−k'‖/(‖k‖²‖k'‖²)`. -/
theorem norm_modulusOf_sub_le {ρ ω : ℝ} {k k' : ℂ} (hρ : 0 ≤ ρ) (hk : k ≠ 0) (hk' : k' ≠ 0) :
    ‖modulusOf ρ ω k - modulusOf ρ ω k'‖ ≤
      ρ * ω ^ 2 * ((‖k‖ + ‖k'‖) * ‖k - k'‖) / (‖k‖ ^ 2 * ‖k'‖ ^ 2) := by
  rw [modulusOf_sub hk hk', norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
    norm_pow, norm_real, Real.norm_of_nonneg hρ, norm_real, Real.norm_eq_abs, sq_abs]
  have hx : ‖k' - k‖ * ‖k' + k‖ ≤ (‖k‖ + ‖k'‖) * ‖k - k'‖ := by
    rw [norm_sub_rev, mul_comm]
    exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (by rw [add_comm])) (norm_nonneg _)
  gcongr

/-- Stability of `λ`: P-error plus twice the S-error. -/
theorem norm_recoverLam_sub_le {ρ ω : ℝ} {p p' s s' : ℂ} :
    ‖recoverLam ρ ω p s - recoverLam ρ ω p' s'‖ ≤
      ‖modulusOf ρ ω p - modulusOf ρ ω p'‖ + 2 * ‖modulusOf ρ ω s - modulusOf ρ ω s'‖ := by
  unfold recoverLam
  have : modulusOf ρ ω p - 2 * modulusOf ρ ω s - (modulusOf ρ ω p' - 2 * modulusOf ρ ω s') =
      (modulusOf ρ ω p - modulusOf ρ ω p') - 2 * (modulusOf ρ ω s - modulusOf ρ ω s') := by ring
  rw [this]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]; simp


/-! ### Three-dimensional frequency-domain Navier equation and plane waves -/

/-- Physical space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Coordinate partial derivative `∂_l f(x)`, defined along the coordinate line. -/
def pd (l : Fin 3) (f : E3 → ℂ) (x : E3) : ℂ :=
  deriv (fun t : ℝ => f (x + t • EuclideanSpace.single l (1 : ℝ))) 0

/-- Phase factor `e^{i k ⟨θ, x⟩}`. -/
def phase (k : ℂ) (θ x : E3) : ℂ := exp (I * k * (inner ℝ θ x : ℝ))

/-- Plane wave with complex amplitude `a`: `u(x) = a e^{i k ⟨θ, x⟩}`. -/
def planeWave (k : ℂ) (θ : E3) (a : Fin 3 → ℂ) (x : E3) : Fin 3 → ℂ := fun j => a j * phase k θ x

/-- Frequency-domain (time factor `e^{-iωt}`) Navier operator with complex Lamé moduli:
`(L u)_j = μ Σ_l ∂_l∂_l u_j + (λ+μ) Σ_l ∂_j∂_l u_l + ρω² u_j`. -/
def navier (ρ ω : ℝ) (lam mu : ℂ) (u : E3 → Fin 3 → ℂ) (x : E3) (j : Fin 3) : ℂ :=
  mu * ∑ l, pd l (fun y => pd l (fun z => u z j) y) x +
    (lam + mu) * ∑ l, pd j (fun y => pd l (fun z => u z l) y) x + (ρ : ℂ) * (ω : ℂ) ^ 2 * u x j

/-- `∂_l (c e^{ik⟨θ,x⟩}) = i k θ_l c e^{ik⟨θ,x⟩}`. -/
theorem pd_phase (l : Fin 3) (c k : ℂ) (θ x : E3) :
    pd l (fun y => c * phase k θ y) x = I * k * (θ l : ℂ) * (c * phase k θ x) := by
  have hfun : (fun t : ℝ => c * phase k θ (x + t • EuclideanSpace.single l (1 : ℝ))) =
      fun t : ℝ => c * exp (I * k * (inner ℝ θ x : ℝ) + I * k * (θ l : ℂ) * (t : ℂ)) := by
    funext t
    simp only [phase, inner_add_right, inner_smul_right, EuclideanSpace.inner_single_right,
      conj_trivial]
    push_cast; ring_nf
  have hd : HasDerivAt
      (fun t : ℝ => c * exp (I * k * (inner ℝ θ x : ℝ) + I * k * (θ l : ℂ) * (t : ℂ)))
      (c * (exp (I * k * (inner ℝ θ x : ℝ) + I * k * (θ l : ℂ) * ((0 : ℝ) : ℂ)) *
        (I * k * (θ l : ℂ) * ((1 : ℝ) : ℂ)))) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul (I * k * (θ l : ℂ))).const_add
      (I * k * (inner ℝ θ x : ℝ))).cexp.const_mul c
  unfold pd
  rw [hfun, hd.deriv, phase]
  push_cast; ring_nf

/-- `∂_m ∂_l (c e^{ik⟨θ,x⟩}) = -k² θ_m θ_l c e^{ik⟨θ,x⟩}`. -/
theorem pd_pd_phase (l m : Fin 3) (c k : ℂ) (θ x : E3) :
    pd m (fun y => pd l (fun z => c * phase k θ z) y) x =
      -(k ^ 2 * (θ m : ℂ) * (θ l : ℂ)) * (c * phase k θ x) := by
  have : (fun y => pd l (fun z => c * phase k θ z) y) =
      fun y => (I * k * (θ l : ℂ) * c) * phase k θ y := by
    funext y; rw [pd_phase]; ring
  rw [this, pd_phase]
  ring_nf; rw [I_sq]; ring

/-- Dot product with the (real) propagation direction. -/
def dotDir (θ : E3) (a : Fin 3 → ℂ) : ℂ := ∑ l, (θ l : ℂ) * a l

/-- Navier symbol on plane waves: `ρω² a − μ k² |θ|² a − (λ+μ) k² (θ·a) θ`. -/
def navierSymbol (ρ ω : ℝ) (lam mu k : ℂ) (θ : E3) (a : Fin 3 → ℂ) (j : Fin 3) : ℂ :=
  (ρ : ℂ) * (ω : ℂ) ^ 2 * a j - mu * k ^ 2 * (∑ l, (θ l : ℂ) ^ 2) * a j -
    (lam + mu) * k ^ 2 * (θ j : ℂ) * dotDir θ a

/-- **Plane-wave reduction**: the Navier operator acts on a plane wave by its symbol. -/
theorem navier_planeWave (ρ ω : ℝ) (lam mu k : ℂ) (θ : E3) (a : Fin 3 → ℂ) (x : E3) (j : Fin 3) :
    navier ρ ω lam mu (planeWave k θ a) x j = navierSymbol ρ ω lam mu k θ a j * phase k θ x := by
  unfold navier planeWave navierSymbol dotDir
  simp only [pd_pd_phase]
  simp only [Fin.sum_univ_three]
  ring

/-- A unit direction has `Σ θ_l² = 1`. -/
theorem sum_sq_eq_one {θ : E3} (hθ : ‖θ‖ = 1) : (∑ l, (θ l : ℂ) ^ 2) = 1 := by
  have h : ∑ l, θ l ^ 2 = 1 := by
    have := EuclideanSpace.norm_eq θ
    rw [hθ] at this
    have h2 : (1 : ℝ) = Real.sqrt (∑ l, ‖θ l‖ ^ 2) := this
    have h3 := congrArg (· ^ 2) h2
    simp only [one_pow, Real.norm_eq_abs, sq_abs] at h3
    rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))] at h3
    exact h3.symm
  exact_mod_cast h

/-- Transverse part `a − (θ·a) θ`. -/
def transversePart (θ : E3) (a : Fin 3 → ℂ) : Fin 3 → ℂ := fun j => a j - dotDir θ a * (θ j : ℂ)

/-- **P/S decomposition of the symbol** (unit `θ`): `(ρω² − μk²) a_⊥ + (ρω² − (λ+2μ)k²)(θ·a) θ`. -/
theorem navierSymbol_split {ρ ω : ℝ} {lam mu k : ℂ} {θ : E3} (hθ : ‖θ‖ = 1) (a : Fin 3 → ℂ)
    (j : Fin 3) :
    navierSymbol ρ ω lam mu k θ a j =
      ((ρ : ℂ) * (ω : ℂ) ^ 2 - mu * k ^ 2) * transversePart θ a j +
        ((ρ : ℂ) * (ω : ℂ) ^ 2 - pModulus lam mu * k ^ 2) * dotDir θ a * (θ j : ℂ) := by
  unfold navierSymbol transversePart pModulus
  rw [sum_sq_eq_one hθ]; ring

/-- Coordinate form of `θ · a`. -/
theorem dotDir_eq (θ : E3) (a : Fin 3 → ℂ) :
    dotDir θ a = (θ 0 : ℂ) * a 0 + (θ 1 : ℂ) * a 1 + (θ 2 : ℂ) * a 2 := by
  simp [dotDir, Fin.sum_univ_three]

/-- The transverse part is orthogonal to `θ`. -/
theorem dotDir_transversePart {θ : E3} (hθ : ‖θ‖ = 1) (a : Fin 3 → ℂ) :
    dotDir θ (transversePart θ a) = 0 := by
  have h := sum_sq_eq_one hθ
  simp only [Fin.sum_univ_three] at h
  rw [dotDir_eq]
  simp only [transversePart, dotDir_eq]
  linear_combination (-((θ 0 : ℂ) * a 0 + (θ 1 : ℂ) * a 1 + (θ 2 : ℂ) * a 2)) * h

/-- The phase factor never vanishes. -/
theorem phase_ne_zero (k : ℂ) (θ x : E3) : phase k θ x ≠ 0 := exp_ne_zero _

/-- **Plane-wave solutions of the viscoelastic Navier equation are exactly P or S waves**
(unit `θ`, any complex `k`): `L u ≡ 0` iff
`(ρω² = μk² ∨ a_⊥ = 0) ∧ (ρω² = (λ+2μ)k² ∨ θ·a = 0)`. -/
theorem navier_planeWave_eq_zero_iff {ρ ω : ℝ} {lam mu k : ℂ} {θ : E3} (hθ : ‖θ‖ = 1)
    (a : Fin 3 → ℂ) :
    (∀ x j, navier ρ ω lam mu (planeWave k θ a) x j = 0) ↔
      (((ρ : ℂ) * (ω : ℂ) ^ 2 = mu * k ^ 2 ∨ transversePart θ a = 0) ∧
        ((ρ : ℂ) * (ω : ℂ) ^ 2 = pModulus lam mu * k ^ 2 ∨ dotDir θ a = 0)) := by
  simp only [navier_planeWave, mul_eq_zero, phase_ne_zero, or_false]
  constructor
  · intro h
    have hs : ∀ j, navierSymbol ρ ω lam mu k θ a j = 0 := fun j => h 0 j
    have hdot : ((ρ : ℂ) * (ω : ℂ) ^ 2 - pModulus lam mu * k ^ 2) * dotDir θ a = 0 := by
      have e : dotDir θ (navierSymbol ρ ω lam mu k θ a) = 0 := by
        simp [dotDir, hs]
      have h2 := sum_sq_eq_one hθ
      simp only [Fin.sum_univ_three] at h2
      rw [← e, dotDir_eq, dotDir_eq]
      simp only [navierSymbol_split hθ, transversePart, dotDir_eq]
      linear_combination
        ((pModulus lam mu * k ^ 2 - mu * k ^ 2) *
          ((θ 0 : ℂ) * a 0 + (θ 1 : ℂ) * a 1 + (θ 2 : ℂ) * a 2)) * h2
    have hP : (ρ : ℂ) * (ω : ℂ) ^ 2 = pModulus lam mu * k ^ 2 ∨ dotDir θ a = 0 := by
      rcases mul_eq_zero.1 hdot with h' | h'
      · exact Or.inl (sub_eq_zero.1 h')
      · exact Or.inr h'
    refine ⟨?_, hP⟩
    by_cases hS : (ρ : ℂ) * (ω : ℂ) ^ 2 = mu * k ^ 2
    · exact Or.inl hS
    · right; funext j
      have := hs j
      rw [navierSymbol_split hθ] at this
      have hz : ((ρ : ℂ) * (ω : ℂ) ^ 2 - pModulus lam mu * k ^ 2) * dotDir θ a * (θ j : ℂ) = 0 := by
        rw [hdot, zero_mul]
      rw [hz, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hS)
  · rintro ⟨hS, hP⟩ x j
    rw [navierSymbol_split hθ]
    have t1 : ((ρ : ℂ) * (ω : ℂ) ^ 2 - mu * k ^ 2) * transversePart θ a j = 0 := by
      rcases hS with hS | hS
      · rw [hS, sub_self, zero_mul]
      · rw [hS]; simp
    have t2 : ((ρ : ℂ) * (ω : ℂ) ^ 2 - pModulus lam mu * k ^ 2) * dotDir θ a * (θ j : ℂ) = 0 := by
      rcases hP with hP | hP
      · rw [hP, sub_self, zero_mul, zero_mul]
      · rw [hP]; simp
    rw [t1, t2, add_zero]

/-- Along the propagation direction the amplitude is `e^{-Im k · s}`. -/
theorem norm_phase_smul {k : ℂ} {θ : E3} (hθ : ‖θ‖ = 1) (s : ℝ) :
    ‖phase k θ (s • θ)‖ = Real.exp (-(k.im * s)) := by
  rw [phase, norm_exp, inner_smul_right, real_inner_self_eq_norm_sq, hθ]
  simp

/-- **Attenuation**: for `Im k > 0` the plane wave decays to `0` along `θ`. -/
theorem tendsto_norm_phase {k : ℂ} {θ : E3} (hθ : ‖θ‖ = 1) (hk : 0 < k.im) :
    Filter.Tendsto (fun s : ℝ => ‖phase k θ (s • θ)‖) Filter.atTop (nhds 0) := by
  simp only [norm_phase_smul hθ]
  refine Real.tendsto_exp_atBot.comp ?_
  exact Filter.tendsto_neg_atTop_atBot.comp (Filter.tendsto_id.const_mul_atTop hk)


/-- Dispersion relation `ρω² = M k²`. -/
theorem modulus_mul_wavenumber_sq {ρ ω : ℝ} {M : ℂ} (hρ : 0 < ρ) (hM : M ≠ 0) :
    (ρ : ℂ) * (ω : ℂ) ^ 2 = M * wavenumber ρ ω M ^ 2 := by
  rw [wavenumber_sq hρ.ne' hM]; field_simp

/-- Real direction as a complex amplitude. -/
def dirAmp (θ : E3) : Fin 3 → ℂ := fun j => (θ j : ℂ)

/-- The direction itself has no transverse part. -/
theorem transversePart_dirAmp {θ : E3} (hθ : ‖θ‖ = 1) : transversePart θ (dirAmp θ) = 0 := by
  have h := sum_sq_eq_one hθ
  have hd : dotDir θ (dirAmp θ) = 1 := by
    rw [← h]; simp [dotDir, dirAmp, sq]
  funext j; simp [transversePart, hd, dirAmp]

/-- **P-wave**: `θ e^{i k_P ⟨θ,x⟩}` solves the viscoelastic Navier equation. -/
theorem navier_pWave {ρ ω : ℝ} {lam mu : ℂ} {θ : E3} (hρ : 0 < ρ) (hM : pModulus lam mu ≠ 0)
    (hθ : ‖θ‖ = 1) (x : E3) (j : Fin 3) :
    navier ρ ω lam mu (planeWave (kP ρ ω lam mu) θ (dirAmp θ)) x j = 0 :=
  (navier_planeWave_eq_zero_iff hθ _).2
    ⟨Or.inr (transversePart_dirAmp hθ), Or.inl (modulus_mul_wavenumber_sq hρ hM)⟩ x j

/-- **S-wave**: any amplitude `a ⊥ θ` with `e^{i k_S ⟨θ,x⟩}` solves the Navier equation. -/
theorem navier_sWave {ρ ω : ℝ} {lam mu : ℂ} {θ : E3} {a : Fin 3 → ℂ} (hρ : 0 < ρ) (hmu : mu ≠ 0)
    (hθ : ‖θ‖ = 1) (ha : dotDir θ a = 0) (x : E3) (j : Fin 3) :
    navier ρ ω lam mu (planeWave (kS ρ ω mu) θ a) x j = 0 :=
  (navier_planeWave_eq_zero_iff hθ _).2
    ⟨Or.inl (modulus_mul_wavenumber_sq hρ hmu), Or.inr ha⟩ x j

/-- Passivity of a complex Lamé pair (`e^{-iωt}`): both P and S moduli lossy. -/
def IsPassiveLame (lam mu : ℂ) : Prop := (pModulus lam mu).im < 0 ∧ mu.im < 0

/-- **Viscoelastic attenuating-medium capstone** (homogeneous medium, one frequency, known `ρ`):
for a passive complex Lamé pair, (i) the P- and S-plane waves solve the 3D Navier equation,
(ii) both are attenuated (`Im k > 0`) and decay to `0` along `θ`, (iii) stiffness and
attenuation `(λ, μ)` together with both `Q⁻¹` are recovered exactly from `(k_P, k_S)`. -/
theorem viscoelastic_tomography {ρ ω : ℝ} {lam mu : ℂ} {θ : E3} (hρ : 0 < ρ) (hω : 0 < ω)
    (hpas : IsPassiveLame lam mu) (hθ : ‖θ‖ = 1) :
    (∀ x j, navier ρ ω lam mu (planeWave (kP ρ ω lam mu) θ (dirAmp θ)) x j = 0) ∧
    (∀ a, dotDir θ a = 0 → ∀ x j, navier ρ ω lam mu (planeWave (kS ρ ω mu) θ a) x j = 0) ∧
    0 < (kP ρ ω lam mu).im ∧ 0 < (kS ρ ω mu).im ∧
    Filter.Tendsto (fun s : ℝ => ‖phase (kP ρ ω lam mu) θ (s • θ)‖) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun s : ℝ => ‖phase (kS ρ ω mu) θ (s • θ)‖) Filter.atTop (nhds 0) ∧
    recoverMu ρ ω (kS ρ ω mu) = mu ∧ recoverLam ρ ω (kP ρ ω lam mu) (kS ρ ω mu) = lam ∧
    invQ (pModulus lam mu) = invQOfWavenumber (kP ρ ω lam mu) ∧
    invQ mu = invQOfWavenumber (kS ρ ω mu) := by
  obtain ⟨hP, hS⟩ := hpas
  have hM0 : pModulus lam mu ≠ 0 := by intro h; rw [h] at hP; simp at hP
  have hmu0 : mu ≠ 0 := by intro h; rw [h] at hS; simp at hS
  have hkP : 0 < (kP ρ ω lam mu).im := (wavenumber_im_pos_iff hρ hω (Or.inr hP.ne)).2 hP
  have hkS : 0 < (kS ρ ω mu).im := (wavenumber_im_pos_iff hρ hω (Or.inr hS.ne)).2 hS
  obtain ⟨r1, r2⟩ := lame_recovery hρ hω.ne' hmu0 hM0
  obtain ⟨q1, q2⟩ := invQ_recovery hρ hω.ne' hmu0 hM0
  exact ⟨navier_pWave hρ hM0 hθ, fun a ha => navier_sWave hρ hmu0 hθ ha, hkP, hkS,
    tendsto_norm_phase hθ hkP, tendsto_norm_phase hθ hkS, r1, r2, q1, q2⟩

/-- **Pointwise recovery of heterogeneous fields** from local (WKB/local-wavenumber) data
`x ↦ (k_P(x), k_S(x))` with known density field: both complex Lamé fields are recovered
everywhere. (No ray or Born inversion is claimed: the data are the local wavenumbers.) -/
theorem field_recovery {ω : ℝ} {ρ : E3 → ℝ} {lam mu : E3 → ℂ} (hρ : ∀ x, 0 < ρ x) (hω : ω ≠ 0)
    (hmu : ∀ x, mu x ≠ 0) (hM : ∀ x, pModulus (lam x) (mu x) ≠ 0) :
    (fun x => recoverMu (ρ x) ω (kS (ρ x) ω (mu x))) = mu ∧
      (fun x => recoverLam (ρ x) ω (kP (ρ x) ω (lam x) (mu x)) (kS (ρ x) ω (mu x))) = lam :=
  ⟨funext fun x => (lame_recovery (hρ x) hω (hmu x) (hM x)).1,
    funext fun x => (lame_recovery (hρ x) hω (hmu x) (hM x)).2⟩

end MathlibExt.Analysis.Scattering.ViscoelasticAttenuatingMediumTomography3D
