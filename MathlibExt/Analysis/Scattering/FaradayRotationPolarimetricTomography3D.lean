/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.QuantumStarkLinearPotentialScattering3D
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Faraday rotation polarimetric tomography in `ℝ³`

A linearly polarized wave crossing a magnetized plasma splits into the two circular eigenmodes,
which travel with indices `n ± δn`: `n` is the isotropic index and `δn` the gyrotropic (Faraday)
splitting. Along a ray the circular amplitudes pick up the phases `φ± = k ∫ (n ± δn)`. This file
proves the closed-form core of the inverse problem: separate the Faraday rotation from the
isotropic index, then reconstruct by X-ray tomography.

## Main results

* **Circular-mode transport and Stokes transport** (`Section Transport`). `hasDerivAt_circField`:
  the circular mode `a · exp(i k ∫₀ˢ (n ± δn))` solves `E' = i k (n ± δn) E`.
  `hasDerivAt_stokesQ_path`, `hasDerivAt_stokesU_path`: the Stokes vector obeys
  `Q' = -2kδn U`, `U' = 2kδn Q` with `I`, `V` conserved (`stokesI_path`, `stokesV_path`).
  `stokesL_linPol_path`: a linear input at angle `χ₀` leaves at angle `χ₀ + k ∫₀ˢ δn`.
* **Polarimetry is blind to the isotropic index** (`stokes_path_indep_index`,
  `circPhase_index_shift`): all four Stokes parameters are the same for every `n`, while the
  circular phases differ; `n` needs phase (interferometric) data.
* **Dual-circular separation** (`dualCircular_recover`): `P = (φ₊ + φ₋)/(2k)`, `D = (φ₊ - φ₋)/(2k)`.
* **Dual-frequency separation** (`Section TwoExponent`): data `λ^a X + λ^b Y` at two wavelengths
  determine `(X, Y)` iff `a ≠ b` and `λ₁ ≠ λ₂` (`twoExpDet_ne_zero`, `twoExp_recover`); one
  wavelength never does (`twoExp_single_ambiguity`); explicit Lipschitz stability
  (`twoExp_stability_X`, `twoExp_stability_Y`). Instances: non-dispersive index + Faraday
  (`λ⁻¹` vs `λ²`, `nondispersive_faraday_unique`), cold plasma (`λ` vs `λ²`) and Stokes angle
  (`λ⁰` vs `λ²`).
* **The `nπ` ambiguity of polarimetric rotation measures** (`Section RotationMeasure`):
  `stokesData_ambiguity` (shifting `ρ` by `π / (λ₂² - λ₁²)` is invisible at both wavelengths),
  `stokesData_unique` (unique when `2 M |λ₂² - λ₁²| < π` for `|ρ| ≤ M`) and
  `stokesData_threshold_sharp` (the threshold `π` cannot be raised).
* **Cold-plasma line model and tomography** (`Section Tomography`). `circExcessPhase_eq`: with
  `n - 1 = -c_p λ² n_e` and `δn = c_F λ³ n_e B∥`, the excess circular phases are
  `-2π c_p λ N ± 2π c_F λ² R` with `N` the X-ray transform of `n_e` and `R` the longitudinal ray
  transform of `n_e B`. `ne_eq_of_colDensity_eq`: `N` on all lines determines `n_e` (Fourier slice,
  Track O4 #641). `lrt_add_gradient`, `exists_ne_lrt_eq`: `R` is blind to gradient fields, so
  `n_e B` is NOT determined; `fourier_inner_eq_of_lrt_eq`: `R` determines the transverse Fourier
  components `𝓕⟪n_e B, ω⟫(ξ)`, `ω ⊥ ξ`.
* **Capstone** `faradayRotationPolarimetricTomography3D`.

## Scope

The cold-plasma indices are the first-order high-frequency (quasi-longitudinal) expansion, taken
as the model, not derived from the magneto-ionic Appleton–Hartree formula. Rays are straight
(no refraction). Recovery of the solenoidal part of `n_e B` in real space (the
Sharafutdinov-type inversion of the longitudinal ray transform) is NOT ATTACKED; the file proves
the transverse Fourier statement and the gradient obstruction. Noise is treated per line for the
two-wavelength separation only.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D

open MeasureTheory Complex Real FourierTransform Filter Topology
open scoped RealInnerProductSpace ComplexConjugate
open MathlibExt.Analysis.Scattering.QuantumStarkLinearPotentialScattering3D (E3 xray
  fourier_eq_slab_xray eq_of_xray_eq)

set_option autoImplicit false

section Transport

/-- Circular phase `φ_σ(s) = k ∫₀ˢ (n + σ δn)` along the ray (`σ = 1` or `σ = -1`). -/
def circPhase (k : ℝ) (n δn : ℝ → ℝ) (σ s : ℝ) : ℝ := k * ∫ t in (0 : ℝ)..s, (n t + σ * δn t)

/-- Circular mode with launch amplitude `a`. -/
def circField (k : ℝ) (n δn : ℝ → ℝ) (σ : ℝ) (a : ℂ) (s : ℝ) : ℂ :=
  a * Complex.exp (circPhase k n δn σ s * I)

/-- Stokes intensity `I = |a₊|² + |a₋|²`. -/
def stokesI (a b : ℂ) : ℝ := ‖a‖ ^ 2 + ‖b‖ ^ 2

/-- Circular Stokes parameter `V = |a₊|² - |a₋|²`. -/
def stokesV (a b : ℂ) : ℝ := ‖a‖ ^ 2 - ‖b‖ ^ 2

/-- Linear Stokes parameters `Q + iU = 2 a₊ conj a₋`. -/
def stokesL (a b : ℂ) : ℂ := 2 * a * conj b

/-- Circular amplitudes of a unit linear polarization at angle `χ`. -/
def linPol (χ : ℝ) : ℂ × ℂ :=
  (Complex.exp (χ * I) / Real.sqrt 2, Complex.exp (-(χ : ℂ) * I) / Real.sqrt 2)

theorem hasDerivAt_circPhase (k : ℝ) {n δn : ℝ → ℝ} (hn : Continuous n) (hδ : Continuous δn)
    (σ s : ℝ) : HasDerivAt (circPhase k n δn σ) (k * (n s + σ * δn s)) s :=
  ((hn.add (continuous_const.mul hδ)).integral_hasStrictDerivAt 0 s).hasDerivAt.const_mul k

/-- The circular mode solves the transport equation `E' = i k (n + σ δn) E`. -/
theorem hasDerivAt_circField (k : ℝ) {n δn : ℝ → ℝ} (hn : Continuous n) (hδ : Continuous δn)
    (σ : ℝ) (a : ℂ) (s : ℝ) :
    HasDerivAt (circField k n δn σ a)
      (I * (k * (n s + σ * δn s) : ℝ) * circField k n δn σ a s) s := by
  have h1 := (hasDerivAt_circPhase k hn hδ σ s).ofReal_comp.mul_const I
  have h2 := (h1.cexp).const_mul a
  unfold circField
  convert h2 using 1
  push_cast
  ring

theorem norm_mul_exp_real (a : ℂ) (φ : ℝ) : ‖a * Complex.exp (φ * I)‖ = ‖a‖ := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem conj_exp_real (φ : ℝ) : conj (Complex.exp (φ * I)) = Complex.exp (-(φ : ℂ) * I) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring_nf

/-- Propagation multiplies `Q + iU` by `exp(i(φ₊ - φ₋))`. -/
theorem stokesL_propagate (a b : ℂ) (φp φm : ℝ) :
    stokesL (a * Complex.exp (φp * I)) (b * Complex.exp (φm * I)) =
      Complex.exp ((φp - φm : ℝ) * I) * stokesL a b := by
  unfold stokesL
  rw [map_mul, conj_exp_real]
  have : Complex.exp ((φp - φm : ℝ) * I) =
      Complex.exp (φp * I) * Complex.exp (-(φm : ℂ) * I) := by
    rw [← Complex.exp_add]; push_cast; ring_nf
  rw [this]; ring

theorem stokesI_propagate (a b : ℂ) (φp φm : ℝ) :
    stokesI (a * Complex.exp (φp * I)) (b * Complex.exp (φm * I)) = stokesI a b := by
  simp only [stokesI, norm_mul_exp_real]

theorem stokesV_propagate (a b : ℂ) (φp φm : ℝ) :
    stokesV (a * Complex.exp (φp * I)) (b * Complex.exp (φm * I)) = stokesV a b := by
  simp only [stokesV, norm_mul_exp_real]

/-- Polarimetry is blind to a common phase: all four Stokes parameters are unchanged. -/
theorem stokes_common_phase (a b : ℂ) (θ : ℝ) :
    stokesI (a * Complex.exp (θ * I)) (b * Complex.exp (θ * I)) = stokesI a b ∧
    stokesV (a * Complex.exp (θ * I)) (b * Complex.exp (θ * I)) = stokesV a b ∧
    stokesL (a * Complex.exp (θ * I)) (b * Complex.exp (θ * I)) = stokesL a b := by
  refine ⟨stokesI_propagate a b θ θ, stokesV_propagate a b θ θ, ?_⟩
  rw [stokesL_propagate, sub_self, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]

theorem stokesL_linPol (χ : ℝ) : stokesL (linPol χ).1 (linPol χ).2 = Complex.exp (2 * χ * I) := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt 2 : ℝ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hc : conj (Complex.exp (-(χ : ℂ) * I)) = Complex.exp (χ * I) := by
    have : -(χ : ℂ) = ((-χ : ℝ) : ℂ) := by push_cast; rfl
    rw [this, conj_exp_real]; push_cast; ring_nf
  simp only [stokesL, linPol, map_div₀, Complex.conj_ofReal, hc]
  have he : Complex.exp (2 * χ * I) = Complex.exp (χ * I) * Complex.exp (χ * I) := by
    rw [← Complex.exp_add]; ring_nf
  rw [he]
  calc 2 * (Complex.exp (χ * I) / (Real.sqrt 2 : ℝ)) * (Complex.exp (χ * I) / (Real.sqrt 2 : ℝ))
      = Complex.exp (χ * I) * Complex.exp (χ * I) * (2 / (((Real.sqrt 2 : ℝ) : ℂ) *
          (Real.sqrt 2 : ℝ))) := by ring
    _ = _ := by rw [h2, div_self two_ne_zero, mul_one]

theorem stokesI_linPol (χ : ℝ) : stokesI (linPol χ).1 (linPol χ).2 = 1 := by
  simp only [stokesI, linPol, norm_div, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))]
  have : Complex.exp (-(χ : ℂ) * I) = Complex.exp ((-χ : ℝ) * I) := by push_cast; rfl
  rw [this, Complex.norm_exp_ofReal_mul_I, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem stokesV_linPol (χ : ℝ) : stokesV (linPol χ).1 (linPol χ).2 = 0 := by
  simp only [stokesV, linPol, norm_div]
  have : Complex.exp (-(χ : ℂ) * I) = Complex.exp ((-χ : ℝ) * I) := by push_cast; rfl
  rw [this, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, sub_self]

/-- `Q + iU` along the ray, for launch amplitudes `(a, b)`. -/
def stokesLPath (k : ℝ) (n δn : ℝ → ℝ) (a b : ℂ) (s : ℝ) : ℂ :=
  stokesL (circField k n δn 1 a s) (circField k n δn (-1) b s)

theorem circPhase_sub (k : ℝ) {n δn : ℝ → ℝ} (hn : Continuous n) (hδ : Continuous δn) (s : ℝ) :
    circPhase k n δn 1 s - circPhase k n δn (-1) s = 2 * (k * ∫ t in (0 : ℝ)..s, δn t) := by
  have c : ∀ σ : ℝ, Continuous fun t => n t + σ * δn t := fun σ =>
    hn.add (continuous_const.mul hδ)
  unfold circPhase
  rw [← mul_sub, ← intervalIntegral.integral_sub ((c 1).intervalIntegrable 0 s)
    ((c (-1)).intervalIntegrable 0 s)]
  have : (fun t => n t + 1 * δn t - (n t + -1 * δn t)) = fun t => 2 * δn t := by
    funext t; ring
  rw [this, intervalIntegral.integral_const_mul]; ring

/-- `Q + iU` along the ray is the launch value rotated by `2 k ∫₀ˢ δn`. -/
theorem stokesLPath_eq (k : ℝ) {n δn : ℝ → ℝ} (hn : Continuous n) (hδ : Continuous δn)
    (a b : ℂ) (s : ℝ) :
    stokesLPath k n δn a b s =
      Complex.exp ((2 * (k * ∫ t in (0 : ℝ)..s, δn t) : ℝ) * I) * stokesL a b := by
  rw [stokesLPath, circField, circField, stokesL_propagate, circPhase_sub k hn hδ]

/-- A linear input at angle `χ₀` leaves at angle `χ₀ + k ∫₀ˢ δn` (the Faraday rotation). -/
theorem stokesL_linPol_path (k : ℝ) {n δn : ℝ → ℝ} (hn : Continuous n) (hδ : Continuous δn)
    (χ₀ s : ℝ) :
    stokesLPath k n δn (linPol χ₀).1 (linPol χ₀).2 s =
      Complex.exp (2 * ((χ₀ + k * ∫ t in (0 : ℝ)..s, δn t : ℝ)) * I) := by
  rw [stokesLPath_eq k hn hδ, stokesL_linPol, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem stokesI_path (k : ℝ) (n δn : ℝ → ℝ) (a b : ℂ) (s : ℝ) :
    stokesI (circField k n δn 1 a s) (circField k n δn (-1) b s) = stokesI a b :=
  stokesI_propagate a b _ _

theorem stokesV_path (k : ℝ) (n δn : ℝ → ℝ) (a b : ℂ) (s : ℝ) :
    stokesV (circField k n δn 1 a s) (circField k n δn (-1) b s) = stokesV a b :=
  stokesV_propagate a b _ _

theorem hasDerivAt_stokesLPath (k : ℝ) {n δn : ℝ → ℝ} (hn : Continuous n) (hδ : Continuous δn)
    (a b : ℂ) (s : ℝ) :
    HasDerivAt (stokesLPath k n δn a b) (I * (2 * k * δn s : ℝ) * stokesLPath k n δn a b s) s := by
  have hF : HasDerivAt (fun s => (k * ∫ t in (0 : ℝ)..s, δn t)) (k * δn s) s :=
    (hδ.integral_hasStrictDerivAt 0 s).hasDerivAt.const_mul k
  have h1 := (((hF.const_mul 2).ofReal_comp).mul_const I).cexp.mul_const (stokesL a b)
  have he : stokesLPath k n δn a b = fun s =>
      Complex.exp ((2 * (k * ∫ t in (0 : ℝ)..s, δn t) : ℝ) * I) * stokesL a b :=
    funext fun s => stokesLPath_eq k hn hδ a b s
  rw [he]
  convert h1 using 1
  push_cast; ring

/-- **Stokes transport**, `Q' = -2 k δn U`. -/
theorem hasDerivAt_stokesQ_path (k : ℝ) {n δn : ℝ → ℝ} (hn : Continuous n) (hδ : Continuous δn)
    (a b : ℂ) (s : ℝ) :
    HasDerivAt (fun s => (stokesLPath k n δn a b s).re)
      (-(2 * k * δn s) * (stokesLPath k n δn a b s).im) s := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_stokesLPath k hn hδ a b s)
  exact h.congr_deriv (by simp [Complex.mul_re])

/-- **Stokes transport**, `U' = 2 k δn Q`. -/
theorem hasDerivAt_stokesU_path (k : ℝ) {n δn : ℝ → ℝ} (hn : Continuous n) (hδ : Continuous δn)
    (a b : ℂ) (s : ℝ) :
    HasDerivAt (fun s => (stokesLPath k n δn a b s).im)
      ((2 * k * δn s) * (stokesLPath k n δn a b s).re) s := by
  have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_stokesLPath k hn hδ a b s)
  exact h.congr_deriv (by simp [Complex.mul_im])

/-- **Polarimetry cannot see the isotropic index**: every Stokes parameter along the ray is the
same for any two isotropic profiles `n`, `n'`. -/
theorem stokes_path_indep_index (k : ℝ) {n n' δn : ℝ → ℝ} (hn : Continuous n)
    (hn' : Continuous n') (hδ : Continuous δn) (a b : ℂ) (s : ℝ) :
    stokesLPath k n δn a b s = stokesLPath k n' δn a b s ∧
    stokesI (circField k n δn 1 a s) (circField k n δn (-1) b s) =
      stokesI (circField k n' δn 1 a s) (circField k n' δn (-1) b s) ∧
    stokesV (circField k n δn 1 a s) (circField k n δn (-1) b s) =
      stokesV (circField k n' δn 1 a s) (circField k n' δn (-1) b s) := by
  refine ⟨by rw [stokesLPath_eq k hn hδ, stokesLPath_eq k hn' hδ], ?_, ?_⟩
  · rw [stokesI_path, stokesI_path]
  · rw [stokesV_path, stokesV_path]

/-- ... while the circular phases do see it: shifting `n` by `1` shifts both phases by `k s`. -/
theorem circPhase_index_shift (k : ℝ) {n δn : ℝ → ℝ} (hn : Continuous n) (hδ : Continuous δn)
    (σ s : ℝ) : circPhase k (fun t => n t + 1) δn σ s = circPhase k n δn σ s + k * s := by
  unfold circPhase
  have : (fun t => n t + 1 + σ * δn t) = fun t => (n t + σ * δn t) + 1 := by funext t; ring
  have c : Continuous fun t => n t + σ * δn t := hn.add (continuous_const.mul hδ)
  rw [this, intervalIntegral.integral_add (c.intervalIntegrable 0 s)
    intervalIntegrable_const, intervalIntegral.integral_const]
  simp; ring

/-- **Dual-circular separation**: from `φ± = k (P ± D)`, `k ≠ 0`, the sum gives the isotropic
path `P` and the difference the Faraday path `D`. -/
theorem dualCircular_recover {k P D φp φm : ℝ} (hk : k ≠ 0) (hp : φp = k * (P + D))
    (hm : φm = k * (P - D)) : P = (φp + φm) / (2 * k) ∧ D = (φp - φm) / (2 * k) := by
  subst hp hm
  constructor <;> field_simp <;> ring

end Transport

section TwoExponent

/-- Determinant of the two-wavelength system `dⱼ = λⱼ^a X + λⱼ^b Y`. -/
def twoExpDet (a b l₁ l₂ : ℝ) : ℝ := l₁ ^ a * l₂ ^ b - l₂ ^ a * l₁ ^ b

/-- Explicit inversion for `X`. -/
def twoExpX (a b l₁ l₂ d₁ d₂ : ℝ) : ℝ := (l₂ ^ b * d₁ - l₁ ^ b * d₂) / twoExpDet a b l₁ l₂

/-- Explicit inversion for `Y`. -/
def twoExpY (a b l₁ l₂ d₁ d₂ : ℝ) : ℝ := (l₁ ^ a * d₂ - l₂ ^ a * d₁) / twoExpDet a b l₁ l₂

/-- Two distinct wavelengths and two distinct power laws give an invertible system. -/
theorem twoExpDet_ne_zero {a b l₁ l₂ : ℝ} (hab : a ≠ b) (h₁ : 0 < l₁) (h₂ : 0 < l₂)
    (hl : l₁ ≠ l₂) : twoExpDet a b l₁ l₂ ≠ 0 := by
  intro h
  unfold twoExpDet at h
  rw [Real.rpow_def_of_pos h₁, Real.rpow_def_of_pos h₂, Real.rpow_def_of_pos h₂,
    Real.rpow_def_of_pos h₁, ← Real.exp_add, ← Real.exp_add, sub_eq_zero] at h
  have h' := Real.exp_injective h
  have hm : (a - b) * (Real.log l₁ - Real.log l₂) = 0 := by linarith
  rcases mul_eq_zero.1 hm with h0 | h0
  · exact hab (sub_eq_zero.1 h0)
  · exact hl (Real.log_injOn_pos (Set.mem_Ioi.2 h₁) (Set.mem_Ioi.2 h₂) (sub_eq_zero.1 h0))

/-- **Exact dual-wavelength separation**. -/
theorem twoExp_recover {a b l₁ l₂ X Y d₁ d₂ : ℝ} (hab : a ≠ b) (h₁ : 0 < l₁) (h₂ : 0 < l₂)
    (hl : l₁ ≠ l₂) (hd₁ : d₁ = l₁ ^ a * X + l₁ ^ b * Y) (hd₂ : d₂ = l₂ ^ a * X + l₂ ^ b * Y) :
    twoExpX a b l₁ l₂ d₁ d₂ = X ∧ twoExpY a b l₁ l₂ d₁ d₂ = Y := by
  have hD := twoExpDet_ne_zero hab h₁ h₂ hl
  unfold twoExpX twoExpY
  unfold twoExpDet at hD ⊢
  subst hd₁ hd₂
  constructor <;> rw [div_eq_iff hD] <;> ring

theorem twoExp_unique {a b l₁ l₂ X Y X' Y' : ℝ} (hab : a ≠ b) (h₁ : 0 < l₁) (h₂ : 0 < l₂)
    (hl : l₁ ≠ l₂) (e₁ : l₁ ^ a * X + l₁ ^ b * Y = l₁ ^ a * X' + l₁ ^ b * Y')
    (e₂ : l₂ ^ a * X + l₂ ^ b * Y = l₂ ^ a * X' + l₂ ^ b * Y') : X = X' ∧ Y = Y' := by
  obtain ⟨hX, hY⟩ := twoExp_recover (X := X) (Y := Y) hab h₁ h₂ hl rfl rfl
  obtain ⟨hX', hY'⟩ := twoExp_recover (X := X') (Y := Y') hab h₁ h₂ hl rfl rfl
  rw [e₁, e₂] at hX hY
  exact ⟨hX.symm.trans hX', hY.symm.trans hY'⟩

/-- **One wavelength never separates**: `(λ^b, -λ^a) ≠ 0` gives zero data. -/
theorem twoExp_single_ambiguity (a b : ℝ) {l : ℝ} (hl : 0 < l) :
    ∃ X Y : ℝ, (X, Y) ≠ (0, 0) ∧ l ^ a * X + l ^ b * Y = 0 :=
  ⟨l ^ b, -l ^ a, fun h => (Real.rpow_pos_of_pos hl b).ne' (Prod.ext_iff.1 h).1, by ring⟩

/-- **Stability for `X`**: data errors `≤ ε` give `|ΔX| ≤ (λ₂^b + λ₁^b) ε / |det|`. -/
theorem twoExp_stability_X {a b l₁ l₂ d₁ d₂ e₁ e₂ ε : ℝ} (h₁ : 0 < l₁) (h₂ : 0 < l₂)
    (he₁ : |d₁ - e₁| ≤ ε) (he₂ : |d₂ - e₂| ≤ ε) :
    |twoExpX a b l₁ l₂ d₁ d₂ - twoExpX a b l₁ l₂ e₁ e₂| ≤
      (l₂ ^ b + l₁ ^ b) * ε / |twoExpDet a b l₁ l₂| := by
  unfold twoExpX
  rw [← sub_div, abs_div]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  have p₁ := Real.rpow_pos_of_pos h₁ b
  have p₂ := Real.rpow_pos_of_pos h₂ b
  have : l₂ ^ b * d₁ - l₁ ^ b * d₂ - (l₂ ^ b * e₁ - l₁ ^ b * e₂) =
      l₂ ^ b * (d₁ - e₁) - l₁ ^ b * (d₂ - e₂) := by ring
  rw [this]
  calc |l₂ ^ b * (d₁ - e₁) - l₁ ^ b * (d₂ - e₂)|
      ≤ |l₂ ^ b * (d₁ - e₁)| + |l₁ ^ b * (d₂ - e₂)| := abs_sub _ _
    _ = l₂ ^ b * |d₁ - e₁| + l₁ ^ b * |d₂ - e₂| := by
        rw [abs_mul, abs_mul, abs_of_pos p₁, abs_of_pos p₂]
    _ ≤ l₂ ^ b * ε + l₁ ^ b * ε := by gcongr
    _ = (l₂ ^ b + l₁ ^ b) * ε := by ring

/-- **Stability for `Y`**: `|ΔY| ≤ (λ₁^a + λ₂^a) ε / |det|`. -/
theorem twoExp_stability_Y {a b l₁ l₂ d₁ d₂ e₁ e₂ ε : ℝ} (h₁ : 0 < l₁) (h₂ : 0 < l₂)
    (he₁ : |d₁ - e₁| ≤ ε) (he₂ : |d₂ - e₂| ≤ ε) :
    |twoExpY a b l₁ l₂ d₁ d₂ - twoExpY a b l₁ l₂ e₁ e₂| ≤
      (l₁ ^ a + l₂ ^ a) * ε / |twoExpDet a b l₁ l₂| := by
  unfold twoExpY
  rw [← sub_div, abs_div]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  have p₁ := Real.rpow_pos_of_pos h₁ a
  have p₂ := Real.rpow_pos_of_pos h₂ a
  have : l₁ ^ a * d₂ - l₂ ^ a * d₁ - (l₁ ^ a * e₂ - l₂ ^ a * e₁) =
      l₁ ^ a * (d₂ - e₂) - l₂ ^ a * (d₁ - e₁) := by ring
  rw [this]
  calc |l₁ ^ a * (d₂ - e₂) - l₂ ^ a * (d₁ - e₁)|
      ≤ |l₁ ^ a * (d₂ - e₂)| + |l₂ ^ a * (d₁ - e₁)| := abs_sub _ _
    _ = l₁ ^ a * |d₂ - e₂| + l₂ ^ a * |d₁ - e₁| := by
        rw [abs_mul, abs_mul, abs_of_pos p₁, abs_of_pos p₂]
    _ ≤ l₁ ^ a * ε + l₂ ^ a * ε := by gcongr
    _ = (l₁ ^ a + l₂ ^ a) * ε := by ring

/-- **Non-dispersive index + Faraday rotation** (`λ⁻¹` vs `λ²`): one circular phase
`(2π/λ) P + λ² ρ` at two distinct wavelengths determines `(P, ρ)`. -/
theorem nondispersive_faraday_unique {l₁ l₂ P ρ P' ρ' : ℝ} (h₁ : 0 < l₁) (h₂ : 0 < l₂)
    (hl : l₁ ≠ l₂) (e₁ : 2 * π / l₁ * P + l₁ ^ 2 * ρ = 2 * π / l₁ * P' + l₁ ^ 2 * ρ')
    (e₂ : 2 * π / l₂ * P + l₂ ^ 2 * ρ = 2 * π / l₂ * P' + l₂ ^ 2 * ρ') : P = P' ∧ ρ = ρ' := by
  have key : ∀ l : ℝ, 2 * π / l * P + l ^ 2 * ρ = l ^ (-1 : ℝ) * (2 * π * P) + l ^ (2 : ℝ) * ρ ∧
      2 * π / l * P' + l ^ 2 * ρ' = l ^ (-1 : ℝ) * (2 * π * P') + l ^ (2 : ℝ) * ρ' := fun l => by
    rw [Real.rpow_neg_one, Real.rpow_two]; constructor <;> ring
  rw [(key l₁).1, (key l₁).2] at e₁
  rw [(key l₂).1, (key l₂).2] at e₂
  obtain ⟨hP, hρ⟩ := twoExp_unique (by norm_num) h₁ h₂ hl e₁ e₂
  exact ⟨by nlinarith [Real.pi_pos], hρ⟩

/-- **Cold plasma** (`λ` vs `λ²`): one circular excess phase `-2π c_p λ N + 2π c_F λ² R` at two
distinct wavelengths determines `(N, R)` (`c_p, c_F ≠ 0`). -/
theorem coldPlasma_unique {cp cF l₁ l₂ N R N' R' : ℝ} (hcp : cp ≠ 0) (hcF : cF ≠ 0)
    (h₁ : 0 < l₁) (h₂ : 0 < l₂) (hl : l₁ ≠ l₂)
    (e₁ : -2 * π * cp * l₁ * N + 2 * π * cF * l₁ ^ 2 * R =
      -2 * π * cp * l₁ * N' + 2 * π * cF * l₁ ^ 2 * R')
    (e₂ : -2 * π * cp * l₂ * N + 2 * π * cF * l₂ ^ 2 * R =
      -2 * π * cp * l₂ * N' + 2 * π * cF * l₂ ^ 2 * R') : N = N' ∧ R = R' := by
  have key : ∀ l M S : ℝ, -2 * π * cp * l * M + 2 * π * cF * l ^ 2 * S =
      l ^ (1 : ℝ) * (-2 * π * cp * M) + l ^ (2 : ℝ) * (2 * π * cF * S) := fun l M S => by
    rw [Real.rpow_one, Real.rpow_two]; ring
  rw [key, key] at e₁ e₂
  obtain ⟨hN, hR⟩ := twoExp_unique (by norm_num) h₁ h₂ hl e₁ e₂
  have hπ := Real.pi_pos.ne'
  constructor
  · have : (-2 * π * cp) * (N - N') = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by simp [hπ, hcp])
    · linarith
  · have : (2 * π * cF) * (R - R') = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by simp [hπ, hcF])
    · linarith

end TwoExponent

section RotationMeasure

/-- Polarimetric datum `Q + iU = exp(2i(χ₀ + λ² ρ))` of a linear source with intrinsic angle `χ₀`
behind a Faraday screen with rotation measure `ρ`. -/
def stokesData (χ₀ ρ l : ℝ) : ℂ := Complex.exp ((2 * (χ₀ + l ^ 2 * ρ) : ℝ) * I)

/-- **The `nπ` ambiguity**: shifting `ρ` by `π / (λ₂² - λ₁²)` (and `χ₀` accordingly) leaves the
data at both wavelengths unchanged. -/
theorem stokesData_ambiguity {l₁ l₂ : ℝ} (hΔ : l₂ ^ 2 - l₁ ^ 2 ≠ 0) (χ₀ ρ : ℝ) :
    stokesData (χ₀ - π * l₁ ^ 2 / (l₂ ^ 2 - l₁ ^ 2)) (ρ + π / (l₂ ^ 2 - l₁ ^ 2)) l₁ =
      stokesData χ₀ ρ l₁ ∧
    stokesData (χ₀ - π * l₁ ^ 2 / (l₂ ^ 2 - l₁ ^ 2)) (ρ + π / (l₂ ^ 2 - l₁ ^ 2)) l₂ =
      stokesData χ₀ ρ l₂ := by
  unfold stokesData
  constructor
  · congr 3; field_simp; ring
  · rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨1, ?_⟩
    have : 2 * (χ₀ - π * l₁ ^ 2 / (l₂ ^ 2 - l₁ ^ 2) + l₂ ^ 2 * (ρ + π / (l₂ ^ 2 - l₁ ^ 2))) =
        2 * (χ₀ + l₂ ^ 2 * ρ) + 2 * π := by field_simp; ring
    rw [this]; push_cast; ring

/-- **Uniqueness below the ambiguity threshold**: if `|ρ|, |ρ'| ≤ M` with `2 M |λ₂² - λ₁²| < π`,
data at `λ₁, λ₂` determine `ρ` and the intrinsic angle modulo `π`. -/
theorem stokesData_unique {l₁ l₂ M χ₀ ρ χ₀' ρ' : ℝ} (hΔ : l₂ ^ 2 - l₁ ^ 2 ≠ 0)
    (hM : 2 * M * |l₂ ^ 2 - l₁ ^ 2| < π) (hρ : |ρ| ≤ M) (hρ' : |ρ'| ≤ M)
    (e₁ : stokesData χ₀ ρ l₁ = stokesData χ₀' ρ' l₁)
    (e₂ : stokesData χ₀ ρ l₂ = stokesData χ₀' ρ' l₂) :
    ρ = ρ' ∧ Complex.exp ((2 * χ₀ : ℝ) * I) = Complex.exp ((2 * χ₀' : ℝ) * I) := by
  unfold stokesData at e₁ e₂
  rw [Complex.exp_eq_exp_iff_exists_int] at e₁ e₂
  obtain ⟨n₁, h₁⟩ := e₁
  obtain ⟨n₂, h₂⟩ := e₂
  have key : ∀ (A B : ℝ) (n : ℤ), (A : ℂ) * I = B * I + n * (2 * π * I) →
      A = B + n * (2 * π) := by
    intro A B n h
    have : (A : ℂ) = ((B + n * (2 * π) : ℝ) : ℂ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero; rw [h]; push_cast; ring
    exact_mod_cast this
  have r₁ := key _ _ _ h₁
  have r₂ := key _ _ _ h₂
  have hdiff : (l₂ ^ 2 - l₁ ^ 2) * (ρ - ρ') = ((n₂ - n₁ : ℤ) : ℝ) * π := by
    push_cast; linarith
  have hb : |(l₂ ^ 2 - l₁ ^ 2) * (ρ - ρ')| < π := by
    rw [abs_mul]
    calc |l₂ ^ 2 - l₁ ^ 2| * |ρ - ρ'| ≤ |l₂ ^ 2 - l₁ ^ 2| * (2 * M) := by
          gcongr; calc |ρ - ρ'| ≤ |ρ| + |ρ'| := abs_sub _ _
            _ ≤ 2 * M := by linarith
      _ < π := by linarith
  have hn : n₂ - n₁ = 0 := by
    rw [hdiff, abs_mul, abs_of_pos Real.pi_pos] at hb
    have : |((n₂ - n₁ : ℤ) : ℝ)| < 1 := by
      by_contra h; nlinarith [Real.pi_pos, not_lt.1 h]
    rw [← Int.cast_abs] at this
    have : |n₂ - n₁| < 1 := by exact_mod_cast this
    exact Int.abs_lt_one_iff.1 this
  have hρρ : ρ = ρ' := by
    rw [hn, Int.cast_zero, zero_mul] at hdiff
    rcases mul_eq_zero.1 hdiff with h | h
    · exact absurd h hΔ
    · linarith
  refine ⟨hρρ, ?_⟩
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨n₁, ?_⟩
  subst hρρ
  rw [show (2 * χ₀ : ℝ) = 2 * χ₀' + n₁ * (2 * π) by linarith]
  push_cast; ring

/-- **The threshold is sharp**: with `M = π / (2|λ₂² - λ₁²|)` (so `2 M |λ₂² - λ₁²| = π`) two
rotation measures of size `≤ M` are indistinguishable. -/
theorem stokesData_threshold_sharp {l₁ l₂ : ℝ} (hΔ : l₂ ^ 2 - l₁ ^ 2 ≠ 0) :
    ∃ χ₀ ρ χ₀' ρ' : ℝ, |ρ| ≤ π / (2 * |l₂ ^ 2 - l₁ ^ 2|) ∧ |ρ'| ≤ π / (2 * |l₂ ^ 2 - l₁ ^ 2|) ∧
      ρ ≠ ρ' ∧ stokesData χ₀ ρ l₁ = stokesData χ₀' ρ' l₁ ∧
      stokesData χ₀ ρ l₂ = stokesData χ₀' ρ' l₂ := by
  set Δ := l₂ ^ 2 - l₁ ^ 2
  have hA : 0 < |Δ| := abs_pos.2 hΔ
  obtain ⟨a₁, a₂⟩ := stokesData_ambiguity hΔ 0 (-(π / (2 * Δ)))
  have hρ' : -(π / (2 * Δ)) + π / Δ = π / (2 * Δ) := by field_simp; ring
  rw [hρ'] at a₁ a₂
  have hb : |π / (2 * Δ)| = π / (2 * |Δ|) := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two]
  refine ⟨0, -(π / (2 * Δ)), _, π / (2 * Δ), by rw [abs_neg, hb], by rw [hb], ?_,
    a₁.symm, a₂.symm⟩
  intro h
  have : π / (2 * Δ) = 0 := by linarith
  rcases div_eq_zero_iff.1 this with h0 | h0
  · exact Real.pi_pos.ne' h0
  · exact hΔ (by linarith)

/-- The polarimetric datum of the Jones model: a linear source at `χ₀` behind a uniform-index
Faraday path with `k ∫ δn = λ² ρ` gives `stokesData χ₀ ρ λ`. -/
theorem stokesL_linPol_path_eq_stokesData (k : ℝ) {n δn : ℝ → ℝ} (hn : Continuous n)
    (hδ : Continuous δn) (χ₀ s l ρ : ℝ) (hρ : k * ∫ t in (0 : ℝ)..s, δn t = l ^ 2 * ρ) :
    stokesLPath k n δn (linPol χ₀).1 (linPol χ₀).2 s = stokesData χ₀ ρ l := by
  rw [stokesL_linPol_path k hn hδ, hρ, stokesData]
  push_cast; ring_nf

end RotationMeasure

section Tomography

/-- The ray `t ↦ x + t ω` is an isometry for unit `ω`. -/
theorem isometry_ray {ω : E3} (hω : ‖ω‖ = 1) (x : E3) : Isometry fun t : ℝ => x + t • ω :=
  Isometry.of_dist_eq fun s t => by
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hω, mul_one,
      Real.norm_eq_abs]

theorem hasCompactSupport_ray {F : Type*} [NormedAddCommGroup F] {f : E3 → F}
    (hfc : HasCompactSupport f) {ω : E3} (hω : ‖ω‖ = 1) (x : E3) :
    HasCompactSupport fun t : ℝ => f (x + t • ω) :=
  hfc.comp_isClosedEmbedding (isometry_ray hω x).isClosedEmbedding

theorem integrable_ray {F : Type*} [NormedAddCommGroup F] {f : E3 → F} (hf : Continuous f)
    (hfc : HasCompactSupport f) {ω : E3} (hω : ‖ω‖ = 1) (x : E3) :
    Integrable fun t : ℝ => f (x + t • ω) :=
  (hf.comp (continuous_const.add (continuous_id.smul continuous_const))
    ).integrable_of_hasCompactSupport (hasCompactSupport_ray hfc hω x)

/-- Column density `N = ∫ n_e` along the line `x + tω`. -/
def colDensity (ne : E3 → ℝ) (x ω : E3) : ℝ := ∫ t : ℝ, ne (x + t • ω)

/-- Longitudinal ray transform `∫ ⟪W, ω⟫` of a vector field. -/
def lrt (W : E3 → E3) (x ω : E3) : ℝ := ∫ t : ℝ, ⟪W (x + t • ω), ω⟫

/-- Rotation measure `R = ∫ n_e B∥` along the line (`B∥ = ⟪B, ω⟫`). -/
def rotMeasure (ne : E3 → ℝ) (B : E3 → E3) (x ω : E3) : ℝ :=
  ∫ t : ℝ, ne (x + t • ω) * ⟪B (x + t • ω), ω⟫

theorem rotMeasure_eq_lrt (ne : E3 → ℝ) (B : E3 → E3) (x ω : E3) :
    rotMeasure ne B x ω = lrt (fun y => ne y • B y) x ω := by
  simp only [rotMeasure, lrt, real_inner_smul_left]

/-- Excess circular phase over vacuum, cold-plasma model `n - 1 = -c_p λ² n_e`,
`δn = c_F λ³ n_e B∥`, `k = 2π/λ`. -/
def circExcessPhase (cp cF l σ : ℝ) (ne : E3 → ℝ) (B : E3 → E3) (x ω : E3) : ℝ :=
  2 * π / l * ∫ t : ℝ, (-cp * l ^ 2 * ne (x + t • ω) +
    σ * (cF * l ^ 3 * (ne (x + t • ω) * ⟪B (x + t • ω), ω⟫)))

/-- **Line model**: the excess circular phase is `-2π c_p λ N + σ 2π c_F λ² R`. -/
theorem circExcessPhase_eq {cp cF l : ℝ} (hl : l ≠ 0) (σ : ℝ) {ne : E3 → ℝ} {B : E3 → E3}
    (hne : Continuous ne) (hnec : HasCompactSupport ne) (hB : Continuous B) {ω : E3}
    (hω : ‖ω‖ = 1) (x : E3) :
    circExcessPhase cp cF l σ ne B x ω =
      -2 * π * cp * l * colDensity ne x ω + σ * (2 * π * cF * l ^ 2 * rotMeasure ne B x ω) := by
  have i1 := integrable_ray hne hnec hω x
  have hW : Continuous fun y => ne y * ⟪B y, ω⟫ := hne.mul (hB.inner continuous_const)
  have hWc : HasCompactSupport fun y => ne y * ⟪B y, ω⟫ := hnec.mul_right
  have i2 := integrable_ray hW hWc hω x
  unfold circExcessPhase colDensity rotMeasure
  rw [integral_add (i1.const_mul _) ((i2.const_mul _).const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul]
  field_simp

/-- **Both circular phases at one wavelength** separate `N` and `R` exactly. -/
theorem dualCircular_line {cp cF l : ℝ} (hcp : cp ≠ 0) (hcF : cF ≠ 0) (hl : l ≠ 0)
    {ne : E3 → ℝ} {B : E3 → E3} (hne : Continuous ne) (hnec : HasCompactSupport ne)
    (hB : Continuous B) {ω : E3} (hω : ‖ω‖ = 1) (x : E3) :
    colDensity ne x ω = -(circExcessPhase cp cF l 1 ne B x ω +
        circExcessPhase cp cF l (-1) ne B x ω) / (4 * π * cp * l) ∧
    rotMeasure ne B x ω = (circExcessPhase cp cF l 1 ne B x ω -
        circExcessPhase cp cF l (-1) ne B x ω) / (4 * π * cF * l ^ 2) := by
  rw [circExcessPhase_eq hl 1 hne hnec hB hω x, circExcessPhase_eq hl (-1) hne hnec hB hω x]
  have hπ := Real.pi_pos.ne'
  constructor <;> field_simp <;> ring

/-- **One circular phase at two wavelengths** separates `N` and `R` exactly. -/
theorem dualFrequency_line {cp cF l₁ l₂ : ℝ} (hcp : cp ≠ 0) (hcF : cF ≠ 0) (h₁ : 0 < l₁)
    (h₂ : 0 < l₂) (hl : l₁ ≠ l₂) {ne ne' : E3 → ℝ} {B B' : E3 → E3} (hne : Continuous ne)
    (hnec : HasCompactSupport ne) (hB : Continuous B) (hne' : Continuous ne')
    (hnec' : HasCompactSupport ne') (hB' : Continuous B') {ω : E3} (hω : ‖ω‖ = 1) (x : E3)
    (e₁ : circExcessPhase cp cF l₁ 1 ne B x ω = circExcessPhase cp cF l₁ 1 ne' B' x ω)
    (e₂ : circExcessPhase cp cF l₂ 1 ne B x ω = circExcessPhase cp cF l₂ 1 ne' B' x ω) :
    colDensity ne x ω = colDensity ne' x ω ∧ rotMeasure ne B x ω = rotMeasure ne' B' x ω := by
  rw [circExcessPhase_eq h₁.ne' 1 hne hnec hB hω x,
    circExcessPhase_eq h₁.ne' 1 hne' hnec' hB' hω x, one_mul, one_mul] at e₁
  rw [circExcessPhase_eq h₂.ne' 1 hne hnec hB hω x,
    circExcessPhase_eq h₂.ne' 1 hne' hnec' hB' hω x, one_mul, one_mul] at e₂
  exact coldPlasma_unique hcp hcF h₁ h₂ hl e₁ e₂

theorem colDensity_eq_xray (ne : E3 → ℝ) (x ω : E3) :
    (colDensity ne x ω : ℂ) = xray (fun y => (ne y : ℂ)) ω x := by
  rw [colDensity, xray, integral_complex_ofReal]

/-- **Electron density from column densities** (Fourier slice, Track O4 #641). -/
theorem ne_eq_of_colDensity_eq {ne ne' : E3 → ℝ} (hne : Continuous ne)
    (hnec : HasCompactSupport ne) (hne' : Continuous ne') (hnec' : HasCompactSupport ne')
    (h : ∀ ω : E3, ‖ω‖ = 1 → ∀ x, colDensity ne x ω = colDensity ne' x ω) : ne = ne' := by
  have hc : (fun y => (ne y : ℂ)) = fun y => (ne' y : ℂ) := by
    refine eq_of_xray_eq (Complex.continuous_ofReal.comp hne)
      (hnec.comp_left Complex.ofReal_zero) (Complex.continuous_ofReal.comp hne')
      (hnec'.comp_left Complex.ofReal_zero) 0 fun ω hω _ => funext fun x => ?_
    rw [← colDensity_eq_xray, ← colDensity_eq_xray, h ω hω x]
  funext y
  exact_mod_cast congrFun hc y

theorem hasCompactSupport_fderiv_apply {φ : E3 → ℝ} (hφc : HasCompactSupport φ) (ω : E3) :
    HasCompactSupport fun y => fderiv ℝ φ y ω :=
  (hφc.fderiv (𝕜 := ℝ)).mono fun y hy h0 => hy (by simp only [h0, zero_apply])

/-- Along a ray, `∫ dφ(x + tω) ω dt = 0` for compactly supported `C¹` `φ`. -/
theorem integral_fderiv_ray {φ : E3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    {ω : E3} (hω : ‖ω‖ = 1) (x : E3) : ∫ t : ℝ, fderiv ℝ φ (x + t • ω) ω = 0 := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t => φ (x + t • ω)) (fderiv ℝ φ (x + t • ω) ω) t := by
    intro t
    have hl : HasDerivAt (fun t : ℝ => x + t • ω) ω t := by
      simpa using ((hasDerivAt_id t).smul_const ω).const_add x
    exact ((hφ.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t hl
  have hg : Continuous fun t : ℝ => fderiv ℝ φ (x + t • ω) ω :=
    ((hφ.continuous_fderiv one_ne_zero).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hgc : HasCompactSupport fun t : ℝ => fderiv ℝ φ (x + t • ω) ω :=
    hasCompactSupport_ray (hasCompactSupport_fderiv_apply hφc ω) hω x
  have hz := (hasCompactSupport_ray hφc hω x).is_zero_at_infty
  have := integral_of_hasDerivAt_of_tendsto hd (hg.integrable_of_hasCompactSupport hgc)
    (hz.mono_left atBot_le_cocompact) (hz.mono_left atTop_le_cocompact)
  simpa using this

theorem inner_gradient_eq_fderiv (φ : E3 → ℝ) (y ω : E3) : ⟪gradient φ y, ω⟫ = fderiv ℝ φ y ω := by
  simp [gradient, InnerProductSpace.toDual_symm_apply]

/-- **Gauge obstruction**: the longitudinal ray transform cannot see gradients of compactly
supported `C¹` potentials. -/
theorem lrt_add_gradient {W : E3 → E3} (hW : Continuous W) (hWc : HasCompactSupport W)
    {φ : E3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) {ω : E3} (hω : ‖ω‖ = 1)
    (x : E3) : lrt (fun y => W y + gradient φ y) x ω = lrt W x ω := by
  have iW : Integrable fun t : ℝ => ⟪W (x + t • ω), ω⟫ :=
    integrable_ray (f := fun y => ⟪W y, ω⟫) (hW.inner continuous_const)
      (hWc.comp_left (g := fun v => ⟪v, ω⟫) (by simp)) hω x
  have hg : Continuous fun t : ℝ => fderiv ℝ φ (x + t • ω) ω :=
    ((hφ.continuous_fderiv one_ne_zero).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have iG : Integrable fun t : ℝ => fderiv ℝ φ (x + t • ω) ω :=
    hg.integrable_of_hasCompactSupport
      (hasCompactSupport_ray (hasCompactSupport_fderiv_apply hφc ω) hω x)
  unfold lrt
  simp only [inner_add_left, inner_gradient_eq_fderiv]
  rw [integral_add iW iG, integral_fderiv_ray hφ hφc hω x, add_zero]

/-- **The longitudinal transform has a nontrivial kernel**: a nonzero gradient field with zero
data on every line. -/
theorem exists_ne_lrt_eq : ∃ G : E3 → E3, Continuous G ∧ HasCompactSupport G ∧ G ≠ 0 ∧
    ∀ ω : E3, ‖ω‖ = 1 → ∀ x, lrt G x ω = 0 := by
  let f : ContDiffBump (0 : E3) := ⟨1, 2, one_pos, one_lt_two⟩
  have hφ1 : ContDiff ℝ 1 f := f.contDiff
  have hφc : HasCompactSupport f := f.hasCompactSupport
  refine ⟨fun y => gradient f y, ?_, ?_, ?_, fun ω hω x => ?_⟩
  · have : (fun y => gradient (⇑f) y) =
        fun y => (InnerProductSpace.toDual ℝ E3).symm (fderiv ℝ f y) := rfl
    rw [this]
    exact (InnerProductSpace.toDual ℝ E3).symm.continuous.comp (hφ1.continuous_fderiv one_ne_zero)
  · have : (fun y => gradient (⇑f) y) =
        fun y => (InnerProductSpace.toDual ℝ E3).symm (fderiv ℝ f y) := rfl
    rw [this]
    exact (hφc.fderiv (𝕜 := ℝ)).comp_left (by simp)
  · intro h0
    have hfd : ∀ y, fderiv ℝ f y = 0 := fun y => by
      have := congrFun h0 y
      simp only [Pi.zero_apply] at this
      have e : fderiv ℝ f y = InnerProductSpace.toDual ℝ E3 (gradient f y) := by simp [gradient]
      rw [e, this, map_zero]
    have hc := is_const_of_fderiv_eq_zero (hφ1.differentiable one_ne_zero) hfd
    let y : E3 := EuclideanSpace.single 0 3
    have h1 : f (0 : E3) = 1 := f.one_of_mem_closedBall (by simp [f])
    have h2 : f y = 0 := f.zero_of_le_dist (by simp [f, y]; norm_num)
    have := hc y 0
    rw [h1, h2] at this
    norm_num at this
  · have := lrt_add_gradient (W := 0) continuous_const HasCompactSupport.zero hφ1 hφc hω x
    simp only [Pi.zero_apply, zero_add] at this
    rw [this]
    simp [lrt]

/-- **Transverse Fourier components from rotation measures**: equal longitudinal data on all
lines force `𝓕⟪W, ω⟫(ξ) = 𝓕⟪W', ω⟫(ξ)` for every unit `ω ⊥ ξ` (Fourier slice, Track O4 #641). -/
theorem fourier_inner_eq_of_lrt_eq {W W' : E3 → E3} (hW : Continuous W)
    (hWc : HasCompactSupport W) (hW' : Continuous W') (hWc' : HasCompactSupport W')
    (h : ∀ ω : E3, ‖ω‖ = 1 → ∀ x, lrt W x ω = lrt W' x ω) {ξ ω : E3} (hω : ‖ω‖ = 1)
    (hξ : ⟪ω, ξ⟫ = 0) :
    𝓕 (fun y => ((⟪W y, ω⟫ : ℝ) : ℂ)) ξ = 𝓕 (fun y => ((⟪W' y, ω⟫ : ℝ) : ℂ)) ξ := by
  have hV : ∀ {U : E3 → E3}, Continuous U → HasCompactSupport U →
      Continuous (fun y => ((⟪U y, ω⟫ : ℝ) : ℂ)) ∧
      HasCompactSupport (fun y => ((⟪U y, ω⟫ : ℝ) : ℂ)) := fun hU hUc =>
    ⟨Complex.continuous_ofReal.comp (hU.inner continuous_const),
      hUc.comp_left (g := fun v => ((⟪v, ω⟫ : ℝ) : ℂ)) (by simp)⟩
  obtain ⟨c, cc⟩ := hV hW hWc
  obtain ⟨c', cc'⟩ := hV hW' hWc'
  rw [fourier_eq_slab_xray c cc hω hξ, fourier_eq_slab_xray c' cc' hω hξ]
  have hx : ∀ (U : E3 → E3) (x : E3),
      xray (fun y => ((⟪U y, ω⟫ : ℝ) : ℂ)) ω x = (lrt U x ω : ℂ) := by
    intro U x; rw [xray, lrt, integral_complex_ofReal]
  have e : xray (fun y => ((⟪W y, ω⟫ : ℝ) : ℂ)) ω = xray (fun y => ((⟪W' y, ω⟫ : ℝ) : ℂ)) ω :=
    funext fun x => by rw [hx, hx, h ω hω x]
  rw [e]

/-- **Faraday rotation polarimetric tomography in `ℝ³`** (cold-plasma, straight-ray model). For
continuous compactly supported electron densities `n_e, n_e'` and continuous fields `B, B'`:
1. one circular excess phase at two distinct wavelengths separates column density and rotation
   measure on each line;
2. equal single-circular data at two wavelengths on all lines determine `n_e`;
3. ... and determine the transverse Fourier components of `n_e B`;
4. polarimetric (Stokes) data never see the isotropic index;
5. rotation-measure data are blind to adding any compactly supported `C¹` gradient to `n_e B`. -/
theorem faradayRotationPolarimetricTomography3D {cp cF l₁ l₂ : ℝ} (hcp : cp ≠ 0)
    (hcF : cF ≠ 0) (h₁ : 0 < l₁) (h₂ : 0 < l₂) (hl : l₁ ≠ l₂) {ne ne' : E3 → ℝ}
    {B B' : E3 → E3} (hne : Continuous ne) (hnec : HasCompactSupport ne) (hB : Continuous B)
    (hne' : Continuous ne') (hnec' : HasCompactSupport ne') (hB' : Continuous B')
    (hdata : ∀ ω : E3, ‖ω‖ = 1 → ∀ x,
      circExcessPhase cp cF l₁ 1 ne B x ω = circExcessPhase cp cF l₁ 1 ne' B' x ω ∧
      circExcessPhase cp cF l₂ 1 ne B x ω = circExcessPhase cp cF l₂ 1 ne' B' x ω) :
    ne = ne' ∧
    (∀ ξ ω : E3, ‖ω‖ = 1 → ⟪ω, ξ⟫ = 0 →
      𝓕 (fun y => ((⟪ne y • B y, ω⟫ : ℝ) : ℂ)) ξ =
        𝓕 (fun y => ((⟪ne' y • B' y, ω⟫ : ℝ) : ℂ)) ξ) ∧
    (∀ (k : ℝ) (n m δn : ℝ → ℝ), Continuous n → Continuous m → Continuous δn →
      ∀ (a b : ℂ) (s : ℝ), stokesLPath k n δn a b s = stokesLPath k m δn a b s) ∧
    (∀ φ : E3 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∀ ω : E3, ‖ω‖ = 1 → ∀ x,
      lrt (fun y => ne y • B y + gradient φ y) x ω = rotMeasure ne B x ω) := by
  have hline := fun ω (hω : ‖ω‖ = 1) x =>
    dualFrequency_line hcp hcF h₁ h₂ hl hne hnec hB hne' hnec' hB' hω x
      (hdata ω hω x).1 (hdata ω hω x).2
  have hW : Continuous fun y => ne y • B y := hne.smul hB
  have hWc : HasCompactSupport fun y => ne y • B y := hnec.smul_right
  refine ⟨ne_eq_of_colDensity_eq hne hnec hne' hnec' fun ω hω x => (hline ω hω x).1,
    fun ξ ω hω hξ => fourier_inner_eq_of_lrt_eq hW hWc (hne'.smul hB') hnec'.smul_right
      (fun ω hω x => by
        have := (hline ω hω x).2; rwa [rotMeasure_eq_lrt, rotMeasure_eq_lrt] at this)
      hω hξ,
    fun k n m δn hn hm hδ a b s => (stokes_path_indep_index k hn hm hδ a b s).1,
    fun φ hφ hφc ω hω x => by
      rw [rotMeasure_eq_lrt]; exact lrt_add_gradient hW hWc hφ hφc hω x⟩

end Tomography

end MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D
