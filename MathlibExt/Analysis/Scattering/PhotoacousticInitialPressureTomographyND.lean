/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Photoacoustic Initial-Pressure Tomography in `ℝᵈ`

Track O, rung O1. Photoacoustic (optoacoustic) tomography: a short light pulse deposits the
initial pressure `p₀ = Γ μₐ Φ` (Grüneisen coefficient × absorption × fluence), which then
propagates by the wave equation `∂ₜ²u = c² Δu`, `u(0) = p₀`, `∂ₜu(0) = 0`, and the inverse
problem is to recover `p₀` (and from it `μₐ`) from the acoustic field.

We work on `ℝᵈ = EuclideanSpace ℝ (Fin d)` with Mathlib's Fourier transform
`𝓕 f(ξ) = ∫ e^{-2πi⟨x,ξ⟩} f(x) dx`, under which `c² Δ` has symbol `-ω(ξ)²`,
`ω(ξ) = 2π c ‖ξ‖` (`freq`).

## Main results (every `d`, in particular every `d ≥ 3`)

1. **Spatial-to-Fourier link** (`fourier_laplacian_apply`, `fourier_waveOperator_apply`): for
   Schwartz `f`, `𝓕(Δ f)(ξ) = -(2π)²‖ξ‖² 𝓕 f(ξ)` and `𝓕(c² Δ f)(ξ) = -ω(ξ)² 𝓕 f(ξ)`.
2. **Fourier-side solution and its uniqueness** (`hasDerivAt_mode`, `hasDerivAt_modeDeriv`,
   `mode_unique`, `waveHat_solves`, `waveHat_unique`): `p̂(ξ,t) = cos(ω(ξ) t) p̂₀(ξ)` solves
   `∂ₜ²p̂ = -c²(2π)²‖ξ‖² p̂`, `p̂(0) = p̂₀`, `∂ₜp̂(0) = 0`, and is the **only** solution (Picard–
   Lindelöf uniqueness on `ℂ × ℂ`).
3. **Energy** (`mode_energy`, `energy_conserved`, `mode_pythag`): per mode
   `|∂ₜp̂|² + ω²|p̂|² = ω²|p̂₀|²` for every solution; `|cos(ωt)a|² + |sin(ωt)a|² = |a|²`.
4. **`L²` identities via Plancherel** (`norm_sq_eq_integral`, `plancherel`,
   `integral_mode_sq_add`, `integral_mode_sq_le`, `l2_two_data_identity`, `l2_forward_le`):
   for `L²` data `‖p₀ - q₀‖² = ‖cos(ωt)𝓕(p₀-q₀)‖² + ‖sin(ωt)𝓕(p₀-q₀)‖²` (exact `L²`
   stability of the two-component time-`t` data `(p(t), (-Δ)^{-1/2} c⁻¹ ∂ₜp(t))`), and the
   single-time forward map is an `L²` contraction.
5. **Recovery.**
   * Two data at one time (`recon2`, `recon2_exact`): `p̂₀ = cos(ωt) P - sin(ωt)/ω · Q`.
   * Single time loses modes (`mode_eq_zero_of_cos`, `exists_lost_mode`): for every `t > 0`,
     `c > 0`, `d ≥ 1` there is `ξ ≠ 0` whose mode is identically zero at time `t`.
   * Time reversal on `[0, T]` (`trDenom`, `trRecon`, `trRecon_exact`, `trDenom_ge`,
     `norm_trRecon_sub_le`): `p̂₀ = (∫₀^T cos(ωt) p̂(t) dt) / D(ω,T)`, `D ≥ T/4`, and data noise
     `δ` moves each mode by at most `4δ`.
   * Spatial inversion (`photoacoustic_inversion`, `inversion_of_solution`): for continuous
     integrable `p₀` with integrable `𝓕 p₀`, `p₀ = 𝓕⁻(ξ ↦ trRecon(ω(ξ), T, U(ξ, ·)))` for
     **every** solution `U` of the Fourier-side problem.
   * **`L²` noise stability** (`integral_trRecon_sub_sq_le`, `l2_stability`): if the data of each
     mode is perturbed by at most `η(ξ)` on `[0, T]` with `η ∈ L²`, then the reconstruction `g`
     satisfies `‖g - p₀‖_{L²}² ≤ 16 ‖η‖_{L²}²`.
6. **The source model `p₀ = Γ μₐ Φ`** (`initialPressure`, `initialPressure_scale_gamma`,
   `initialPressure_scale_fluence`, `not_injective_gamma_absorption`,
   `not_injective_absorption_fluence`, `absorption_eq`, `absorption_unique`):
   `(Γ, μₐ) ↦ (sΓ, μₐ/s)` and `(μₐ, Φ) ↦ (sμₐ, Φ/s)` leave `p₀` unchanged, so `μₐ` is **not**
   identifiable from `p₀` unless `Γ` and `Φ` are known; with them known and nonzero,
   `μₐ = p₀ / (Γ Φ)` is unique.
7. **Capstone** (`photoacoustic_tomography`): with known nonvanishing `Γ`, `Φ`, the absorption is
   recovered in closed form from any Fourier-side solution on `[0, T]`.

## Scope (stated plainly)

* **Data.** Recovery uses the full-space field (all of `ℝᵈ`, equivalently all Fourier modes) on
  `[0, T]` or the pair `(p, ∂ₜp)` at one time. Data on a measurement surface (sphere, plane,
  cylinder) is **NOT treated**: the universal back-projection formula (Xu–Wang, Finch–Patch–Rakesh,
  Kunyansky) and Kunyansky's Fourier–Bessel series inversion are **NOT proved**. Spherical means
  with centres in all of `ℝ³` are Track I1 (PR #602, not on `main`).
* **PDE.** The wave equation is solved on the Fourier side (mode by mode), linked to the spatial
  operator only through `𝓕(c²Δf) = -ω² 𝓕 f` for Schwartz `f`. A spatial classical or
  distributional solution `u(·,t) = 𝓕⁻(cos(ωt) 𝓕 p₀)` is **NOT constructed** (that needs
  `ξ ↦ cos(2πct‖ξ‖)` as a temperate-growth multiplier).
* **Single-time `L²` instability** (no bounded inverse of `p₀ ↦ p(·,t)`) is **NOT proved**; only
  the pointwise loss of the modes on the spheres `cos(ωt) = 0` is.
* `d ≥ 3` is not needed: every statement holds for all `d` (some need `d ≥ 1`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Complex FourierTransform

namespace MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND

/-- `ℝᵈ` as a Euclidean space. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Section 1: Frequencies and the spatial-to-Fourier link -/

/-- Angular frequency of the Fourier mode `ξ` at sound speed `c`: `ω(ξ) = 2π c ‖ξ‖`. -/
def freq {d : ℕ} (c : ℝ) (ξ : E d) : ℝ := 2 * Real.pi * c * ‖ξ‖

/-- `ω(ξ)² = c² · (2π)²‖ξ‖²`, i.e. `-ω²` is `c²` times the Fourier symbol of `Δ`. -/
theorem freq_sq {d : ℕ} (c : ℝ) (ξ : E d) :
    freq c ξ ^ 2 = c ^ 2 * ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) := by
  unfold freq; ring

/-- `ω(ξ) ≥ 0` for `c ≥ 0`. -/
theorem freq_nonneg {d : ℕ} {c : ℝ} (hc : 0 ≤ c) (ξ : E d) : 0 ≤ freq c ξ := by
  unfold freq; positivity

/-- For `c > 0`, `ω(ξ) = 0` only at `ξ = 0`. -/
theorem freq_eq_zero_iff {d : ℕ} {c : ℝ} (hc : 0 < c) (ξ : E d) : freq c ξ = 0 ↔ ξ = 0 := by
  simp [freq, Real.pi_ne_zero, hc.ne']

open Laplacian in
/-- **Fourier symbol of the Laplacian** (Schwartz functions, every `d`):
`𝓕(Δ f)(ξ) = -(2π)²‖ξ‖² 𝓕 f(ξ)`. -/
theorem fourier_laplacian_apply {d : ℕ} (f : SchwartzMap (E d) ℂ) (ξ : E d) :
    𝓕 (Δ f) ξ = -(((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * 𝓕 f ξ := by
  have hg : (fun x : E d => ‖x‖ ^ 2).HasTemperateGrowth := by fun_prop
  rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM, FourierTransform.fourier_smul,
    SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq]
  rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg]
  rw [Complex.real_smul, Complex.real_smul]
  push_cast; ring

open Laplacian in
/-- **Fourier form of the wave operator**: `𝓕(c² Δ f)(ξ) = -ω(ξ)² 𝓕 f(ξ)`, so the spatial wave
equation `∂ₜ²u = c²Δu` becomes the mode equation `∂ₜ²û = -ω² û`. -/
theorem fourier_waveOperator_apply {d : ℕ} (c : ℝ) (f : SchwartzMap (E d) ℂ) (ξ : E d) :
    𝓕 ((c ^ 2 : ℝ) • Δ f) ξ = -((freq c ξ ^ 2 : ℝ) : ℂ) * 𝓕 f ξ := by
  rw [FourierTransform.fourier_smul, smul_apply, fourier_laplacian_apply, freq_sq,
    Complex.real_smul]
  push_cast; ring

/-! ### Section 2: The Fourier-side initial value problem -/

/-- The mode `cos(ωt) a` (the solution with initial value `a` and zero initial velocity). -/
def mode (ω t : ℝ) (a : ℂ) : ℂ := (Real.cos (ω * t) : ℂ) * a

/-- The companion mode `sin(ωt) a`. -/
def modeSin (ω t : ℝ) (a : ℂ) : ℂ := (Real.sin (ω * t) : ℂ) * a

/-- The time derivative `-ω sin(ωt) a` of `mode`. -/
def modeDeriv (ω t : ℝ) (a : ℂ) : ℂ := -(ω : ℂ) * modeSin ω t a

/-- `mode ω 0 a = a`. -/
theorem mode_zero (ω : ℝ) (a : ℂ) : mode ω 0 a = a := by simp [mode]

/-- `modeDeriv ω 0 a = 0`. -/
theorem modeDeriv_zero (ω : ℝ) (a : ℂ) : modeDeriv ω 0 a = 0 := by simp [modeDeriv, modeSin]

/-- `∂ₜ mode = modeDeriv`. -/
theorem hasDerivAt_mode (ω t : ℝ) (a : ℂ) :
    HasDerivAt (fun s => mode ω s a) (modeDeriv ω t a) t := by
  have h1 : HasDerivAt (fun s => ω * s) ω t := by simpa using (hasDerivAt_id t).const_mul ω
  have h := (h1.cos.ofReal_comp).mul_const a
  refine h.congr_deriv ?_
  simp only [modeDeriv, modeSin]; push_cast; ring

/-- `∂ₜ modeDeriv = -ω² mode`. -/
theorem hasDerivAt_modeDeriv (ω t : ℝ) (a : ℂ) :
    HasDerivAt (fun s => modeDeriv ω s a) (-((ω ^ 2 : ℝ) : ℂ) * mode ω t a) t := by
  have h1 : HasDerivAt (fun s => ω * s) ω t := by simpa using (hasDerivAt_id t).const_mul ω
  have h := ((h1.sin.ofReal_comp).mul_const a).const_mul (-(ω : ℂ))
  refine h.congr_deriv ?_
  simp only [mode]; push_cast; ring

/-- **Uniqueness of the mode solution**: any `y` with `y' = v`, `v' = -ω² y`, `y(0) = a`,
`v(0) = 0` is `y = cos(ω·) a` (Picard–Lindelöf uniqueness for the first-order system on
`ℂ × ℂ`). -/
theorem mode_unique {ω : ℝ} {a : ℂ} {y v : ℝ → ℂ}
    (hy : ∀ t, HasDerivAt y (v t) t)
    (hv : ∀ t, HasDerivAt v (-((ω ^ 2 : ℝ) : ℂ) * y t) t)
    (h0 : y 0 = a) (h1 : v 0 = 0) (t : ℝ) :
    y t = mode ω t a ∧ v t = modeDeriv ω t a := by
  let L : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).prod ((-(ω ^ 2)) • ContinuousLinearMap.fst ℝ ℂ ℂ)
  have hL : ∀ p : ℂ × ℂ, L p = (p.2, -((ω ^ 2 : ℝ) : ℂ) * p.1) := by
    intro p
    refine Prod.ext rfl ?_
    simp [L, Complex.real_smul]
  have key := ODE_solution_unique_univ (v := fun _ => L) (s := fun _ => Set.univ) (t₀ := 0)
    (f := fun t => (y t, v t)) (g := fun t => (mode ω t a, modeDeriv ω t a))
    (fun _ => L.lipschitzWith.lipschitzOnWith)
    (fun t => ⟨by
      change HasDerivAt _ (L (y t, v t)) t
      rw [hL]; exact (hy t).prodMk (hv t), Set.mem_univ _⟩)
    (fun t => ⟨by
      change HasDerivAt _ (L (mode ω t a, modeDeriv ω t a)) t
      rw [hL]; exact (hasDerivAt_mode ω t a).prodMk (hasDerivAt_modeDeriv ω t a),
      Set.mem_univ _⟩)
    (by simp [h0, h1, mode_zero, modeDeriv_zero])
  have h := congrFun key t
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- The Fourier-side photoacoustic field `p̂(ξ,t) = cos(ω(ξ) t) p̂₀(ξ)`. -/
def waveHat {d : ℕ} (c : ℝ) (F : E d → ℂ) (ξ : E d) (t : ℝ) : ℂ := mode (freq c ξ) t (F ξ)

/-- **`waveHat` solves the Fourier-side photoacoustic problem**: `∂ₜ p̂ = ∂ₜp̂`,
`∂ₜ(∂ₜ p̂) = -c²(2π)²‖ξ‖² p̂`, `p̂(0) = F`, `∂ₜp̂(0) = 0`. -/
theorem waveHat_solves {d : ℕ} (c : ℝ) (F : E d → ℂ) :
    (∀ ξ t, HasDerivAt (waveHat c F ξ) (modeDeriv (freq c ξ) t (F ξ)) t) ∧
    (∀ ξ t, HasDerivAt (fun s => modeDeriv (freq c ξ) s (F ξ))
      (-((c ^ 2 * ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * waveHat c F ξ t) t) ∧
    (∀ ξ, waveHat c F ξ 0 = F ξ) ∧ (∀ ξ, modeDeriv (freq c ξ) 0 (F ξ) = 0) := by
  refine ⟨fun ξ t => hasDerivAt_mode _ t _, fun ξ t => ?_, fun ξ => mode_zero _ _,
    fun ξ => modeDeriv_zero _ _⟩
  rw [← freq_sq]
  exact hasDerivAt_modeDeriv _ t _

/-- **Uniqueness for the Fourier-side photoacoustic problem**: every family `U(ξ, ·)` solving
`∂ₜ²U = -c²(2π)²‖ξ‖² U`, `U(ξ,0) = F(ξ)`, `∂ₜU(ξ,0) = 0` equals `waveHat c F`. -/
theorem waveHat_unique {d : ℕ} {c : ℝ} {F : E d → ℂ} {U U' : E d → ℝ → ℂ}
    (hU : ∀ ξ t, HasDerivAt (U ξ) (U' ξ t) t)
    (hU' : ∀ ξ t, HasDerivAt (U' ξ)
      (-((c ^ 2 * ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * U ξ t) t)
    (h0 : ∀ ξ, U ξ 0 = F ξ) (h1 : ∀ ξ, U' ξ 0 = 0) : U = waveHat c F := by
  funext ξ t
  have hU'' : ∀ t, HasDerivAt (U' ξ) (-((freq c ξ ^ 2 : ℝ) : ℂ) * U ξ t) t := by
    intro t; rw [freq_sq]; exact hU' ξ t
  exact (mode_unique (hU ξ) hU'' (h0 ξ) (h1 ξ) t).1

/-! ### Section 3: Energy -/

/-- **Mode energy**: `|∂ₜp̂|² + ω²|p̂|² = ω²|p̂₀|²`. -/
theorem mode_energy (ω t : ℝ) (a : ℂ) :
    ‖modeDeriv ω t a‖ ^ 2 + ω ^ 2 * ‖mode ω t a‖ ^ 2 = ω ^ 2 * ‖a‖ ^ 2 := by
  simp only [modeDeriv, modeSin, mode, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs]
  linear_combination (ω ^ 2 * ‖a‖ ^ 2) * Real.sin_sq_add_cos_sq (ω * t)

/-- **Energy conservation for every solution** with zero initial velocity:
`|y'(t)|² + ω²|y(t)|² = ω²|y(0)|²`. -/
theorem energy_conserved {ω : ℝ} {y v : ℝ → ℂ}
    (hy : ∀ t, HasDerivAt y (v t) t)
    (hv : ∀ t, HasDerivAt v (-((ω ^ 2 : ℝ) : ℂ) * y t) t)
    (h1 : v 0 = 0) (t : ℝ) :
    ‖v t‖ ^ 2 + ω ^ 2 * ‖y t‖ ^ 2 = ω ^ 2 * ‖y 0‖ ^ 2 := by
  obtain ⟨hyt, hvt⟩ := mode_unique hy hv rfl h1 t
  rw [hyt, hvt, mode_energy]

/-- `|cos(ωt) a|² + |sin(ωt) a|² = |a|²`. -/
theorem mode_pythag (ω t : ℝ) (a : ℂ) :
    ‖mode ω t a‖ ^ 2 + ‖modeSin ω t a‖ ^ 2 = ‖a‖ ^ 2 := by
  simp only [modeSin, mode, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  linear_combination (‖a‖ ^ 2) * Real.cos_sq_add_sin_sq (ω * t)

/-! ### Section 4: `L²` identities (Plancherel) -/

/-- `‖f‖²_{L²} = ∫ ‖f‖²`. -/
theorem norm_sq_eq_integral {d : ℕ} (f : Lp ℂ 2 (volume : Measure (E d))) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  apply Complex.ofReal_injective
  have h := MeasureTheory.L2.inner_def (𝕜 := ℂ) f f
  simp_rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at h
  rw [← integral_complex_ofReal]
  exact_mod_cast h

/-- **Plancherel** in integral form: `∫ ‖𝓕 f‖² = ∫ ‖f‖²` for `f ∈ L²(ℝᵈ)`. -/
theorem plancherel {d : ℕ} (f : Lp ℂ 2 (volume : Measure (E d))) :
    ∫ ξ, ‖(𝓕 f : Lp ℂ 2 (volume : Measure (E d))) ξ‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [← norm_sq_eq_integral, ← norm_sq_eq_integral, Lp.norm_fourier_eq]

/-- `‖cos(ωt) a‖² = cos²(ωt)‖a‖²`. -/
theorem norm_mode_sq (ω t : ℝ) (a : ℂ) : ‖mode ω t a‖ ^ 2 = Real.cos (ω * t) ^ 2 * ‖a‖ ^ 2 := by
  rw [mode, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- `‖sin(ωt) a‖² = sin²(ωt)‖a‖²`. -/
theorem norm_modeSin_sq (ω t : ℝ) (a : ℂ) :
    ‖modeSin ω t a‖ ^ 2 = Real.sin (ω * t) ^ 2 * ‖a‖ ^ 2 := by
  rw [modeSin, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- **Modal Pythagoras in `L²`**: `‖cos(ωt)F‖² + ‖sin(ωt)F‖² = ‖F‖²` for `F ∈ L²`. -/
theorem integral_mode_sq_add {d : ℕ} (c t : ℝ) {F : E d → ℂ}
    (h : Integrable fun ξ => ‖F ξ‖ ^ 2) :
    (∫ ξ, ‖mode (freq c ξ) t (F ξ)‖ ^ 2) + (∫ ξ, ‖modeSin (freq c ξ) t (F ξ)‖ ^ 2) =
      ∫ ξ, ‖F ξ‖ ^ 2 := by
  have hcos : Continuous fun ξ : E d => Real.cos (freq c ξ * t) ^ 2 := by
    unfold freq; fun_prop
  have hsin : Continuous fun ξ : E d => Real.sin (freq c ξ * t) ^ 2 := by
    unfold freq; fun_prop
  have i1 : Integrable fun ξ => Real.cos (freq c ξ * t) ^ 2 * ‖F ξ‖ ^ 2 :=
    h.mono' (hcos.aestronglyMeasurable.mul h.aestronglyMeasurable) (Filter.Eventually.of_forall
      fun ξ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        nlinarith [Real.cos_sq_le_one (freq c ξ * t), sq_nonneg ‖F ξ‖])
  have i2 : Integrable fun ξ => Real.sin (freq c ξ * t) ^ 2 * ‖F ξ‖ ^ 2 :=
    h.mono' (hsin.aestronglyMeasurable.mul h.aestronglyMeasurable) (Filter.Eventually.of_forall
      fun ξ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        nlinarith [Real.sin_sq_le_one (freq c ξ * t), sq_nonneg ‖F ξ‖])
  simp_rw [norm_mode_sq, norm_modeSin_sq]
  rw [← integral_add i1 i2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only
  linear_combination (‖F ξ‖ ^ 2) * Real.cos_sq_add_sin_sq (freq c ξ * t)

/-- The single-time Fourier-side forward map is an `L²` contraction:
`∫ ‖cos(ωt) F‖² ≤ ∫ ‖F‖²`. -/
theorem integral_mode_sq_le {d : ℕ} (c t : ℝ) {F : E d → ℂ}
    (h : Integrable fun ξ => ‖F ξ‖ ^ 2) :
    ∫ ξ, ‖mode (freq c ξ) t (F ξ)‖ ^ 2 ≤ ∫ ξ, ‖F ξ‖ ^ 2 := by
  rw [← integral_mode_sq_add c t h]
  have : 0 ≤ ∫ ξ, ‖modeSin (freq c ξ) t (F ξ)‖ ^ 2 := integral_nonneg fun ξ => by positivity
  linarith

/-- Integrability of `‖g‖²` for `g ∈ L²`. -/
theorem integrable_norm_sq {d : ℕ} (g : Lp ℂ 2 (volume : Measure (E d))) :
    Integrable fun ξ => ‖g ξ‖ ^ 2 := by
  have := (Lp.memLp g).integrable_norm_rpow (by norm_num) (by norm_num)
  simpa using this

/-- **Exact `L²` stability of two-component data at one time**: for `p₀, q₀ ∈ L²(ℝᵈ)`,
`‖p₀ - q₀‖² = ‖cos(ωt)(𝓕p₀ - 𝓕q₀)‖² + ‖sin(ωt)(𝓕p₀ - 𝓕q₀)‖²`. -/
theorem l2_two_data_identity {d : ℕ} (c t : ℝ) (f g : Lp ℂ 2 (volume : Measure (E d))) :
    ‖f - g‖ ^ 2 =
      (∫ ξ, ‖mode (freq c ξ) t ((𝓕 f : Lp ℂ 2 (volume : Measure (E d))) ξ -
        (𝓕 g : Lp ℂ 2 (volume : Measure (E d))) ξ)‖ ^ 2) +
      ∫ ξ, ‖modeSin (freq c ξ) t ((𝓕 f : Lp ℂ 2 (volume : Measure (E d))) ξ -
        (𝓕 g : Lp ℂ 2 (volume : Measure (E d))) ξ)‖ ^ 2 := by
  set G : Lp ℂ 2 (volume : Measure (E d)) := 𝓕 f - 𝓕 g
  have hG : (G : E d → ℂ) =ᵐ[volume] fun ξ =>
      (𝓕 f : Lp ℂ 2 (volume : Measure (E d))) ξ - (𝓕 g : Lp ℂ 2 (volume : Measure (E d))) ξ :=
    Lp.coeFn_sub _ _
  have hnorm : ‖f - g‖ ^ 2 = ∫ ξ, ‖G ξ‖ ^ 2 := by
    rw [← norm_sq_eq_integral, ← Lp.norm_fourier_eq, FourierTransform.fourier_sub]
  have hint := integral_mode_sq_add (d := d) c t (integrable_norm_sq G)
  rw [hnorm, ← hint]
  congr 1
  · exact integral_congr_ae (hG.mono fun ξ h => by simp only [h])
  · exact integral_congr_ae (hG.mono fun ξ h => by simp only [h])

/-- **`L²` contraction of the single-time forward map** `p₀ ↦ p(·,t)` (Fourier side):
`∫ ‖cos(ωt) 𝓕 p₀‖² ≤ ‖p₀‖²`. -/
theorem l2_forward_le {d : ℕ} (c t : ℝ) (f : Lp ℂ 2 (volume : Measure (E d))) :
    ∫ ξ, ‖mode (freq c ξ) t ((𝓕 f : Lp ℂ 2 (volume : Measure (E d))) ξ)‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  rw [norm_sq_eq_integral, ← plancherel]
  exact integral_mode_sq_le c t (integrable_norm_sq _)

/-! ### Section 5: Recovery -/

/-- Two-data reconstruction of one mode from `P = p̂(t)`, `Q = ∂ₜp̂(t)`. -/
def recon2 (ω t : ℝ) (P Q : ℂ) : ℂ :=
  if ω = 0 then P else (Real.cos (ω * t) : ℂ) * P - ((Real.sin (ω * t) / ω : ℝ) : ℂ) * Q

/-- **Exact two-data recovery**: `recon2 ω t (p̂(t)) (∂ₜp̂(t)) = p̂₀` for every `ω`, `t`. -/
theorem recon2_exact (ω t : ℝ) (a : ℂ) : recon2 ω t (mode ω t a) (modeDeriv ω t a) = a := by
  by_cases h : ω = 0
  · simp [recon2, h, mode]
  · simp only [recon2, h, ↓reduceIte, mode, modeDeriv, modeSin]
    have hω : (ω : ℂ) ≠ 0 := by exact_mod_cast h
    have key : (Real.cos (ω * t) : ℂ) ^ 2 + (Real.sin (ω * t) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (ω * t)
    have hX : ((Real.sin (ω * t) / ω : ℝ) : ℂ) * -(ω : ℂ) = -(Real.sin (ω * t) : ℂ) := by
      rw [Complex.ofReal_div]; field_simp
    linear_combination a * key + (-(Real.sin (ω * t) : ℂ) * a) * hX

/-- A mode with `cos(ωt) = 0` vanishes at time `t` whatever its initial value. -/
theorem mode_eq_zero_of_cos {ω t : ℝ} (h : Real.cos (ω * t) = 0) (a : ℂ) : mode ω t a = 0 := by
  simp [mode, h]

/-- **Single-time data loses modes**: for `d ≥ 1`, `c > 0`, `t > 0` there is `ξ ≠ 0` whose mode
is `0` at time `t` for every initial value (`‖ξ‖ = 1/(4ct)`, `ω t = π/2`). -/
theorem exists_lost_mode {d : ℕ} (hd : 0 < d) {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    ∃ ξ : E d, ξ ≠ 0 ∧ ∀ a : ℂ, mode (freq c ξ) t a = 0 := by
  set e : E d := EuclideanSpace.single ⟨0, hd⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  refine ⟨(1 / (4 * c * t)) • e, ?_, fun a => mode_eq_zero_of_cos ?_ a⟩
  · refine smul_ne_zero (by positivity) ?_
    intro h0; rw [h0, norm_zero] at he; exact zero_ne_one he
  · rw [freq, norm_smul, he, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have : 2 * Real.pi * c * (1 / (4 * c * t) * 1) * t = Real.pi / 2 := by
      field_simp; ring
    rw [this, Real.cos_pi_div_two]

/-- Time-reversal normalizer `D(ω,T) = ∫₀^T cos²(ωt) dt = T/2 (1 + sinc(2ωT))`. -/
def trDenom (ω T : ℝ) : ℝ := T / 2 * (1 + Real.sinc (2 * ω * T))

/-- `∫₀^T cos²(ωt) dt = D(ω,T)`. -/
theorem integral_cos_sq_mul (ω T : ℝ) (hT : 0 < T) :
    ∫ t in (0 : ℝ)..T, Real.cos (ω * t) ^ 2 = trDenom ω T := by
  unfold trDenom
  by_cases hc : ω = 0
  · subst hc; simp; ring
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt (fun t => t / 2 + Real.sin (2 * ω * t) / (4 * ω))
      (Real.cos (ω * t) ^ 2) t := by
    intro t _
    have h1 : HasDerivAt (fun t => 2 * ω * t) (2 * ω) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * ω)
    have := ((hasDerivAt_id t).div_const 2).add (h1.sin.div_const (4 * ω))
    refine this.congr_deriv ?_
    rw [show 2 * ω * t = 2 * (ω * t) by ring, Real.cos_two_mul]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by apply Continuous.intervalIntegrable; fun_prop)]
  rw [Real.sinc_of_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc) hT.ne')]
  simp
  field_simp
  ring

/-- `sinc ≥ -1/2` everywhere. -/
theorem neg_half_le_sinc (x : ℝ) : -(1 / 2) ≤ Real.sinc x := by
  rcases lt_or_ge |x| Real.pi with h | h
  · linarith [Real.sinc_pos h]
  · have hx : x ≠ 0 := by
      intro h0; rw [h0, abs_zero] at h; linarith [Real.pi_pos]
    have hax : 0 < |x| := abs_pos.mpr hx
    have h3 : |Real.sinc x| ≤ 1 / |x| := by
      rw [Real.sinc_of_ne_zero hx, abs_div]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one x) (abs_nonneg x)
    have h4 : 1 / |x| ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hax two_pos]; linarith [Real.pi_gt_three]
    linarith [neg_abs_le (Real.sinc x)]

/-- `D(ω,T) ≥ T/4` for every frequency. -/
theorem trDenom_ge (ω : ℝ) {T : ℝ} (hT : 0 < T) : T / 4 ≤ trDenom ω T := by
  have := neg_half_le_sinc (2 * ω * T)
  unfold trDenom; nlinarith

/-- `D(ω,T) > 0`. -/
theorem trDenom_pos (ω : ℝ) {T : ℝ} (hT : 0 < T) : 0 < trDenom ω T :=
  lt_of_lt_of_le (by positivity) (trDenom_ge ω hT)

/-- Time-reversal reconstruction of one mode from data `P` on `[0, T]`:
`(∫₀^T cos(ωt) P(t) dt) / D(ω,T)`. -/
def trRecon (ω T : ℝ) (P : ℝ → ℂ) : ℂ :=
  (∫ t in (0 : ℝ)..T, (Real.cos (ω * t) : ℂ) * P t) / (trDenom ω T : ℂ)

/-- `∫₀^T cos(ωt) · cos(ωt) a dt = D(ω,T) a`. -/
theorem integral_cos_mul_mode (ω T : ℝ) (hT : 0 < T) (a : ℂ) :
    ∫ t in (0 : ℝ)..T, (Real.cos (ω * t) : ℂ) * mode ω t a = (trDenom ω T : ℂ) * a := by
  have h : ∀ t : ℝ, (Real.cos (ω * t) : ℂ) * mode ω t a = ((Real.cos (ω * t) ^ 2 : ℝ) : ℂ) * a := by
    intro t; simp only [mode]; push_cast; ring
  simp_rw [h]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    integral_cos_sq_mul _ _ hT]

/-- **Exact time-reversal inversion of one mode**: clean data `cos(ωt) a` on `[0, T]` gives
back `a`, for every frequency `ω` (including `ω = 0`) and every `T > 0`. -/
theorem trRecon_exact (ω : ℝ) {T : ℝ} (hT : 0 < T) (a : ℂ) :
    trRecon ω T (fun t => mode ω t a) = a := by
  rw [trRecon, integral_cos_mul_mode ω T hT]
  have : (trDenom ω T : ℂ) ≠ 0 := by exact_mod_cast (trDenom_pos ω hT).ne'
  field_simp

/-- **Noise stability of one mode**: data within `δ` of `cos(ωt) a` on `(0, T]` reconstructs `a`
within `4δ`, uniformly in `ω` and `T`. -/
theorem norm_trRecon_sub_le (ω : ℝ) {T : ℝ} (hT : 0 < T) (a : ℂ) {P : ℝ → ℂ}
    (hP : IntervalIntegrable P volume 0 T) {δ : ℝ}
    (hδ : ∀ t ∈ Set.uIoc 0 T, ‖P t - mode ω t a‖ ≤ δ) :
    ‖trRecon ω T P - a‖ ≤ 4 * δ := by
  have hD := trDenom_pos ω hT
  have hc2 : IntervalIntegrable (fun t : ℝ => (Real.cos (ω * t) : ℂ) * mode ω t a) volume 0 T :=
    (by unfold mode; fun_prop : Continuous fun t : ℝ =>
      (Real.cos (ω * t) : ℂ) * mode ω t a).intervalIntegrable _ _
  have hcP : IntervalIntegrable (fun t => (Real.cos (ω * t) : ℂ) * P t) volume 0 T :=
    hP.continuousOn_mul (by fun_prop)
  have hsplit : trRecon ω T P - a = (∫ t in (0 : ℝ)..T, (Real.cos (ω * t) : ℂ) *
      (P t - mode ω t a)) / (trDenom ω T : ℂ) := by
    conv_lhs => rw [← trRecon_exact ω hT a]
    simp only [trRecon]
    rw [← sub_div, ← intervalIntegral.integral_sub hcP hc2]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  have hb : ‖∫ t in (0 : ℝ)..T, (Real.cos (ω * t) : ℂ) * (P t - mode ω t a)‖ ≤ δ * |T - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |Real.cos (ω * t)| * ‖P t - mode ω t a‖
        ≤ 1 * δ := mul_le_mul (Real.abs_cos_le_one _) (hδ t ht) (norm_nonneg _) zero_le_one
      _ = δ := one_mul δ
  rw [hsplit, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD, div_le_iff₀ hD]
  rw [sub_zero, abs_of_pos hT] at hb
  have hδ0 : 0 ≤ δ := le_trans (norm_nonneg _) (hδ T (by simp [Set.uIoc_of_le hT.le, hT]))
  nlinarith [trDenom_ge ω hT]

/-- **Closed-form photoacoustic inversion (full-space data)**: for continuous integrable `p₀`
with integrable `𝓕 p₀`, `p₀ = 𝓕⁻(ξ ↦ trRecon(ω(ξ), T, p̂(ξ,·)))` for every `T > 0`. -/
theorem photoacoustic_inversion {d : ℕ} (c : ℝ) {p₀ : E d → ℂ} (hc : Continuous p₀)
    (hf : Integrable p₀) (hF : Integrable (𝓕 p₀)) {T : ℝ} (hT : 0 < T) :
    p₀ = 𝓕⁻ (fun ξ => trRecon (freq c ξ) T (waveHat c (𝓕 p₀) ξ)) := by
  have h : (fun ξ => trRecon (freq c ξ) T (waveHat c (𝓕 p₀) ξ)) = 𝓕 p₀ :=
    funext fun ξ => trRecon_exact _ hT _
  rw [h, hc.fourierInv_fourier_eq hf hF]

/-- **Inversion from any solution**: if `U` solves the Fourier-side photoacoustic problem with
initial value `𝓕 p₀` and zero initial velocity, then `p₀ = 𝓕⁻(ξ ↦ trRecon(ω(ξ), T, U(ξ,·)))`. -/
theorem inversion_of_solution {d : ℕ} {c : ℝ} {p₀ : E d → ℂ} (hc : Continuous p₀)
    (hf : Integrable p₀) (hF : Integrable (𝓕 p₀)) {T : ℝ} (hT : 0 < T)
    {U U' : E d → ℝ → ℂ}
    (hU : ∀ ξ t, HasDerivAt (U ξ) (U' ξ t) t)
    (hU' : ∀ ξ t, HasDerivAt (U' ξ)
      (-((c ^ 2 * ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * U ξ t) t)
    (h0 : ∀ ξ, U ξ 0 = 𝓕 p₀ ξ) (h1 : ∀ ξ, U' ξ 0 = 0) :
    p₀ = 𝓕⁻ (fun ξ => trRecon (freq c ξ) T (U ξ)) := by
  rw [waveHat_unique hU hU' h0 h1]
  exact photoacoustic_inversion c hc hf hF hT

/-- **`L²` noise bound on the Fourier side**: if mode `ξ` is observed within `η(ξ)` on `(0, T]`
and `η² ∈ L¹`, the reconstructed spectrum is within `16 ∫ η²` of `F` in squared `L²`. -/
theorem integral_trRecon_sub_sq_le {d : ℕ} (c : ℝ) {T : ℝ} (hT : 0 < T) (F : E d → ℂ)
    {P : E d → ℝ → ℂ} {η : E d → ℝ} (hP : ∀ ξ, IntervalIntegrable (P ξ) volume 0 T)
    (hη : ∀ ξ, ∀ t ∈ Set.uIoc 0 T, ‖P ξ t - mode (freq c ξ) t (F ξ)‖ ≤ η ξ)
    (hηi : Integrable fun ξ => η ξ ^ 2) :
    ∫ ξ, ‖trRecon (freq c ξ) T (P ξ) - F ξ‖ ^ 2 ≤ 16 * ∫ ξ, η ξ ^ 2 := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ξ => by positivity)
    (hηi.const_mul 16) (Filter.Eventually.of_forall fun ξ => ?_)
  have h := norm_trRecon_sub_le (freq c ξ) hT (F ξ) (hP ξ) (hη ξ)
  have h0 : 0 ≤ ‖trRecon (freq c ξ) T (P ξ) - F ξ‖ := norm_nonneg _
  nlinarith

/-- **`L²` stability of photoacoustic inversion**: if `g ∈ L²` is the time-reversal
reconstruction (`𝓕 g = trRecon` a.e.) from data within `η(ξ)` of the true modes of `f ∈ L²`
on `(0, T]`, then `‖g - f‖²_{L²} ≤ 16 ‖η‖²_{L²}`. -/
theorem l2_stability {d : ℕ} (c : ℝ) {T : ℝ} (hT : 0 < T)
    (f g : Lp ℂ 2 (volume : Measure (E d)))
    {P : E d → ℝ → ℂ} {η : E d → ℝ} (hP : ∀ ξ, IntervalIntegrable (P ξ) volume 0 T)
    (hη : ∀ ξ, ∀ t ∈ Set.uIoc 0 T,
      ‖P ξ t - mode (freq c ξ) t ((𝓕 f : Lp ℂ 2 (volume : Measure (E d))) ξ)‖ ≤ η ξ)
    (hηi : Integrable fun ξ => η ξ ^ 2)
    (hg : ∀ᵐ ξ, (𝓕 g : Lp ℂ 2 (volume : Measure (E d))) ξ = trRecon (freq c ξ) T (P ξ)) :
    ‖g - f‖ ^ 2 ≤ 16 * ∫ ξ, η ξ ^ 2 := by
  have hG : ((𝓕 g - 𝓕 f : Lp ℂ 2 (volume : Measure (E d))) : E d → ℂ) =ᵐ[volume] fun ξ =>
      trRecon (freq c ξ) T (P ξ) - (𝓕 f : Lp ℂ 2 (volume : Measure (E d))) ξ :=
    (Lp.coeFn_sub _ _).trans (hg.mono fun ξ h => by simp only [Pi.sub_apply, h])
  have hnorm : ‖g - f‖ ^ 2 = ∫ ξ, ‖trRecon (freq c ξ) T (P ξ) -
      (𝓕 f : Lp ℂ 2 (volume : Measure (E d))) ξ‖ ^ 2 := by
    rw [← Lp.norm_fourier_eq, FourierTransform.fourier_sub, norm_sq_eq_integral]
    exact integral_congr_ae (hG.mono fun ξ h => by simp only [h])
  rw [hnorm]
  exact integral_trRecon_sub_sq_le c hT _ hP hη hηi

/-! ### Section 6: The source model `p₀ = Γ μₐ Φ` -/

/-- Photoacoustic initial pressure `p₀ = Γ μₐ Φ` (Grüneisen × absorption × fluence). -/
def initialPressure {d : ℕ} (Γ μa Φ : E d → ℝ) (x : E d) : ℝ := Γ x * μa x * Φ x

/-- **Grüneisen–absorption scaling**: `(Γ, μₐ) ↦ (sΓ, μₐ/s)` leaves `p₀` unchanged. -/
theorem initialPressure_scale_gamma {d : ℕ} (Γ μa Φ : E d → ℝ) {s : ℝ} (hs : s ≠ 0) :
    initialPressure (fun x => s * Γ x) (fun x => μa x / s) Φ = initialPressure Γ μa Φ := by
  funext x; simp only [initialPressure]; field_simp

/-- **Absorption–fluence scaling**: `(μₐ, Φ) ↦ (sμₐ, Φ/s)` leaves `p₀` unchanged. -/
theorem initialPressure_scale_fluence {d : ℕ} (Γ μa Φ : E d → ℝ) {s : ℝ} (hs : s ≠ 0) :
    initialPressure Γ (fun x => s * μa x) (fun x => Φ x / s) = initialPressure Γ μa Φ := by
  funext x; simp only [initialPressure]; field_simp

/-- **Non-identifiability of `(Γ, μₐ)`**: for any fluence `Φ`, the map `(Γ, μₐ) ↦ Γ μₐ Φ` is not
injective (witness: `(1, 1)` and `(2, 1/2)`). -/
theorem not_injective_gamma_absorption {d : ℕ} (Φ : E d → ℝ) :
    ¬ Function.Injective fun p : (E d → ℝ) × (E d → ℝ) => initialPressure p.1 p.2 Φ := by
  intro hinj
  have h := initialPressure_scale_gamma (fun _ : E d => (1 : ℝ)) (fun _ => 1) Φ
    (s := 2) two_ne_zero
  have := congrArg (fun p : (E d → ℝ) × (E d → ℝ) => p.1 0)
    (hinj (a₁ := (fun _ => 2 * 1, fun _ => 1 / 2)) (a₂ := (fun _ => 1, fun _ => 1)) h)
  norm_num at this

/-- **Non-identifiability of `(μₐ, Φ)`** for any Grüneisen coefficient `Γ`. -/
theorem not_injective_absorption_fluence {d : ℕ} (Γ : E d → ℝ) :
    ¬ Function.Injective fun p : (E d → ℝ) × (E d → ℝ) => initialPressure Γ p.1 p.2 := by
  intro hinj
  have h := initialPressure_scale_fluence Γ (fun _ : E d => (1 : ℝ)) (fun _ => 1)
    (s := 2) two_ne_zero
  have := congrArg (fun p : (E d → ℝ) × (E d → ℝ) => p.1 0)
    (hinj (a₁ := (fun _ => 2 * 1, fun _ => 1 / 2)) (a₂ := (fun _ => 1, fun _ => 1)) h)
  norm_num at this

/-- With `Γ(x) ≠ 0` and `Φ(x) ≠ 0` known, `μₐ(x) = p₀(x) / (Γ(x) Φ(x))`. -/
theorem absorption_eq {d : ℕ} (Γ μa Φ : E d → ℝ) {x : E d} (hΓ : Γ x ≠ 0) (hΦ : Φ x ≠ 0) :
    μa x = initialPressure Γ μa Φ x / (Γ x * Φ x) := by
  simp only [initialPressure]; field_simp

/-- **Unique absorption given `Γ` and `Φ`** (both nowhere zero). -/
theorem absorption_unique {d : ℕ} {Γ μa μa' Φ : E d → ℝ} (hΓ : ∀ x, Γ x ≠ 0)
    (hΦ : ∀ x, Φ x ≠ 0) (h : initialPressure Γ μa Φ = initialPressure Γ μa' Φ) : μa = μa' := by
  funext x
  rw [absorption_eq Γ μa Φ (hΓ x) (hΦ x), absorption_eq Γ μa' Φ (hΓ x) (hΦ x), h]

/-! ### Section 7: Capstone -/

/-- **Photoacoustic initial-pressure tomography in `ℝᵈ`** (full-space data on `[0, T]`): let
`p₀ = Γ μₐ Φ` be continuous and integrable with integrable Fourier transform, and let `U` be any
solution of the Fourier-side photoacoustic problem `∂ₜ²U = -c²(2π)²‖ξ‖² U`, `U(ξ,0) = 𝓕 p₀(ξ)`,
`∂ₜU(ξ,0) = 0`. If `Γ` and `Φ` are known and nowhere zero, then
`μₐ(x) = Re 𝓕⁻(ξ ↦ trRecon(ω(ξ), T, U(ξ,·)))(x) / (Γ(x) Φ(x))`. -/
theorem photoacoustic_tomography {d : ℕ} {c T : ℝ} (hT : 0 < T) {Γ μa Φ : E d → ℝ}
    (hcont : Continuous fun x => (initialPressure Γ μa Φ x : ℂ))
    (hint : Integrable fun x => (initialPressure Γ μa Φ x : ℂ))
    (hF : Integrable (𝓕 fun x => (initialPressure Γ μa Φ x : ℂ)))
    {U U' : E d → ℝ → ℂ}
    (hU : ∀ ξ t, HasDerivAt (U ξ) (U' ξ t) t)
    (hU' : ∀ ξ t, HasDerivAt (U' ξ)
      (-((c ^ 2 * ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * U ξ t) t)
    (h0 : ∀ ξ, U ξ 0 = 𝓕 (fun x => (initialPressure Γ μa Φ x : ℂ)) ξ) (h1 : ∀ ξ, U' ξ 0 = 0)
    (hΓ : ∀ x, Γ x ≠ 0) (hΦ : ∀ x, Φ x ≠ 0) :
    μa = fun x => (𝓕⁻ (fun ξ => trRecon (freq c ξ) T (U ξ)) x).re / (Γ x * Φ x) := by
  have hinv := inversion_of_solution hcont hint hF hT hU hU' h0 h1
  funext x
  have hx := congrFun hinv x
  rw [← hx, Complex.ofReal_re]
  exact absorption_eq Γ μa Φ (hΓ x) (hΦ x)

end MathlibExt.Analysis.Scattering.PhotoacousticInitialPressureTomographyND
