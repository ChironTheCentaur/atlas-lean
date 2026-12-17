/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HankelGreen2D

/-!
# Bessel's equation for `H₀⁽¹⁾` and the radial Helmholtz equation for `Φ_k`

Diffraction-tomography link 5 (2D Helmholtz), rung R5c. `HankelGreen2D` defines `H₀⁽¹⁾` on
`(0, ∞)` by Hankel's integral. Here the substitution `u = 2rt` turns it into the Laplace form

`H₀⁽¹⁾(r) = (2/π) e^{-iπ/4} ∫₀^∞ e^{r(i - 2t)} t^{-1/2} (1 + it)^{-1/2} dt`,

whose `r`-derivatives are the moments `Q_n(r) = ∫ (i - 2t)^n e^{r(i-2t)} t^{-1/2}(1+it)^{-1/2} dt`.
The identity `r Q₂ + Q₁ + r Q₀ = 0` is an integration by parts against the primitive
`√t (1 + it)^{1/2} e^{r(i-2t)}`, which vanishes at `0` and `∞`. This gives Bessel's equation.

## Main results

* `hankelInt_eq_lapQ`, `hankel0_eq_lapQ`: the Laplace form.
* `hasDerivAt_lapQ`: `Q_n' = Q_{n+1}` (differentiation under the integral sign).
* `lapQ_ode`: `r Q₂(r) + Q₁(r) + r Q₀(r) = 0` for `r > 0`.
* `hasDerivAt_hankel0`, `hasDerivAt_hankel0Deriv`, `hankel0_bessel_ode`:
  `H₀⁽¹⁾'' + H₀⁽¹⁾'/r + H₀⁽¹⁾ = 0` on `(0, ∞)`.
* `green2D_radial_ode`: the profile `g(ρ) = (i/4) H₀⁽¹⁾(kρ)` of `Φ_k` satisfies
  `g'' + g'/ρ + k² g = 0` on `(0, ∞)`, i.e. `(Δ + k²) Φ_k = 0` off the origin in polar form.

## Not here

The Cartesian statement `(Δ + k²) Φ_k = 0` through Mathlib's Laplacian, the delta at the origin,
and the identification of `Re H₀⁽¹⁾` with the series `J₀`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Complex Filter Topology Set
open MathlibExt.Analysis.Scattering.HankelGreen2D

namespace MathlibExt.Analysis.Scattering.HankelBesselODE2D

/-- The weight `t^{-1/2} (1 + i t)^{-1/2}` of the Laplace form of `H₀⁽¹⁾`. -/
noncomputable def lapW (t : ℝ) : ℂ :=
  ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (1 + I * (t : ℂ)) ^ (-(1 / 2 : ℂ))

/-- The exponential `e^{r (i - 2t)}`. -/
noncomputable def lapE (r t : ℝ) : ℂ := Complex.exp ((r : ℂ) * (I - 2 * (t : ℂ)))

/-- The moments `Q_n(r) = ∫₀^∞ (i - 2t)^n e^{r(i - 2t)} t^{-1/2} (1 + it)^{-1/2} dt`. -/
noncomputable def lapQ (n : ℕ) (r : ℝ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), (I - 2 * (t : ℂ)) ^ n * lapE r t * lapW t

theorem norm_lapE (r t : ℝ) : ‖lapE r t‖ = Real.exp (-(2 * r * t)) := by
  rw [lapE, Complex.norm_exp]; congr 1; simp; ring

theorem norm_lapW_le {t : ℝ} (ht : 0 ≤ t) : ‖lapW t‖ ≤ t ^ (-(1 / 2 : ℝ)) := by
  rw [lapW, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht _)]
  have h := norm_one_add_cpow_le_one (ζ := I * (t : ℂ)) (by simp) (c := -(1 / 2)) (by norm_num)
  have hc : (((-(1 / 2) : ℝ)) : ℂ) = -(1 / 2 : ℂ) := by push_cast; ring
  rw [hc] at h
  exact mul_le_of_le_one_right (Real.rpow_nonneg ht _) h

theorem norm_I_sub_two_mul_pow_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖(I - 2 * (t : ℂ)) ^ n‖ ≤ (1 + 2 * t) ^ n := by
  rw [norm_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ n
  refine (norm_sub_le _ _).trans (le_of_eq ?_)
  simp [Complex.norm_real, abs_of_nonneg ht]

theorem one_add_two_mul_pow_le (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (1 + 2 * t) ^ m ≤ 2 ^ m * (1 + (2 * t) ^ m) := by
  rcases le_total (2 * t) 1 with h | h
  · calc (1 + 2 * t) ^ m ≤ 2 ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
      _ ≤ 2 ^ m * (1 + (2 * t) ^ m) := by
          have : 0 ≤ (2 * t) ^ m := by positivity
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) m]
  · calc (1 + 2 * t) ^ m ≤ (2 * (2 * t)) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
      _ = 2 ^ m * (2 * t) ^ m := by rw [mul_pow]
      _ ≤ 2 ^ m * (1 + (2 * t) ^ m) := by
          have : 0 ≤ (2 : ℝ) ^ m := by positivity
          nlinarith

/-- The dominating function `(1 + 2t)^m e^{-bt} t^{-1/2}`. -/
noncomputable def lapBound (m : ℕ) (b t : ℝ) : ℝ :=
  (1 + 2 * t) ^ m * Real.exp (-(b * t)) * t ^ (-(1 / 2 : ℝ))

theorem integrableOn_lapBound (m : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (lapBound m b) (Ioi 0) := by
  have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := -(1 / 2)) (p := 1) (by norm_num)
    (by norm_num) hb
  have h2 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (m : ℝ) - 1 / 2) (p := 1)
    (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith) (by norm_num) hb
  have hsum := (h1.const_mul ((2 : ℝ) ^ m)).add
    ((h2.const_mul ((2 : ℝ) ^ m)).const_mul ((2 : ℝ) ^ m))
  refine hsum.mono' ?_
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_))
  · unfold lapBound; fun_prop
  · have ht' : (0 : ℝ) < t := ht
    simp only [Pi.add_apply]
    rw [lapBound, Real.norm_of_nonneg (by positivity), Real.rpow_one]
    have hp : t ^ ((m : ℝ) - 1 / 2) = t ^ m * t ^ (-(1 / 2) : ℝ) := by
      rw [show (m : ℝ) - 1 / 2 = (m : ℝ) + (-(1 / 2)) by ring, Real.rpow_add ht',
        Real.rpow_natCast]
    rw [hp, show -(b * t) = -b * t by ring]
    have hle := one_add_two_mul_pow_le m ht'.le
    have hE : 0 ≤ Real.exp (-b * t) * t ^ (-(1 / 2) : ℝ) := by positivity
    calc (1 + 2 * t) ^ m * Real.exp (-b * t) * t ^ (-(1 / 2) : ℝ)
        ≤ 2 ^ m * (1 + (2 * t) ^ m) * (Real.exp (-b * t) * t ^ (-(1 / 2) : ℝ)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hle hE
      _ = _ := by rw [mul_pow]; ring

theorem measurable_lapW : Measurable lapW := by unfold lapW; fun_prop

theorem norm_lapQ_integrand_le (n : ℕ) {r b t : ℝ} (ht : 0 ≤ t) (hb : b ≤ 2 * r) :
    ‖(I - 2 * (t : ℂ)) ^ n * lapE r t * lapW t‖ ≤ lapBound n b t := by
  rw [norm_mul, norm_mul, norm_lapE, lapBound]
  have h1 := norm_I_sub_two_mul_pow_le n ht
  have h2 := norm_lapW_le ht
  have h3 : Real.exp (-(2 * r * t)) ≤ Real.exp (-(b * t)) :=
    Real.exp_le_exp.2 (by nlinarith)
  gcongr

theorem integrableOn_lapQ_integrand (n : ℕ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => (I - 2 * (t : ℂ)) ^ n * lapE r t * lapW t) (Ioi 0) := by
  refine (integrableOn_lapBound n (b := 2 * r) (by positivity)).mono' ?_
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht =>
      norm_lapQ_integrand_le n (le_of_lt ht) le_rfl))
  exact ((by unfold lapE; fun_prop : Measurable fun t : ℝ =>
    (I - 2 * (t : ℂ)) ^ n * lapE r t).mul measurable_lapW).aestronglyMeasurable

/-- Differentiation under the integral sign: `Q_n' = Q_{n+1}` on `(0, ∞)`. -/
theorem hasDerivAt_lapQ (n : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (lapQ n) (lapQ (n + 1) r) r := by
  have hball : Metric.ball r (r / 2) ∈ 𝓝 r := Metric.ball_mem_nhds r (by linarith)
  have hmeas : ∀ x : ℝ, AEStronglyMeasurable
      (fun t : ℝ => (I - 2 * (t : ℂ)) ^ n * lapE x t * lapW t) (volume.restrict (Ioi 0)) :=
    fun x => ((by unfold lapE; fun_prop : Measurable fun t : ℝ =>
      (I - 2 * (t : ℂ)) ^ n * lapE x t).mul measurable_lapW).aestronglyMeasurable
  have hmeas' : AEStronglyMeasurable
      (fun t : ℝ => (I - 2 * (t : ℂ)) ^ (n + 1) * lapE r t * lapW t) (volume.restrict (Ioi 0)) :=
    ((by unfold lapE; fun_prop : Measurable fun t : ℝ =>
      (I - 2 * (t : ℂ)) ^ (n + 1) * lapE r t).mul measurable_lapW).aestronglyMeasurable
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun x t => (I - 2 * (t : ℂ)) ^ n * lapE x t * lapW t)
    (F' := fun x t => (I - 2 * (t : ℂ)) ^ (n + 1) * lapE x t * lapW t)
    (bound := lapBound (n + 1) r) hball (Eventually.of_forall hmeas)
    (integrableOn_lapQ_integrand n hr) hmeas'
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht x hx => by
      have : r ≤ 2 * x := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx; linarith
      exact norm_lapQ_integrand_le (n + 1) (le_of_lt ht) this))
    (integrableOn_lapBound (n + 1) hr)
    (Eventually.of_forall fun t x _ => by
      have hE : HasDerivAt (fun x : ℝ => lapE x t) ((I - 2 * (t : ℂ)) * lapE x t) x := by
        unfold lapE
        have h := ((hasDerivAt_id (x : ℂ)).mul_const (I - 2 * (t : ℂ))).cexp
        have h2 := h.comp_ofReal (z := x)
        simpa [mul_comm] using h2
      have := (hE.const_mul ((I - 2 * (t : ℂ)) ^ n)).mul_const (lapW t)
      convert this using 1; ring)
  change HasDerivAt (fun x => lapQ n x) _ _
  simp only [lapQ]
  exact key.2

/-! ### The integration-by-parts identity `r Q₂ + Q₁ + r Q₀ = 0` -/

/-- The primitive `√t (1 + it)^{1/2} e^{r(i - 2t)}`. -/
noncomputable def lapH (r t : ℝ) : ℂ :=
  (Real.sqrt t : ℂ) * (1 + I * (t : ℂ)) ^ (1 / 2 : ℂ) * lapE r t

/-- The combination `(r (i - 2t)² + (i - 2t) + r) e^{r(i-2t)} w(t)` that integrates to
`r Q₂ + Q₁ + r Q₀`. -/
noncomputable def lapComb (r t : ℝ) : ℂ :=
  (r * (I - 2 * (t : ℂ)) ^ 2 + (I - 2 * (t : ℂ)) + r) * lapE r t * lapW t

theorem one_add_I_mul_mem_slitPlane (t : ℝ) : 1 + I * (t : ℂ) ∈ Complex.slitPlane := by
  left; simp

theorem hasDerivAt_lapH (r : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (lapH r) (lapComb r t / (2 * I)) t := by
  have h1 : HasDerivAt (fun t : ℝ => (Real.sqrt t : ℂ)) ((1 / (2 * Real.sqrt t) : ℝ) : ℂ) t :=
    (Real.hasDerivAt_sqrt ht.ne').ofReal_comp
  have h2 : HasDerivAt (fun t : ℝ => (1 + I * (t : ℂ)) ^ (1 / 2 : ℂ))
      ((1 / 2 : ℂ) * (1 + I * (t : ℂ)) ^ ((1 / 2 : ℂ) - 1) * (I * 1)) t := by
    have := (((hasDerivAt_id (t : ℂ)).const_mul I).const_add 1).cpow_const
      (c := (1 / 2 : ℂ)) (one_add_I_mul_mem_slitPlane t)
    exact this.comp_ofReal
  have h3 : HasDerivAt (fun t : ℝ => lapE r t) (lapE r t * ((r : ℂ) * -(2 * 1))) t := by
    unfold lapE
    have := ((((hasDerivAt_id (t : ℂ)).const_mul 2).const_sub I).const_mul (r : ℂ)).cexp
    exact this.comp_ofReal
  have h := (h1.mul h2).mul h3
  refine h.congr_deriv ?_
  -- algebra
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hsq : Real.sqrt t * t ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht]; norm_num
  have hsq2 : Real.sqrt t = t * t ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow]
    conv_lhs => rw [show (1 / 2 : ℝ) = 1 + -(1 / 2) by norm_num, Real.rpow_add ht, Real.rpow_one]
  have hne : (1 + I * (t : ℂ)) ≠ 0 := Complex.slitPlane_ne_zero (one_add_I_mul_mem_slitPlane t)
  have hA1 : (1 + I * (t : ℂ)) ^ (1 / 2 : ℂ) =
      (1 + I * (t : ℂ)) * (1 + I * (t : ℂ)) ^ (-(1 / 2 : ℂ)) := by
    conv_lhs => rw [show (1 / 2 : ℂ) = 1 + -(1 / 2) by ring, Complex.cpow_add _ _ hne,
      Complex.cpow_one]
  have hA2 : (1 + I * (t : ℂ)) ^ ((1 / 2 : ℂ) - 1) = (1 + I * (t : ℂ)) ^ (-(1 / 2 : ℂ)) := by
    congr 1; ring
  have hinv : (1 / (2 * Real.sqrt t) : ℝ) = t ^ (-(1 / 2 : ℝ)) / 2 := by
    field_simp; linarith [hsq]
  simp only [Pi.mul_apply]
  rw [hinv, hA1, hA2, lapComb, lapW, hsq2]
  generalize (1 + I * (t : ℂ)) ^ (-(1 / 2 : ℂ)) = A
  generalize t ^ (-(1 / 2 : ℝ)) = sR
  generalize lapE r t = E
  push_cast
  field_simp
  linear_combination (4 * E * sR * A * (r : ℂ) * (t : ℂ) ^ 2 - 2 * E * sR * A * (t : ℂ) +
    sR * A * E * (4 * t - 8 * t ^ 2 * r - r)) * Complex.I_sq

theorem lapH_zero (r : ℝ) : lapH r 0 = 0 := by simp [lapH]

theorem continuous_lapH (r : ℝ) : Continuous (lapH r) := by
  unfold lapH lapE
  have : Continuous fun t : ℝ => (1 + I * (t : ℂ)) ^ (1 / 2 : ℂ) :=
    (by fun_prop : Continuous fun t : ℝ => 1 + I * (t : ℂ)).cpow continuous_const
      one_add_I_mul_mem_slitPlane
  fun_prop

theorem tendsto_lapH {r : ℝ} (hr : 0 < r) : Tendsto (lapH r) atTop (𝓝 0) := by
  have hb : 0 < 2 * r := by positivity
  have hlim : Tendsto (fun t : ℝ => t ^ (0 : ℝ) * Real.exp (-(2 * r) * t) +
      2 * (t ^ (1 : ℝ) * Real.exp (-(2 * r) * t)) + t ^ (2 : ℝ) * Real.exp (-(2 * r) * t))
      atTop (𝓝 0) := by
    have := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 _ hb).add
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 _ hb).const_mul 2)).add
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 _ hb)
    simpa using this
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [lapH, norm_mul, norm_mul, norm_lapE, Complex.norm_real, Real.norm_of_nonneg
    (Real.sqrt_nonneg _)]
  have hc : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hc, Complex.norm_cpow_of_ne_zero (Complex.slitPlane_ne_zero
    (one_add_I_mul_mem_slitPlane t))]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, Real.exp_zero, div_one]
  have hn1 : 1 ≤ ‖1 + I * (t : ℂ)‖ := by
    have := Complex.re_le_norm (1 + I * (t : ℂ)); simp at this; linarith
  have hn2 : ‖1 + I * (t : ℂ)‖ ≤ 1 + t := by
    refine (norm_add_le _ _).trans (le_of_eq ?_); simp [abs_of_nonneg ht]
  have hp : ‖1 + I * (t : ℂ)‖ ^ (1 / 2 : ℝ) ≤ 1 + t :=
    (Real.rpow_le_self_of_one_le hn1 (by norm_num)).trans hn2
  have hs : Real.sqrt t ≤ 1 + t := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  rw [Real.rpow_zero, Real.rpow_one, show -(2 * r * t) = -(2 * r) * t by ring]
  have he : 0 ≤ Real.exp (-(2 * r) * t) := (Real.exp_pos _).le
  have hsq : t ^ (2 : ℝ) = t ^ 2 := by exact_mod_cast Real.rpow_natCast t 2
  rw [hsq]
  calc Real.sqrt t * ‖1 + I * (t : ℂ)‖ ^ (1 / 2 : ℝ) * Real.exp (-(2 * r) * t)
      ≤ (1 + t) * (1 + t) * Real.exp (-(2 * r) * t) := by
        gcongr
    _ = _ := by ring

/-- **The Bessel identity for the moments**: `r Q₂(r) + Q₁(r) + r Q₀(r) = 0` for `r > 0`
(integration by parts against the primitive `lapH`). -/
theorem lapQ_ode {r : ℝ} (hr : 0 < r) :
    (r : ℂ) * lapQ 2 r + lapQ 1 r + (r : ℂ) * lapQ 0 r = 0 := by
  have i0 := integrableOn_lapQ_integrand 0 hr
  have i1 := integrableOn_lapQ_integrand 1 hr
  have i2 := integrableOn_lapQ_integrand 2 hr
  have hcomb : IntegrableOn (lapComb r) (Ioi 0) := by
    have : IntegrableOn (fun t : ℝ => (r : ℂ) * ((I - 2 * (t : ℂ)) ^ 2 * lapE r t * lapW t) +
        (I - 2 * (t : ℂ)) ^ 1 * lapE r t * lapW t +
        (r : ℂ) * ((I - 2 * (t : ℂ)) ^ 0 * lapE r t * lapW t)) (Ioi 0) :=
      ((i2.const_mul (r : ℂ)).add i1).add (i0.const_mul (r : ℂ))
    refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [lapComb]; ring
  have hint : IntegrableOn (fun t => lapComb r t / (2 * I)) (Ioi 0) := hcomb.div_const _
  have hibp := integral_Ioi_of_hasDerivAt_of_tendsto (f := lapH r) (a := 0)
    (continuous_lapH r).continuousWithinAt (fun t ht => hasDerivAt_lapH r ht) hint
    (tendsto_lapH hr)
  rw [lapH_zero, sub_zero, integral_div] at hibp
  have hsum : ∫ t in Ioi (0 : ℝ), lapComb r t =
      (r : ℂ) * lapQ 2 r + lapQ 1 r + (r : ℂ) * lapQ 0 r := by
    have e : ∫ t in Ioi (0 : ℝ), lapComb r t = ∫ t in Ioi (0 : ℝ),
        ((r : ℂ) * ((I - 2 * (t : ℂ)) ^ 2 * lapE r t * lapW t) +
        (I - 2 * (t : ℂ)) ^ 1 * lapE r t * lapW t +
        (r : ℂ) * ((I - 2 * (t : ℂ)) ^ 0 * lapE r t * lapW t)) :=
      setIntegral_congr_fun measurableSet_Ioi (fun t _ => by simp only [lapComb]; ring)
    have j1 : IntegrableOn (fun t : ℝ => (r : ℂ) * ((I - 2 * (t : ℂ)) ^ 2 * lapE r t * lapW t) +
        (I - 2 * (t : ℂ)) ^ 1 * lapE r t * lapW t) (Ioi 0) := (i2.const_mul _).add i1
    have j2 : IntegrableOn (fun t : ℝ => (r : ℂ) * ((I - 2 * (t : ℂ)) ^ 0 * lapE r t * lapW t))
      (Ioi 0) := i0.const_mul _
    have j3 : IntegrableOn (fun t : ℝ => (r : ℂ) * ((I - 2 * (t : ℂ)) ^ 2 * lapE r t * lapW t))
      (Ioi 0) := i2.const_mul _
    rw [e, integral_add j1 j2, integral_add j3 i1, integral_const_mul, integral_const_mul]
    rfl
  rw [← hsum]
  have h2I : (2 * I) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have := (div_eq_zero_iff.1 hibp).resolve_right h2I
  exact this

/-! ### Back to `H₀⁽¹⁾` -/

/-- Substituting `u = 2rt` in Hankel's integral: `hankelInt r = √(2r) e^{-ir} Q₀(r)`. -/
theorem hankelInt_eq_lapQ {r : ℝ} (hr : 0 < r) :
    hankelInt r = (Real.sqrt (2 * r) : ℂ) * Complex.exp (-(r : ℂ) * I) * lapQ 0 r := by
  have h2r : 0 < 2 * r := by positivity
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hcv := integral_comp_mul_left_Ioi
    (fun u => (hankelWeight u : ℂ) * hankelKernel (r : ℂ) u) 0 h2r
  simp only [mul_zero] at hcv
  have hpt : ∀ t ∈ Ioi (0 : ℝ), (2 * r : ℂ) * ((hankelWeight (2 * r * t) : ℂ) *
      hankelKernel (r : ℂ) (2 * r * t)) = (Real.sqrt (2 * r) : ℂ) *
      Complex.exp (-(r : ℂ) * I) * ((I - 2 * (t : ℂ)) ^ 0 * lapE r t * lapW t) := by
    intro t ht
    have ht' : (0 : ℝ) < t := ht
    have hk : hankelKernel (r : ℂ) (2 * r * t) = (1 + I * (t : ℂ)) ^ (-(1 / 2 : ℂ)) := by
      rw [hankelKernel]; congr 2; push_cast; field_simp
    have hw : (2 * r) * hankelWeight (2 * r * t) =
        Real.sqrt (2 * r) * Real.exp (-(2 * r * t)) * t ^ (-(1 / 2 : ℝ)) := by
      rw [hankelWeight, Real.mul_rpow h2r.le ht'.le, Real.sqrt_eq_rpow]
      have : (2 * r) * (2 * r) ^ ((1 / 2 : ℝ) - 1) = (2 * r) ^ (1 / 2 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (2 * r)]
        rw [← Real.rpow_add h2r]; norm_num
      rw [show ((1 / 2 : ℝ) - 1) = -(1 / 2) by norm_num] at this ⊢
      rw [← this]; ring
    have he : Complex.exp (-(r : ℂ) * I) * lapE r t = (Real.exp (-(2 * r * t)) : ℂ) := by
      rw [lapE, ← Complex.exp_add, Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [hk, lapW, pow_zero, one_mul]
    calc (2 * r : ℂ) * ((hankelWeight (2 * r * t) : ℂ) * (1 + I * (t : ℂ)) ^ (-(1 / 2 : ℂ)))
        = (((2 * r) * hankelWeight (2 * r * t) : ℝ) : ℂ) *
            (1 + I * (t : ℂ)) ^ (-(1 / 2 : ℂ)) := by push_cast; ring
      _ = _ := by
        rw [hw]; push_cast
        rw [show (Real.sqrt (2 * r) : ℂ) * Complex.exp (-(r : ℂ) * I) *
          (lapE r t * ((t ^ (-(1 / 2 : ℝ)) : ℝ) * (1 + I * (t : ℂ)) ^ (-(1 / 2 : ℂ)))) =
          (Real.sqrt (2 * r) : ℂ) * (Complex.exp (-(r : ℂ) * I) * lapE r t) *
          (((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (1 + I * (t : ℂ)) ^ (-(1 / 2 : ℂ))) by ring, he]
        push_cast; ring
  have hint : hankelInt r = (2 * r : ℂ) * ∫ t in Ioi (0 : ℝ),
      (hankelWeight (2 * r * t) : ℂ) * hankelKernel (r : ℂ) (2 * r * t) := by
    rw [hcv, hankelInt, Complex.real_smul]
    have : ((2 * r)⁻¹ : ℝ) = ((2 * r : ℝ)⁻¹) := rfl
    push_cast
    field_simp
  rw [hint, ← integral_const_mul, setIntegral_congr_fun measurableSet_Ioi hpt,
    integral_const_mul, lapQ]

/-- The Laplace form of the Hankel function:
`H₀⁽¹⁾(r) = (2/π) e^{-iπ/4} ∫₀^∞ e^{r(i - 2t)} t^{-1/2} (1 + it)^{-1/2} dt` for `r > 0`. -/
theorem hankel0_eq_lapQ {r : ℝ} (hr : 0 < r) :
    hankel0 r = (2 / Real.pi : ℂ) * Complex.exp (-((Real.pi / 4 : ℝ) : ℂ) * I) * lapQ 0 r := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hpiC : (Real.sqrt Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have hs : Real.sqrt (2 / (Real.pi * r)) * Real.sqrt (2 * r) / Real.sqrt Real.pi =
      2 / Real.pi := by
    rw [← Real.sqrt_mul (by positivity), show 2 / (Real.pi * r) * (2 * r) = 4 / Real.pi by
      field_simp; ring, Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), div_div, ← Real.sqrt_mul Real.pi_pos.le,
      Real.sqrt_mul_self Real.pi_pos.le]
  have hsC : (Real.sqrt (2 / (Real.pi * r)) : ℂ) * (Real.sqrt (2 * r) : ℂ) =
      (2 / Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) := by
    rw [div_eq_iff hpi.ne'] at hs; exact_mod_cast hs
  have hex : Complex.exp (((r - Real.pi / 4 : ℝ) : ℂ) * I) * Complex.exp (-(r : ℂ) * I) =
      Complex.exp (-((Real.pi / 4 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hankel0, hankelLead, hankelInt_eq_lapQ hr, div_eq_iff hpiC]
  linear_combination (Complex.exp (((r - Real.pi / 4 : ℝ) : ℂ) * I) * Complex.exp (-(r : ℂ) * I) *
    lapQ 0 r) * hsC + (2 / Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) * lapQ 0 r * hex

/-- The constant `(2/π) e^{-iπ/4}` of the Laplace form. -/
noncomputable def lapConst : ℂ :=
  (2 / Real.pi : ℂ) * Complex.exp (-((Real.pi / 4 : ℝ) : ℂ) * I)

/-- `H₀⁽¹⁾'(r)`, through the Laplace form. -/
noncomputable def hankel0Deriv (r : ℝ) : ℂ := lapConst * lapQ 1 r

/-- `H₀⁽¹⁾''(r)`, through the Laplace form. -/
noncomputable def hankel0Deriv2 (r : ℝ) : ℂ := lapConst * lapQ 2 r

theorem hasDerivAt_hankel0 {r : ℝ} (hr : 0 < r) : HasDerivAt hankel0 (hankel0Deriv r) r := by
  refine ((hasDerivAt_lapQ 0 hr).const_mul lapConst).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hr] with x hx
  exact hankel0_eq_lapQ hx

theorem hasDerivAt_hankel0Deriv {r : ℝ} (hr : 0 < r) :
    HasDerivAt hankel0Deriv (hankel0Deriv2 r) r :=
  (hasDerivAt_lapQ 1 hr).const_mul lapConst

/-- **Bessel's equation of order zero for `H₀⁽¹⁾`**: on `(0, ∞)`,
`H₀⁽¹⁾'' + H₀⁽¹⁾' / r + H₀⁽¹⁾ = 0`, with `hankel0Deriv` and `hankel0Deriv2` the first and
second derivatives (`hasDerivAt_hankel0`, `hasDerivAt_hankel0Deriv`). -/
theorem hankel0_bessel_ode {r : ℝ} (hr : 0 < r) :
    hankel0Deriv2 r + hankel0Deriv r / r + hankel0 r = 0 := by
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h := lapQ_ode hr
  rw [hankel0Deriv2, hankel0Deriv, hankel0_eq_lapQ hr, ← lapConst]
  field_simp
  linear_combination lapConst * h

/-- **The radial Helmholtz equation for the 2D Green's function**: the profile
`g(ρ) = (i/4) H₀⁽¹⁾(kρ)` of `Φ_k(x) = g(|x|)` satisfies `g'' + g'/ρ + k² g = 0` on `(0, ∞)`,
which is `(Δ + k²) Φ_k = 0` on `ℝ² \ {0}` written in polar coordinates. -/
theorem green2D_radial_ode {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ) :
    HasDerivAt (fun ρ : ℝ => I / 4 * hankel0 (k * ρ)) (I / 4 * k * hankel0Deriv (k * ρ)) ρ ∧
    HasDerivAt (fun ρ : ℝ => I / 4 * k * hankel0Deriv (k * ρ))
      (I / 4 * k ^ 2 * hankel0Deriv2 (k * ρ)) ρ ∧
    I / 4 * k ^ 2 * hankel0Deriv2 (k * ρ) + I / 4 * k * hankel0Deriv (k * ρ) / ρ +
      (k : ℂ) ^ 2 * (I / 4 * hankel0 (k * ρ)) = 0 := by
  have hkρ : 0 < k * ρ := mul_pos hk hρ
  have hlin : HasDerivAt (fun ρ : ℝ => k * ρ) k ρ := by
    simpa using (hasDerivAt_id ρ).const_mul k
  refine ⟨?_, ?_, ?_⟩
  · have := ((hasDerivAt_hankel0 hkρ).scomp ρ hlin).const_mul (I / 4)
    convert this using 1 <;> first | rfl | (rw [Complex.real_smul]; ring)
  · have := ((hasDerivAt_hankel0Deriv hkρ).scomp ρ hlin).const_mul (I / 4 * k)
    convert this using 1 <;> first | rfl | (rw [Complex.real_smul]; ring)
  · have h := hankel0_bessel_ode hkρ
    have hρC : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    push_cast at h ⊢
    field_simp at h
    have e : I / 4 * (k : ℂ) ^ 2 * hankel0Deriv2 (k * ρ) + I / 4 * k * hankel0Deriv (k * ρ) / ρ +
        (k : ℂ) ^ 2 * (I / 4 * hankel0 (k * ρ)) = I / 4 * k / ρ * (hankel0Deriv2 (k * ρ) * k * ρ +
        hankel0Deriv (k * ρ) + k * ρ * hankel0 (k * ρ)) := by
      field_simp
    rw [e, h]; ring

end MathlibExt.Analysis.Scattering.HankelBesselODE2D
