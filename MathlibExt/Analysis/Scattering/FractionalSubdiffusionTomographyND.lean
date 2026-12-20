/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib

/-!
# Fractional subdiffusion tomography in `ℝᵈ` (Caputo, Mittag-Leffler, Laplace domain)

Time-fractional diffusion `∂_t^α u = Δu` (Caputo, `0 < α`), `u(0) = u₀`, has Fourier solution
`û(ξ, t) = E_α(-t^α ‖ξ‖²) û₀(ξ)`. This file defines the Mittag-Leffler function by its power series
and proves the analytic facts the inverse problem rests on, then the Fourier-side recovery.

## Main results

* `summable_mlTerm`, `continuous_mittagLeffler`, `mittagLeffler_zero_arg`, `mittagLeffler_one`:
  `E_α` is entire on `ℝ` for `α > 0`, continuous, `E_α(0) = 1`, `E_1 = exp`.
* `laplace_mittagLeffler`: `∫₀^∞ e^{-st} E_α(-λ t^α) dt = s^{α-1}/(s^α + λ)` for `|λ| < s^α`;
  `laplace_caputo_relation`: the Laplace-domain Caputo equation `s^α L - s^{α-1} = -λ L`.
* `mlRelax_volterra`: `E_α(-λ t^α)` solves the integrated (Volterra) Caputo equation
  `y = 1 - λ I^α y`, via the Beta integral `integral_sub_rpow_mul_rpow`.
* `one_sub_mul_le_mittagLeffler_neg`: `E_α(-x) ≥ 1 - x (E_α(1) - 1)` on `[0, 1]`.
* Fourier-side inverse problem (`subdiffData`): exact recovery `subdiff_recover`, uniqueness
  `subdiff_eqOn_of_data_eq`, stability `norm_sub_le_div_multiplier`, bandlimited stability and
  uniqueness for every `α > 0` (`bandlimited_stability`, `bandlimited_unique`), heat case
  `α = 1` everywhere positive but not uniformly stable (`heat_backward_unstable`), and uniqueness
  of the physical initial state through Fourier inversion (`initial_eq_of_subdiffData_eq`).

## Scope

Global positivity of `E_α` on `(-∞, 0]` for `0 < α < 1` (Pollard's complete monotonicity) is not
proved; it is the named hypothesis `MittagLefflerPositive`, discharged for `α = 1`. The Caputo
equation is used in its Volterra and Laplace forms; the pointwise Caputo derivative of `E_α` and the
mild (polynomial) ill-posedness rate for `α < 1` are not formalized.
-/

@[expose] public section

namespace MathlibExt.Analysis.Scattering.FractionalSubdiffusionTomographyND

open Real Filter Topology MeasureTheory FourierTransform

noncomputable section

variable {d : ℕ}

/-- Gamma growth from log-convexity: for `x > 1`, `a > 0`,
`(x - 1) ^ a * Γ(x) ≤ Γ(x + a)`. -/
theorem rpow_mul_Gamma_le_Gamma_add {x a : ℝ} (hx : 1 < x) (ha : 0 < a) :
    (x - 1) ^ a * Gamma x ≤ Gamma (x + a) := by
  have hc := convexOn_log_Gamma.slope_mono_adjacent (x := x - 1) (y := x) (z := x + a)
    (by simp; linarith) (by simp; linarith) (by linarith) (by linarith)
  have h0 : 0 < x - 1 := by linarith
  have hG : Gamma x = (x - 1) * Gamma (x - 1) := by
    have := Real.Gamma_add_one (s := x - 1) (by linarith)
    simpa using this
  have hGp : 0 < Gamma (x - 1) := Gamma_pos_of_pos h0
  have hGx : 0 < Gamma x := Gamma_pos_of_pos (by linarith)
  have hGa : 0 < Gamma (x + a) := Gamma_pos_of_pos (by linarith)
  simp only [Function.comp, sub_sub_cancel, div_one, add_sub_cancel_left] at hc
  rw [hG, Real.log_mul h0.ne' hGp.ne'] at hc
  have h2 : a * Real.log (x - 1) ≤
      Real.log (Gamma (x + a)) - Real.log ((x - 1) * Gamma (x - 1)) := by
    rw [Real.log_mul h0.ne' hGp.ne']
    have := (le_div_iff₀ ha).1 hc
    linarith
  rw [← hG] at h2
  have h3 : Real.log ((x - 1) ^ a * Gamma x) ≤ Real.log (Gamma (x + a)) := by
    rw [Real.log_mul (by positivity) hGx.ne', Real.log_rpow h0]; linarith
  exact (Real.log_le_log_iff (by positivity) hGa).1 h3


/-- The `n`-th Mittag-Leffler term `x ^ n / Γ(α n + 1)`. -/
noncomputable def mlTerm (α x : ℝ) (n : ℕ) : ℝ := x ^ n / Gamma (α * n + 1)

/-- The one-parameter Mittag-Leffler function `E_α(x) = ∑ₙ xⁿ / Γ(α n + 1)`, defined by its
power series (it is not in Mathlib). -/
noncomputable def mittagLeffler (α x : ℝ) : ℝ := ∑' n, mlTerm α x n

/-- Ratio bound for consecutive Mittag-Leffler terms, `n ≥ 1`. -/
theorem norm_mlTerm_succ_le {α : ℝ} (hα : 0 < α) (x : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ‖mlTerm α x (n + 1)‖ ≤ |x| / (α * n) ^ α * ‖mlTerm α x n‖ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hαn : 0 < α * n := by positivity
  have h := rpow_mul_Gamma_le_Gamma_add (x := α * n + 1) (a := α) (by linarith) hα
  have hG : 0 < Gamma (α * n + 1) := Gamma_pos_of_pos (by linarith)
  have hP : 0 < (α * n) ^ α := by positivity
  simp only [add_sub_cancel_right] at h
  have e : α * ((n + 1 : ℕ) : ℝ) + 1 = α * n + 1 + α := by push_cast; ring
  simp only [mlTerm, Real.norm_eq_abs, abs_div, abs_pow, e]
  rw [abs_of_pos (Gamma_pos_of_pos (by linarith)), abs_of_pos hG, pow_succ]
  rw [div_mul_div_comm, div_le_div_iff₀ (Gamma_pos_of_pos (by linarith)) (by positivity)]
  have hx : 0 ≤ |x| ^ n * |x| := by positivity
  calc |x| ^ n * |x| * ((α * n) ^ α * Gamma (α * n + 1))
      ≤ |x| ^ n * |x| * Gamma (α * n + 1 + α) := mul_le_mul_of_nonneg_left h hx
    _ = |x| * |x| ^ n * Gamma (α * n + 1 + α) := by ring

/-- For `α > 0` the Mittag-Leffler series converges at every real `x` (`E_α` is entire on `ℝ`). -/
theorem summable_mlTerm {α : ℝ} (hα : 0 < α) (x : ℝ) : Summable (mlTerm α x) := by
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  have ht : Tendsto (fun n : ℕ => (α * n) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα).comp
      (Tendsto.const_mul_atTop hα tendsto_natCast_atTop_atTop)
  have hev := ht.eventually_ge_atTop (2 * |x| + 1)
  filter_upwards [hev, eventually_ge_atTop 1] with n hn h1
  refine (norm_mlTerm_succ_le hα x h1).trans ?_
  have hP : 0 < (α * n) ^ α := by linarith [abs_nonneg x]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [div_le_iff₀ hP]; linarith [abs_nonneg x]

/-- `E_α(0) = 1`. -/
theorem mittagLeffler_zero_arg (α : ℝ) : mittagLeffler α 0 = 1 := by
  unfold mittagLeffler
  rw [tsum_eq_single 0]
  · simp [mlTerm]
  · intro b hb; simp [mlTerm, zero_pow hb]

/-- `E_1 = exp`. -/
theorem mittagLeffler_one (x : ℝ) : mittagLeffler 1 x = Real.exp x := by
  unfold mittagLeffler mlTerm
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  congr 1; ext n
  rw [one_mul, Real.Gamma_nat_eq_factorial]

/-- For `α > 0`, `E_α` is continuous on `ℝ` (Weierstrass M-test on bounded intervals). -/
theorem continuous_mittagLeffler {α : ℝ} (hα : 0 < α) : Continuous (mittagLeffler α) := by
  refine continuous_iff_continuousAt.2 fun x0 => ?_
  set R := |x0| + 1
  have hc : ContinuousOn (mittagLeffler α) (Set.Icc (-R) R) := by
    refine continuousOn_tsum (u := fun n => mlTerm α R n) (fun n => ?_) (summable_mlTerm hα R) ?_
    · exact ((continuous_pow n).div_const _).continuousOn
    · intro n x hx
      have hR : |x| ≤ R := abs_le.2 ⟨hx.1, hx.2⟩
      have hG : 0 < Gamma (α * n + 1) := Gamma_pos_of_pos (by positivity)
      simp only [mlTerm, Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hG]
      gcongr
  refine hc.continuousAt (Icc_mem_nhds ?_ ?_) <;>
    · have := le_abs_self x0; have := neg_abs_le x0; linarith



/-- The `n`-th summand of the Laplace transform of `E_α(c t^α)`, written as a Gamma integrand. -/
noncomputable def lapTerm (α s c : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  c ^ n / Gamma (α * n + 1) * (t ^ (α * n + 1 - 1) * Real.exp (-(s * t)))

/-- Each Laplace summand integrates to `cⁿ s^{-(α n + 1)}`. -/
theorem integral_lapTerm {α s : ℝ} (hα : 0 < α) (hs : 0 < s) (c : ℝ) (n : ℕ) :
    ∫ t in Set.Ioi 0, lapTerm α s c n t = c ^ n * (1 / s) ^ (α * n + 1) := by
  have hG : 0 < Gamma (α * n + 1) := Gamma_pos_of_pos (by positivity)
  unfold lapTerm
  rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) hs]
  field_simp

/-- Each Laplace summand is integrable on `(0, ∞)`. -/
theorem integrable_lapTerm {α s : ℝ} (hα : 0 < α) (hs : 0 < s) (c : ℝ) (n : ℕ) :
    Integrable (lapTerm α s c n) (volume.restrict (Set.Ioi 0)) := by
  unfold lapTerm
  refine Integrable.const_mul ?_ _
  refine Integrable.of_integral_ne_zero ?_
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) hs]
  exact (mul_pos (by positivity) (Gamma_pos_of_pos (by positivity))).ne'


/-- On `t > 0` the Laplace summand is `e^{-st}` times the Mittag-Leffler term of `c t^α`. -/
theorem lapTerm_eq {α s : ℝ} (c : ℝ) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    lapTerm α s c n t = Real.exp (-(s * t)) * mlTerm α (c * t ^ α) n := by
  have e : t ^ (α * n + 1 - 1) = (t ^ α) ^ n := by
    rw [add_sub_cancel_right, Real.rpow_mul ht.le, Real.rpow_natCast]
  unfold lapTerm mlTerm
  rw [e, mul_pow]; ring

/-- Norm of a Laplace summand on `t > 0`. -/
theorem norm_lapTerm {α s : ℝ} (hα : 0 < α) (c : ℝ) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖lapTerm α s c n t‖ = lapTerm α s |c| n t := by
  unfold lapTerm
  have hG : 0 < Gamma (α * n + 1) := Gamma_pos_of_pos (by positivity)
  have hp : 0 < t ^ (α * n + 1 - 1) * Real.exp (-(s * t)) := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_pos hG, abs_of_pos hp]

/-- Geometric rewriting `cⁿ (1/s)^{α n + 1} = (1/s) (c (1/s)^α)ⁿ`. -/
theorem rpow_geom {s : ℝ} (hs : 0 < s) (α c : ℝ) (n : ℕ) :
    c ^ n * (1 / s) ^ (α * n + 1) = 1 / s * (c * (1 / s) ^ α) ^ n := by
  have h1 : 0 < 1 / s := by positivity
  rw [Real.rpow_add h1, Real.rpow_one, Real.rpow_mul h1.le, Real.rpow_natCast, mul_pow]; ring

/-- **Laplace transform of the Mittag-Leffler relaxation.** For `α > 0`, `s > 0` and
`|λ| < s^α`,
`∫₀^∞ e^{-st} E_α(-λ t^α) dt = s^{α-1} / (s^α + λ)`. -/
theorem laplace_mittagLeffler {α s lam : ℝ} (hα : 0 < α) (hs : 0 < s) (hl : |lam| < s ^ α) :
    ∫ t in Set.Ioi 0, Real.exp (-(s * t)) * mittagLeffler α (-lam * t ^ α) =
      s ^ (α - 1) / (s ^ α + lam) := by
  have hsa : 0 < s ^ α := by positivity
  have h1 : 0 < 1 / s := by positivity
  have hr : (1 / s) ^ α = 1 / s ^ α := by rw [Real.div_rpow zero_le_one hs.le, Real.one_rpow]
  have hq : |lam| * (1 / s) ^ α < 1 := by
    rw [hr, mul_one_div, div_lt_one hsa]; exact hl
  have hcongr : Set.EqOn (fun t => Real.exp (-(s * t)) * mittagLeffler α (-lam * t ^ α))
      (fun t => ∑' n, lapTerm α s (-lam) n t) (Set.Ioi 0) := by
    intro t ht
    simp only [mittagLeffler]
    rw [← tsum_mul_left]
    exact tsum_congr fun n => (lapTerm_eq (-lam) n ht).symm
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  rw [← integral_tsum_of_summable_integral_norm (fun n => integrable_lapTerm hα hs _ n)]
  · simp_rw [integral_lapTerm hα hs, rpow_geom hs]
    rw [tsum_mul_left, tsum_geometric_of_abs_lt_one]
    · rw [hr, Real.rpow_sub_one hs.ne']
      have : s ^ α + lam ≠ 0 := by
        have := neg_abs_le lam; linarith
      field_simp
      rw [sub_neg_eq_add, div_self this]
    · rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < (1 / s) ^ α)]; exact hq
  · have hn : ∀ n, ∫ t in Set.Ioi 0, ‖lapTerm α s (-lam) n t‖ =
        1 / s * (|lam| * (1 / s) ^ α) ^ n := by
      intro n
      rw [setIntegral_congr_fun measurableSet_Ioi (g := lapTerm α s |(-lam)| n)
        (fun t ht => norm_lapTerm hα (-lam) n (Set.mem_Ioi.mp ht)), integral_lapTerm hα hs,
        rpow_geom hs, abs_neg]
    simp_rw [hn]
    exact (summable_geometric_of_lt_one (by positivity) hq).mul_left _


/-- Beta integral on `[0, t]`:
`∫₀ᵗ (t - τ)^{α-1} τ^β dτ = Γ(α) Γ(β+1) / Γ(α+β+1) · t^{α+β}`. -/
theorem integral_sub_rpow_mul_rpow {α β t : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (ht : 0 < t) :
    ∫ τ in (0 : ℝ)..t, (t - τ) ^ (α - 1) * τ ^ β =
      Gamma α * Gamma (β + 1) / Gamma (α + β + 1) * t ^ (α + β) := by
  have hc := Complex.betaIntegral_scaled ((β : ℂ) + 1) (α : ℂ) ht
  have hG := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (β : ℂ) + 1) (t := (α : ℂ))
    (by simp; linarith) (by simpa using hα)
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have hcongr : Set.EqOn (fun τ : ℝ => (((t - τ) ^ (α - 1) * τ ^ β : ℝ) : ℂ))
      (fun τ : ℝ => (τ : ℂ) ^ ((β : ℂ) + 1 - 1) * ((t : ℂ) - τ) ^ ((α : ℂ) - 1))
      (Set.uIcc 0 t) := by
    intro τ hτ
    rw [Set.uIcc_of_le ht.le] at hτ
    simp only
    rw [Complex.ofReal_mul, Complex.ofReal_cpow (by linarith [hτ.2]),
      Complex.ofReal_cpow hτ.1, add_sub_cancel_right]
    push_cast; ring
  rw [intervalIntegral.integral_congr hcongr, hc]
  have hpos : 0 < Gamma (α + β + 1) := Gamma_pos_of_pos (by linarith)
  have hne : Complex.Gamma ((β : ℂ) + 1 + α) ≠ 0 := by
    have : ((β : ℂ) + 1 + α) = ((α + β + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.Gamma_ofReal]; exact_mod_cast hpos.ne'
  have hB : ((β : ℂ) + 1).betaIntegral α =
      Complex.Gamma ((β : ℂ) + 1) * Complex.Gamma α / Complex.Gamma ((β : ℂ) + 1 + α) := by
    rw [hG]; field_simp
  rw [hB]
  have e1 : ((β : ℂ) + 1 + α) = ((α + β + 1 : ℝ) : ℂ) := by push_cast; ring
  have e2 : ((β : ℂ) + 1) = ((β + 1 : ℝ) : ℂ) := by push_cast; ring
  have e3 : ((β : ℂ) + 1 + α - 1) = ((α + β : ℝ) : ℂ) := by push_cast; ring
  rw [e3, e1, e2, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    ← Complex.ofReal_cpow ht.le]
  push_cast; ring


/-- The Riemann–Liouville fractional integral `I^α f(t) = Γ(α)⁻¹ ∫₀ᵗ (t - τ)^{α-1} f(τ) dτ`. -/
noncomputable def rlIntegral (α : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  1 / Gamma α * ∫ τ in (0 : ℝ)..t, (t - τ) ^ (α - 1) * f τ

/-- The Mittag-Leffler relaxation `t ↦ E_α(-λ t^α)` (the Fourier mode of subdiffusion). -/
noncomputable def mlRelax (α lam t : ℝ) : ℝ := mittagLeffler α (-lam * t ^ α)

/-- Mittag-Leffler term at `c τ^α`, `τ ≥ 0`. -/
theorem mlTerm_rpow {α τ : ℝ} (hτ : 0 ≤ τ) (c : ℝ) (n : ℕ) :
    mlTerm α (c * τ ^ α) n = c ^ n / Gamma (α * n + 1) * τ ^ (α * n) := by
  unfold mlTerm
  rw [mul_pow, Real.rpow_mul hτ, Real.rpow_natCast]; ring

/-- Riemann–Liouville kernel against one Mittag-Leffler term. -/
theorem integral_kernel_mlTerm {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (c : ℝ) (n : ℕ) :
    ∫ τ in Set.Ioc 0 t, (t - τ) ^ (α - 1) * mlTerm α (c * τ ^ α) n =
      c ^ n * Gamma α / Gamma (α * (n + 1 : ℕ) + 1) * (t ^ α) ^ (n + 1) := by
  have hG : 0 < Gamma (α * n + 1) := Gamma_pos_of_pos (by positivity)
  rw [setIntegral_congr_fun measurableSet_Ioc (g := fun τ => c ^ n / Gamma (α * n + 1) *
      ((t - τ) ^ (α - 1) * τ ^ (α * n))) (fun τ hτ => by
        simp only; rw [mlTerm_rpow hτ.1.le]; ring)]
  rw [integral_const_mul, ← intervalIntegral.integral_of_le ht.le,
    integral_sub_rpow_mul_rpow hα (by positivity) ht]
  have e1 : α + α * n + 1 = α * (n + 1 : ℕ) + 1 := by push_cast; ring
  have e2 : t ^ (α + α * n) = (t ^ α) ^ (n + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; congr 1; push_cast; ring
  rw [e1, e2]; field_simp

/-- The kernel times one Mittag-Leffler term is integrable on `(0, t]`. -/
theorem integrableOn_kernel_mlTerm {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (c : ℝ) (n : ℕ) :
    IntegrableOn (fun τ => (t - τ) ^ (α - 1) * mlTerm α (c * τ ^ α) n) (Set.Ioc 0 t) := by
  have hG : 0 < Gamma (α * n + 1) := Gamma_pos_of_pos (by positivity)
  have hI : IntegrableOn (fun τ => (t - τ) ^ (α - 1) * τ ^ (α * n)) (Set.Ioc 0 t) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [← intervalIntegral.integral_of_le ht.le,
      integral_sub_rpow_mul_rpow hα (by positivity) ht]
    have := Gamma_pos_of_pos hα
    have := Gamma_pos_of_pos (by positivity : (0 : ℝ) < α * n + 1)
    have := Gamma_pos_of_pos (by positivity : (0 : ℝ) < α + α * n + 1)
    positivity
  refine IntegrableOn.congr_fun (hI.const_mul (c ^ n / Gamma (α * n + 1))) (fun τ hτ => ?_)
    measurableSet_Ioc
  rw [mlTerm_rpow hτ.1.le]; ring

/-- Norm of the kernel times one Mittag-Leffler term on `(0, t]`. -/
theorem norm_kernel_mlTerm {α t : ℝ} (hα : 0 < α) (c : ℝ) (n : ℕ) {τ : ℝ}
    (hτ : τ ∈ Set.Ioc 0 t) :
    ‖(t - τ) ^ (α - 1) * mlTerm α (c * τ ^ α) n‖ =
      (t - τ) ^ (α - 1) * mlTerm α (|c| * τ ^ α) n := by
  have hG : 0 < Gamma (α * n + 1) := Gamma_pos_of_pos (by positivity)
  have h1 : 0 ≤ (t - τ) ^ (α - 1) := Real.rpow_nonneg (by linarith [hτ.2]) _
  have h2 : 0 ≤ τ ^ (α * n) := Real.rpow_nonneg hτ.1.le _
  rw [mlTerm_rpow hτ.1.le, mlTerm_rpow hτ.1.le, Real.norm_eq_abs, abs_mul, abs_of_nonneg h1,
    abs_mul, abs_div, abs_pow, abs_of_pos hG, abs_of_nonneg h2]

/-- **Integrated Caputo equation.** For `α > 0`, `t > 0` and every real `λ`,
`y(t) = E_α(-λ t^α)` solves the Volterra form of `∂_t^α y = -λ y`, `y(0) = 1`:
`y(t) = 1 - λ · I^α y(t)`. -/
theorem mlRelax_volterra {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (lam : ℝ) :
    mlRelax α lam t = 1 - lam * rlIntegral α (mlRelax α lam) t := by
  by_cases hl : lam = 0
  · subst hl; simp [mlRelax, mittagLeffler_zero_arg]
  have hGa : 0 < Gamma α := Gamma_pos_of_pos hα
  have hcongr : Set.EqOn (fun τ => (t - τ) ^ (α - 1) * mlRelax α lam τ)
      (fun τ => ∑' n, (t - τ) ^ (α - 1) * mlTerm α (-lam * τ ^ α) n) (Set.Ioc 0 t) := by
    intro τ _
    simp only [mlRelax, mittagLeffler]
    rw [tsum_mul_left]
  have hsum : Summable fun n =>
      ∫ τ in Set.Ioc 0 t, ‖(t - τ) ^ (α - 1) * mlTerm α (-lam * τ ^ α) n‖ := by
    have e : ∀ n : ℕ,
        ∫ τ in Set.Ioc 0 t, ‖(t - τ) ^ (α - 1) * mlTerm α (-lam * τ ^ α) n‖ =
        Gamma α / |lam| * mlTerm α (|lam| * t ^ α) (n + 1) := by
      intro n
      rw [setIntegral_congr_fun measurableSet_Ioc
          (fun τ hτ => norm_kernel_mlTerm hα (-lam) n hτ),
        integral_kernel_mlTerm hα ht, abs_neg]
      unfold mlTerm
      have : 0 < |lam| := abs_pos.2 hl
      rw [mul_pow, pow_succ |lam|]; field_simp
    simp_rw [e]
    exact ((summable_nat_add_iff 1).2 (summable_mlTerm hα _)).mul_left _
  have hI : ∫ τ in (0 : ℝ)..t, (t - τ) ^ (α - 1) * mlRelax α lam τ =
      ∑' n, (-lam) ^ n * Gamma α / Gamma (α * (n + 1 : ℕ) + 1) * (t ^ α) ^ (n + 1) := by
    rw [intervalIntegral.integral_of_le ht.le, setIntegral_congr_fun measurableSet_Ioc hcongr,
      ← integral_tsum_of_summable_integral_norm
        (fun n => integrableOn_kernel_mlTerm hα ht _ n) hsum]
    exact tsum_congr fun n => integral_kernel_mlTerm hα ht _ n
  have hS := summable_mlTerm hα (-lam * t ^ α)
  rw [rlIntegral, hI, mlRelax, mittagLeffler, hS.tsum_eq_zero_add]
  have h0 : mlTerm α (-lam * t ^ α) 0 = 1 := by simp [mlTerm]
  rw [h0, ← tsum_mul_left, ← tsum_mul_left]
  rw [sub_eq_add_neg, ← tsum_neg]
  congr 1
  refine tsum_congr fun n => ?_
  unfold mlTerm
  rw [mul_pow, pow_succ (-lam)]
  field_simp


/-- `|mlTerm α (-x) n| = mlTerm α x n` for `x ≥ 0`. -/
theorem mlTerm_neg_abs {α : ℝ} (hα : 0 < α) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    ‖mlTerm α (-x) n‖ = mlTerm α x n := by
  have hG : 0 < Gamma (α * n + 1) := Gamma_pos_of_pos (by positivity)
  rw [mlTerm, mlTerm, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_nonneg hx,
    abs_of_pos hG]

/-- `|E_α(-x) - 1| ≤ E_α(x) - 1` for `x ≥ 0`. -/
theorem abs_mittagLeffler_neg_sub_one_le {α : ℝ} (hα : 0 < α) {x : ℝ} (hx : 0 ≤ x) :
    |mittagLeffler α (-x) - 1| ≤ mittagLeffler α x - 1 := by
  have h0 : ∀ y, mlTerm α y 0 = 1 := fun y => by simp [mlTerm]
  rw [mittagLeffler, mittagLeffler, (summable_mlTerm hα (-x)).tsum_eq_zero_add,
    (summable_mlTerm hα x).tsum_eq_zero_add, h0, h0, add_sub_cancel_left, add_sub_cancel_left]
  have hs : Summable fun n => ‖mlTerm α (-x) (n + 1)‖ := by
    simp_rw [mlTerm_neg_abs hα hx]; exact (summable_nat_add_iff 1).2 (summable_mlTerm hα x)
  refine (norm_tsum_le_tsum_norm hs).trans (le_of_eq ?_)
  simp_rw [mlTerm_neg_abs hα hx]

/-- `E_α(x) - 1 ≤ x (E_α(1) - 1)` for `0 ≤ x ≤ 1`. -/
theorem mittagLeffler_sub_one_le_mul {α : ℝ} (hα : 0 < α) {x : ℝ} (hx : 0 ≤ x)
    (hx1 : x ≤ 1) :
    mittagLeffler α x - 1 ≤ x * (mittagLeffler α 1 - 1) := by
  have h0 : ∀ y, mlTerm α y 0 = 1 := fun y => by simp [mlTerm]
  rw [mittagLeffler, mittagLeffler, (summable_mlTerm hα x).tsum_eq_zero_add,
    (summable_mlTerm hα 1).tsum_eq_zero_add, h0, h0, add_sub_cancel_left, add_sub_cancel_left,
    ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun n => ?_) ((summable_nat_add_iff 1).2 (summable_mlTerm hα x))
    (((summable_nat_add_iff 1).2 (summable_mlTerm hα 1)).mul_left x)
  have hG : 0 < Gamma (α * ((n + 1 : ℕ) : ℝ) + 1) := Gamma_pos_of_pos (by positivity)
  simp only [mlTerm, one_pow]
  rw [mul_one_div]
  gcongr
  exact pow_le_of_le_one hx hx1 (Nat.succ_ne_zero n)

/-- Quantitative positivity near the origin: `1 - x (E_α(1) - 1) ≤ E_α(-x)` for
`0 ≤ x ≤ 1`. -/
theorem one_sub_mul_le_mittagLeffler_neg {α : ℝ} (hα : 0 < α) {x : ℝ} (hx : 0 ≤ x)
    (hx1 : x ≤ 1) : 1 - x * (mittagLeffler α 1 - 1) ≤ mittagLeffler α (-x) := by
  have h1 := abs_mittagLeffler_neg_sub_one_le hα hx
  have h2 := mittagLeffler_sub_one_le_mul hα hx hx1
  have := neg_abs_le (mittagLeffler α (-x) - 1)
  linarith

/-- For `α = 1` the relaxation is the heat mode `e^{-λ t}`. -/
theorem mlRelax_one (lam t : ℝ) : mlRelax 1 lam t = Real.exp (-(lam * t)) := by
  rw [mlRelax, mittagLeffler_one, Real.rpow_one]; ring_nf

/-- **Laplace-domain Caputo equation.** The Laplace transform `L` of `E_α(-λ t^α)` satisfies
`s^α L - s^{α-1} = -λ L`, the transformed form of `∂_t^α y = -λ y`, `y(0) = 1`. -/
theorem laplace_caputo_relation {α s lam : ℝ} (hα : 0 < α) (hs : 0 < s) (hl : |lam| < s ^ α) :
    let L := ∫ t in Set.Ioi 0, Real.exp (-(s * t)) * mlRelax α lam t
    s ^ α * L - s ^ (α - 1) = -lam * L := by
  intro L
  have hL : L = s ^ (α - 1) / (s ^ α + lam) := laplace_mittagLeffler hα hs hl
  have : s ^ α + lam ≠ 0 := by have := neg_abs_le lam; linarith
  rw [hL]; field_simp; ring



/-- The subdiffusion Fourier multiplier `m(ξ) = E_α(-T^α ‖ξ‖²)`. -/
noncomputable def subdiffMultiplier (α T : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  mlRelax α (‖ξ‖ ^ 2) T

/-- Final-time Fourier data `û(ξ, T) = E_α(-T^α ‖ξ‖²) û₀(ξ)` of `∂_t^α u = Δu` in `ℝᵈ`. -/
noncomputable def subdiffData (α T : ℝ) (u0hat : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (subdiffMultiplier α T ξ : ℂ) * u0hat ξ

/-- Each Fourier mode of the data solves the integrated Caputo equation. -/
theorem subdiffData_volterra {α T : ℝ} (hα : 0 < α) (hT : 0 < T)
    (u0hat : EuclideanSpace ℝ (Fin d) → ℂ) (ξ : EuclideanSpace ℝ (Fin d)) :
    subdiffData α T u0hat ξ =
      u0hat ξ -
        ((‖ξ‖ ^ 2 * rlIntegral α (mlRelax α (‖ξ‖ ^ 2)) T : ℝ) : ℂ) * u0hat ξ := by
  rw [subdiffData, subdiffMultiplier, mlRelax_volterra hα hT]; push_cast; ring

/-- Exact recovery `û₀(ξ) = m(ξ)⁻¹ û(ξ, T)` wherever `m(ξ) ≠ 0`. -/
theorem subdiff_recover {α T : ℝ} {u0hat : EuclideanSpace ℝ (Fin d) → ℂ}
    {ξ : EuclideanSpace ℝ (Fin d)} (h : subdiffMultiplier α T ξ ≠ 0) :
    u0hat ξ = ((subdiffMultiplier α T ξ)⁻¹ : ℝ) * subdiffData α T u0hat ξ := by
  rw [subdiffData, ← mul_assoc, Complex.ofReal_inv, inv_mul_cancel₀ (by exact_mod_cast h),
    one_mul]

/-- Uniqueness on any set where the multiplier does not vanish. -/
theorem subdiff_eqOn_of_data_eq {α T : ℝ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {u0hat v0hat : EuclideanSpace ℝ (Fin d) → ℂ}
    (hS : ∀ ξ ∈ S, subdiffMultiplier α T ξ ≠ 0)
    (hdata : ∀ ξ ∈ S, subdiffData α T u0hat ξ = subdiffData α T v0hat ξ) :
    Set.EqOn u0hat v0hat S := by
  intro ξ hξ
  rw [subdiff_recover (u0hat := u0hat) (hS ξ hξ), subdiff_recover (u0hat := v0hat) (hS ξ hξ),
    hdata ξ hξ]

/-- Pointwise stability `|û₀ - v̂₀| ≤ |Δdata| / |m(ξ)|`. -/
theorem norm_sub_le_div_multiplier {α T : ℝ} {u0hat v0hat : EuclideanSpace ℝ (Fin d) → ℂ}
    {ξ : EuclideanSpace ℝ (Fin d)} (h : subdiffMultiplier α T ξ ≠ 0) :
    ‖u0hat ξ - v0hat ξ‖ ≤
      ‖subdiffData α T u0hat ξ - subdiffData α T v0hat ξ‖ /
        |subdiffMultiplier α T ξ| := by
  have hp : 0 < |subdiffMultiplier α T ξ| := abs_pos.2 h
  rw [le_div_iff₀ hp, subdiffData, subdiffData, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_comm]

/-- Band stability constant `1 - T^α ρ² (E_α(1) - 1)`. -/
noncomputable def bandConst (α T ρ : ℝ) : ℝ := 1 - T ^ α * ρ ^ 2 * (mittagLeffler α 1 - 1)

/-- On the band `‖ξ‖ ≤ ρ` with `T^α ρ² ≤ 1` the multiplier is at least `bandConst`. -/
theorem bandConst_le_multiplier {α T ρ : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    (hsmall : T ^ α * ρ ^ 2 ≤ 1) {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ ≤ ρ) :
    bandConst α T ρ ≤ subdiffMultiplier α T ξ := by
  have hTa : 0 ≤ T ^ α := Real.rpow_nonneg hT _
  have hx : 0 ≤ ‖ξ‖ ^ 2 * T ^ α := by positivity
  have hle : ‖ξ‖ ^ 2 * T ^ α ≤ T ^ α * ρ ^ 2 := by
    rw [mul_comm]; gcongr
  have hE : 0 ≤ mittagLeffler α 1 - 1 := by
    have := abs_mittagLeffler_neg_sub_one_le hα zero_le_one
    linarith [abs_nonneg (mittagLeffler α (-1) - 1)]
  have := one_sub_mul_le_mittagLeffler_neg hα hx (hle.trans hsmall)
  rw [subdiffMultiplier, mlRelax, bandConst, neg_mul]
  calc 1 - T ^ α * ρ ^ 2 * (mittagLeffler α 1 - 1)
      ≤ 1 - ‖ξ‖ ^ 2 * T ^ α * (mittagLeffler α 1 - 1) := by gcongr
    _ ≤ _ := this

/-- **Bandlimited Lipschitz stability.** On `‖ξ‖ ≤ ρ`, `|û₀ - v̂₀| ≤ |Δdata| / bandConst`. -/
theorem bandlimited_stability {α T ρ : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    (hsmall : T ^ α * ρ ^ 2 ≤ 1) (hc : 0 < bandConst α T ρ)
    {u0hat v0hat : EuclideanSpace ℝ (Fin d) → ℂ} {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : ‖ξ‖ ≤ ρ) :
    ‖u0hat ξ - v0hat ξ‖ ≤
      ‖subdiffData α T u0hat ξ - subdiffData α T v0hat ξ‖ / bandConst α T ρ := by
  have hm := bandConst_le_multiplier (d := d) hα hT hsmall hξ
  have hpos : 0 < subdiffMultiplier α T ξ := hc.trans_le hm
  refine (norm_sub_le_div_multiplier hpos.ne').trans ?_
  rw [abs_of_pos hpos]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hc hm

/-- **Bandlimited uniqueness** for every `α > 0`: initial data supported in `‖ξ‖ ≤ ρ` are
determined by the final-time data when `T^α ρ² ≤ 1` and `bandConst > 0`. -/
theorem bandlimited_unique {α T ρ : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    (hsmall : T ^ α * ρ ^ 2 ≤ 1) (hc : 0 < bandConst α T ρ)
    {u0hat v0hat : EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : ∀ ξ, ρ < ‖ξ‖ → u0hat ξ = 0) (hv : ∀ ξ, ρ < ‖ξ‖ → v0hat ξ = 0)
    (hdata : ∀ ξ, subdiffData α T u0hat ξ = subdiffData α T v0hat ξ) : u0hat = v0hat := by
  funext ξ
  rcases le_or_gt ‖ξ‖ ρ with h | h
  · have := bandlimited_stability (u0hat := u0hat) (v0hat := v0hat) hα hT hsmall hc h
    rw [hdata ξ, sub_self, norm_zero, zero_div] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  · rw [hu ξ h, hv ξ h]

/-- For `α = 1` (heat) the multiplier is positive everywhere. -/
theorem subdiffMultiplier_one_pos (T : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    0 < subdiffMultiplier 1 T ξ := by
  rw [subdiffMultiplier, mlRelax_one]; exact Real.exp_pos _

/-- For `α = 1` no uniform Lipschitz constant exists: the inverse multiplier is unbounded. -/
theorem heat_backward_unstable [NeZero d] {T : ℝ} (hT : 0 < T) (C : ℝ) :
    ∃ ξ : EuclideanSpace ℝ (Fin d), C * subdiffMultiplier 1 T ξ < 1 := by
  set r := Real.sqrt (|C| / T)
  refine ⟨r • EuclideanSpace.single 0 1, ?_⟩
  have hn : ‖r • EuclideanSpace.single (0 : Fin d) (1 : ℝ)‖ ^ 2 * T = |C| := by
    have hs : ‖EuclideanSpace.single (0 : Fin d) (1 : ℝ)‖ = 1 := by simp
    rw [norm_smul, hs, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
    field_simp
  rw [subdiffMultiplier, mlRelax_one, hn]
  have h1 : Real.exp (-|C|) * (|C| + 1) ≤ 1 := by
    have := Real.add_one_le_exp |C|
    calc Real.exp (-|C|) * (|C| + 1) ≤ Real.exp (-|C|) * Real.exp |C| := by gcongr
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h2 : C * Real.exp (-|C|) ≤ |C| * Real.exp (-|C|) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
  nlinarith [Real.exp_pos (-|C|), abs_nonneg C]


/-- Positivity of `E_α` on `(-∞, 0]` (Pollard 1948 for `0 < α ≤ 1`), kept as a named
hypothesis; proved here for `α = 1`. -/
def MittagLefflerPositive (α : ℝ) : Prop := ∀ x : ℝ, 0 ≤ x → 0 < mittagLeffler α (-x)

/-- Pollard positivity holds for `α = 1`. -/
theorem mittagLefflerPositive_one : MittagLefflerPositive 1 := by
  intro x _
  rw [mittagLeffler_one]; exact Real.exp_pos _

/-- Under Pollard positivity the multiplier is positive for every `ξ`. -/
theorem subdiffMultiplier_pos_of_positive {α T : ℝ} (hP : MittagLefflerPositive α)
    (hT : 0 ≤ T)
    (ξ : EuclideanSpace ℝ (Fin d)) : 0 < subdiffMultiplier α T ξ := by
  have := hP (‖ξ‖ ^ 2 * T ^ α) (by have := Real.rpow_nonneg hT α; positivity)
  rwa [subdiffMultiplier, mlRelax, neg_mul]

/-- **Uniqueness of the initial state.** If the multiplier never vanishes, continuous
integrable initial states with integrable Fourier transforms are determined by final-time data. -/
theorem initial_eq_of_subdiffData_eq {α T : ℝ} {u0 v0 : EuclideanSpace ℝ (Fin d) → ℂ}
    (hm : ∀ ξ : EuclideanSpace ℝ (Fin d), subdiffMultiplier α T ξ ≠ 0)
    (hu : Continuous u0) (hui : Integrable u0) (huf : Integrable (𝓕 u0))
    (hv : Continuous v0) (hvi : Integrable v0) (hvf : Integrable (𝓕 v0))
    (hdata : ∀ ξ, subdiffData α T (𝓕 u0) ξ = subdiffData α T (𝓕 v0) ξ) : u0 = v0 := by
  have hF : 𝓕 u0 = 𝓕 v0 := funext fun ξ =>
    subdiff_eqOn_of_data_eq (S := Set.univ) (fun ξ _ => hm ξ) (fun ξ _ => hdata ξ) trivial
  rw [← hu.fourierInv_fourier_eq hui huf, hF, hv.fourierInv_fourier_eq hvi hvf]

/-- **Capstone (fractional subdiffusion tomography).** For `α > 0`: `E_α` is entire with
`E_α(0) = 1`; its relaxation has Laplace transform `s^{α-1}/(s^α + λ)` and solves the integrated
Caputo equation; and bandlimited initial data are uniquely and stably recovered from final-time
Fourier data whenever `T^α ρ² ≤ 1` and `bandConst α T ρ > 0`. -/
theorem fractionalSubdiffusionTomographyND {α : ℝ} (hα : 0 < α) :
    (∀ x, Summable (mlTerm α x)) ∧ mittagLeffler α 0 = 1 ∧
    (∀ s lam : ℝ, 0 < s → |lam| < s ^ α →
      ∫ t in Set.Ioi 0, Real.exp (-(s * t)) * mlRelax α lam t = s ^ (α - 1) / (s ^ α + lam)) ∧
    (∀ lam t : ℝ, 0 < t → mlRelax α lam t = 1 - lam * rlIntegral α (mlRelax α lam) t) ∧
    (∀ T ρ : ℝ, 0 ≤ T → T ^ α * ρ ^ 2 ≤ 1 → 0 < bandConst α T ρ →
      ∀ u0hat v0hat : EuclideanSpace ℝ (Fin d) → ℂ,
        (∀ ξ, ρ < ‖ξ‖ → u0hat ξ = 0) → (∀ ξ, ρ < ‖ξ‖ → v0hat ξ = 0) →
        (∀ ξ, subdiffData α T u0hat ξ = subdiffData α T v0hat ξ) → u0hat = v0hat) := by
  refine ⟨summable_mlTerm hα, mittagLeffler_zero_arg α, fun s lam hs hl => ?_,
    fun lam t ht => mlRelax_volterra hα ht lam, fun T ρ hT hs hc u v hu hv hd => ?_⟩
  · exact laplace_mittagLeffler hα hs hl
  · exact bandlimited_unique hα hT hs hc hu hv hd

end

end MathlibExt.Analysis.Scattering.FractionalSubdiffusionTomographyND
