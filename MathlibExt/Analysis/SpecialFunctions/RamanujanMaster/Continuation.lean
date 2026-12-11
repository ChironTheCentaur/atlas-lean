/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.RamanujanMaster.Series
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Analytic continuation in the scale variable

`RamanujanMaster.Series` gives `lineInt φ m c (log y) = 2π G(y)` for `0 < y < 1` only. Both
sides continue holomorphically in `u = log y`:

* `u ↦ lineInt φ m c u` is holomorphic on `|Im u| < π - P` (`Hyp.differentiableAt_lineInt`:
  differentiation under the integral sign, dominated by the kernel decay of `RamanujanMaster.Bounds`);
* `2π G(e^u) = 2π e^{-(m+1) u} L(e^{-u})` (`two_pi_mul_Gfun_eq_Bfun`, substitution `x = y t`), where
  `L(w) = ∫₀^∞ e^{-w x} x^m F(x) dx` is holomorphic on `Re w > 0` as soon as
  `x^{σ-1} F(x)` is integrable for some `σ ≤ m + 1` (`differentiableAt_Lfun`).

They agree on `u < 0`, so by the identity theorem on the strip `|Im u| < min(π/2, π - P)` they
agree on the real line (`Hyp.lineInt_log_eq_Gfun_of_pos`): `lineInt φ m c (log y) = 2π G(y)` for
every `y > 0`.
-/

open Complex Set Real MeasureTheory Filter Metric
open scoped Topology

@[expose] public section

noncomputable section

namespace MetaMathlibExt.RamanujanMaster

variable {φ : ℂ → ℂ} {F : ℝ → ℂ} {b C P : ℝ} {m : ℕ}

/-! ### The line integral is holomorphic in `u` -/

theorem Hyp.differentiableAt_lineInt (H : Hyp φ b C P) (hm : b ≤ m) {c : ℝ} (hc : 0 < c)
    (hcb : c < b) {u₀ : ℂ} (hu₀ : |u₀.im| < π - P) : DifferentiableAt ℂ (lineInt φ m c) u₀ := by
  set ε := (π - P - |u₀.im|) / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  set θ₁ := |u₀.im| + ε with hθ₁def
  set ρ := |u₀.re| + ε with hρdef
  have hθ₁ : θ₁ < π - P := by rw [hθ₁def, hε]; linarith
  have hpole : ∀ n : ℕ, c ≠ -n := pos_ne_neg_nat hc
  have hC := H.hC
  set z : ℝ → ℂ := fun t => (c : ℂ) + t * I with hz
  have hzre : ∀ t, (z t).re = c := fun t => by simp [z]
  have hzim : ∀ t, (z t).im = t := fun t => by simp [z]
  have hznorm : ∀ t, ‖z t‖ ≤ |c| + |t| := fun t => by
    have := Complex.norm_le_abs_re_add_abs_im (z t); rwa [hzre, hzim] at this
  have hkc : Continuous (fun t => kernel φ m (z t)) := by
    have := H.continuous_line hm 0 hcb hpole
    simpa [integrand] using this
  set bound : ℝ → ℝ := fun t =>
    ‖kernel φ m (z t)‖ * Real.exp (|c| * ρ) * Real.exp (|t| * θ₁) * (|c| + |t|) with hbound
  have hbound_int : Integrable bound := by
    refine integrable_of_continuous_of_bound (m := m + 1) (by simp only [hbound]; fun_prop)
      (R := m + |c|) (by positivity) (δ := π - P - θ₁) (by linarith)
      (K := 4 * π * C * Real.exp (|c| * ρ)) fun t ht => ?_
    have hzb : (z t).re < b := by rw [hzre]; exact hcb
    have hk := H.norm_kernel_le (m := m) hzb (ne_int_of_im (by rw [hzim]; exact ht))
      (exp_div_four_le_norm_sin_pi_of_im (by rw [hzim]; exact ht))
    rw [hzim] at hk
    have hp : ((m : ℝ) + ‖z t‖) ^ m ≤ ((m : ℝ) + |c| + |t|) ^ m :=
      pow_le_pow_left₀ (by positivity) (by linarith [hznorm t]) m
    have hct : |c| + |t| ≤ (m : ℝ) + |c| + |t| := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    rw [Real.norm_of_nonneg (by positivity)]
    simp only [hbound]
    calc ‖kernel φ m (z t)‖ * Real.exp (|c| * ρ) * Real.exp (|t| * θ₁) * (|c| + |t|)
        ≤ (4 * π * C * ((m : ℝ) + |c| + |t|) ^ m * Real.exp (-((π - P) * |t|))) *
            Real.exp (|c| * ρ) * Real.exp (|t| * θ₁) * ((m : ℝ) + |c| + |t|) := by
          gcongr
          exact hk.trans (by gcongr)
      _ = 4 * π * C * Real.exp (|c| * ρ) * ((m : ℝ) + |c| + |t|) ^ (m + 1) *
            Real.exp (-((π - P - θ₁) * |t|)) := by
          rw [pow_succ, show -((π - P - θ₁) * |t|) = -((π - P) * |t|) + |t| * θ₁ by ring,
            Real.exp_add]
          ring
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := u₀) (μ := volume)
    (F := fun u t => integrand φ m u (z t))
    (F' := fun u t => integrand φ m u (z t) * (-(z t))) (bound := bound)
    (ball_mem_nhds u₀ hεpos)
    (Eventually.of_forall fun u => (H.continuous_line hm u hcb hpole).aestronglyMeasurable)
    (H.integrable_line hm hu₀ hcb hpole)
    ((H.continuous_line hm u₀ hcb hpole).mul (by fun_prop)).aestronglyMeasurable
    (Eventually.of_forall fun t u hu => ?_) hbound_int
    (Eventually.of_forall fun t u _ => ?_)
  · exact h.2.differentiableAt
  · have hdu : ‖u - u₀‖ < ε := by rwa [mem_ball, dist_eq_norm] at hu
    have hre : |u.re| ≤ ρ := by
      have := abs_re_le_norm (u - u₀)
      simp only [sub_re] at this
      have := abs_sub_abs_le_abs_sub u.re u₀.re
      simp only [ρ]; linarith
    have him : |u.im| ≤ θ₁ := by
      have := abs_im_le_norm (u - u₀)
      simp only [sub_im] at this
      have := abs_sub_abs_le_abs_sub u.im u₀.im
      simp only [θ₁]; linarith
    unfold integrand
    rw [norm_mul, norm_mul, norm_neg]
    have he := norm_exp_neg_mul_le (z t) u
    rw [hzre, hzim] at he
    simp only [hbound]
    have h1 : Real.exp (|c| * |u.re|) * Real.exp (|t| * |u.im|) ≤
        Real.exp (|c| * ρ) * Real.exp (|t| * θ₁) := by gcongr
    calc ‖kernel φ m (z t)‖ * ‖Complex.exp (-(z t * u))‖ * ‖z t‖
        ≤ ‖kernel φ m (z t)‖ * (Real.exp (|c| * ρ) * Real.exp (|t| * θ₁)) * (|c| + |t|) := by
          gcongr
          · exact he.trans h1
          · exact hznorm t
      _ = _ := by ring
  · unfold integrand
    have h1 : HasDerivAt (fun v : ℂ => -(z t * v)) (-(z t)) u := by
      have h := ((hasDerivAt_id u).const_mul (z t)).neg
      simp only [id, mul_one] at h
      exact h
    have := (h1.cexp).const_mul (kernel φ m (z t))
    convert this using 1
    ring

/-! ### The Laplace transform `L(w) = ∫₀^∞ e^{-w x} x^m F(x) dx` -/

/-- `L(w) = ∫₀^∞ e^{-w x} x^m F(x) dx`. -/
def Lfun (F : ℝ → ℂ) (m : ℕ) (w : ℂ) : ℂ :=
  ∫ x in Ioi (0 : ℝ), Complex.exp (-(w * x)) * ((x ^ m : ℝ) : ℂ) * F x

/-- `x^p e^{-r x}` is bounded on `x > 0` for `p ≥ 0`, `r > 0`. -/
lemma exists_rpow_mul_exp_le {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 0 < x → x ^ p * Real.exp (-(r * x)) ≤ K := by
  set n := ⌈p⌉₊
  refine ⟨max 1 (n.factorial / r ^ n), by positivity, fun x hx => ?_⟩
  rcases le_or_gt x 1 with hx1 | hx1
  · have h1 : x ^ p ≤ 1 := Real.rpow_le_one hx.le hx1 hp
    have h2 : Real.exp (-(r * x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc x ^ p * Real.exp (-(r * x)) ≤ 1 * 1 :=
          mul_le_mul h1 h2 (by positivity) zero_le_one
      _ ≤ _ := by rw [mul_one]; exact le_max_left _ _
  · have h1 : x ^ p ≤ x ^ n := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hx1.le (Nat.le_ceil p)
    have h2 : x ^ n * Real.exp (-(r * x)) ≤ n.factorial / r ^ n := by
      have := Real.pow_div_factorial_le_exp (x := r * x) (by positivity) n
      rw [mul_pow, div_le_iff₀ (by positivity)] at this
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      linarith
    calc x ^ p * Real.exp (-(r * x)) ≤ x ^ n * Real.exp (-(r * x)) := by gcongr
      _ ≤ _ := h2.trans (le_max_right _ _)

/-- `x^n e^{-r x} ≤ K x^{σ - 1}` from a bound on `x^{n + 1 - σ} e^{-r x}`. -/
lemma pow_mul_exp_le_rpow {σ p r K : ℝ} {n : ℕ} (hpn : p + (σ - 1) = n)
    (hK : ∀ x : ℝ, 0 < x → x ^ p * Real.exp (-(r * x)) ≤ K) {x : ℝ} (hx : 0 < x) :
    x ^ n * Real.exp (-(r * x)) ≤ K * x ^ (σ - 1) := by
  rw [← Real.rpow_natCast, ← hpn, Real.rpow_add hx]
  have := hK x hx
  have hσ : 0 ≤ x ^ (σ - 1) := Real.rpow_nonneg hx.le _
  calc x ^ p * x ^ (σ - 1) * Real.exp (-(r * x)) = x ^ p * Real.exp (-(r * x)) * x ^ (σ - 1) := by
        ring
    _ ≤ K * x ^ (σ - 1) := by gcongr

lemma norm_exp_neg_mul_ofReal {w : ℂ} {x : ℝ} :
    ‖Complex.exp (-(w * x))‖ = Real.exp (-(w.re * x)) := by
  rw [Complex.norm_exp]; simp

theorem differentiableAt_Lfun {σ : ℝ} (hσ : σ ≤ m + 1)
    (hFm : AEStronglyMeasurable F (volume.restrict (Ioi 0)))
    (hFi : IntegrableOn (fun x : ℝ => x ^ (σ - 1) * ‖F x‖) (Ioi 0))
    {w₀ : ℂ} (hw₀ : 0 < w₀.re) : DifferentiableAt ℂ (Lfun F m) w₀ := by
  set r := w₀.re / 2
  have hr : 0 < r := by positivity
  obtain ⟨K, hK0, hK⟩ := exists_rpow_mul_exp_le (p := (m : ℝ) + 2 - σ) (by linarith) hr
  obtain ⟨K₀, hK₀0, hK₀⟩ := exists_rpow_mul_exp_le (p := (m : ℝ) + 1 - σ) (by linarith) hw₀
  have hmeas : ∀ w : ℂ, AEStronglyMeasurable
      (fun x : ℝ => Complex.exp (-(w * x)) * ((x ^ m : ℝ) : ℂ) * F x) (volume.restrict (Ioi 0)) :=
    fun w => (Continuous.aestronglyMeasurable (by fun_prop)).mul hFm
  have hFi' : Integrable (fun x : ℝ => x ^ (σ - 1) * ‖F x‖) (volume.restrict (Ioi 0)) := hFi
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := w₀)
    (μ := volume.restrict (Ioi 0))
    (F := fun w x => Complex.exp (-(w * x)) * ((x ^ m : ℝ) : ℂ) * F x)
    (F' := fun w x => Complex.exp (-(w * x)) * (-(x : ℂ)) * ((x ^ m : ℝ) : ℂ) * F x)
    (bound := fun x => K * (x ^ (σ - 1) * ‖F x‖))
    (ball_mem_nhds w₀ hr) (Eventually.of_forall fun w => hmeas w)
    (Integrable.mono' (hFi'.const_mul K₀) (hmeas w₀) ?_)
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul hFm) ?_ (hFi'.const_mul K)
    (Eventually.of_forall fun x w _ => ?_)
  · exact h.2.differentiableAt
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
    have hx : 0 < x := hx
    rw [norm_mul, norm_mul, norm_exp_neg_mul_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have := pow_mul_exp_le_rpow (n := m) (p := (m : ℝ) + 1 - σ) (σ := σ) (by ring) hK₀ hx
    calc Real.exp (-(w₀.re * x)) * x ^ m * ‖F x‖ = (x ^ m * Real.exp (-(w₀.re * x))) * ‖F x‖ := by
          ring
      _ ≤ (K₀ * x ^ (σ - 1)) * ‖F x‖ := by gcongr
      _ = _ := by ring
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx w hw => ?_)
    have hx : 0 < x := hx
    have hwre : r ≤ w.re := by
      have h1 := abs_re_le_norm (w - w₀)
      rw [mem_ball, dist_eq_norm] at hw
      simp only [sub_re] at h1
      have := neg_abs_le (w.re - w₀.re)
      have hrd : r = w₀.re / 2 := rfl
      linarith
    rw [norm_mul, norm_mul, norm_mul, norm_exp_neg_mul_ofReal, norm_neg, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hx.le, Real.norm_of_nonneg (by positivity)]
    have := pow_mul_exp_le_rpow (n := m + 1) (p := (m : ℝ) + 2 - σ) (σ := σ) (by push_cast; ring)
      hK hx
    have he : Real.exp (-(w.re * x)) ≤ Real.exp (-(r * x)) := by
      apply Real.exp_le_exp.mpr; nlinarith
    calc Real.exp (-(w.re * x)) * x * x ^ m * ‖F x‖
        ≤ Real.exp (-(r * x)) * x * x ^ m * ‖F x‖ := by gcongr
      _ = (x ^ (m + 1) * Real.exp (-(r * x))) * ‖F x‖ := by ring
      _ ≤ (K * x ^ (σ - 1)) * ‖F x‖ := by gcongr
      _ = _ := by ring
  · have h1 : HasDerivAt (fun v : ℂ => -(v * x)) (-(x : ℂ)) w := by
      have h := ((hasDerivAt_id w).mul_const (x : ℂ)).neg
      simp only [id, one_mul] at h
      exact h
    exact ((h1.cexp).mul_const ((x ^ m : ℝ) : ℂ)).mul_const (F x)

/-! ### `2π G(e^u) = 2π e^{-(m+1)u} L(e^{-u})` -/

/-- `B(u) = 2π e^{-(m + 1) u} L(e^{-u})`. -/
def Bfun (F : ℝ → ℂ) (m : ℕ) (u : ℂ) : ℂ :=
  2 * π * Complex.exp (-((m + 1) * u)) * Lfun F m (Complex.exp (-u))

theorem differentiableAt_Bfun {σ : ℝ} (hσ : σ ≤ m + 1)
    (hFm : AEStronglyMeasurable F (volume.restrict (Ioi 0)))
    (hFi : IntegrableOn (fun x : ℝ => x ^ (σ - 1) * ‖F x‖) (Ioi 0))
    {u : ℂ} (hu : |u.im| < π / 2) : DifferentiableAt ℂ (Bfun F m) u := by
  have hre : 0 < (Complex.exp (-u)).re := by
    rw [Complex.exp_re]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
    simp only [neg_im]
    constructor <;> linarith [abs_lt.mp hu]
  have hL := (differentiableAt_Lfun (m := m) hσ hFm hFi hre).comp u
    (by fun_prop : DifferentiableAt ℂ (fun u : ℂ => Complex.exp (-u)) u)
  unfold Bfun
  exact (by fun_prop : DifferentiableAt ℂ (fun u : ℂ => 2 * π * Complex.exp (-((m + 1) * u))) u).mul
    hL

/-- Substitution `x = y t`: `2π G(y) = B(log y)`. -/
theorem two_pi_mul_Gfun_eq_Bfun {y : ℝ} (hy : 0 < y) :
    2 * π * Gfun F m y = Bfun F m (Real.log y) := by
  set g : ℝ → ℂ := fun x => ((Real.exp (-(x / y)) * (x / y) ^ m : ℝ) : ℂ) * F x
  have hG : Gfun F m y = ∫ t in Ioi (0 : ℝ), g (y * t) := by
    unfold Gfun
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [g, mul_div_cancel_left₀ t hy.ne']
  have hg : ∀ x : ℝ, g x = (((y ^ m)⁻¹ : ℝ) : ℂ) *
      (Complex.exp (-(((y⁻¹ : ℝ) : ℂ) * x)) * ((x ^ m : ℝ) : ℂ) * F x) := by
    intro x
    simp only [g]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp, div_pow]
    push_cast
    rw [show -((x : ℂ) / y) = -((y : ℂ)⁻¹ * x) by ring]
    ring
  have hexp1 : Complex.exp (-(Real.log y : ℂ)) = ((y⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hy]
  have hexp2 : Complex.exp (-(((m : ℂ) + 1) * (Real.log y : ℂ))) = (((y ^ (m + 1))⁻¹ : ℝ) : ℂ) := by
    rw [show -(((m : ℂ) + 1) * (Real.log y : ℂ)) = ((-(((m + 1 : ℕ) : ℝ) * Real.log y) : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hy]
  rw [hG, integral_comp_mul_left_Ioi g 0 hy, mul_zero, integral_congr_ae
    (ae_of_all _ hg), integral_const_mul]
  unfold Bfun Lfun
  rw [hexp1, hexp2]
  simp only [Complex.real_smul]
  push_cast
  rw [pow_succ]
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  field_simp

/-! ### The identity theorem -/

lemma convex_strip (θ : ℝ) : Convex ℝ {u : ℂ | |u.im| < θ} := by
  intro x hx y hy a c ha hc hac
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  simp only [add_im, Complex.smul_im]
  calc |a * x.im + c * y.im| ≤ |a * x.im| + |c * y.im| := abs_add_le _ _
    _ = a * |x.im| + c * |y.im| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hc]
    _ < θ := by
      rcases ha.lt_or_eq with ha' | ha'
      · nlinarith [abs_nonneg x.im, abs_nonneg y.im]
      · subst ha'; simp at hac; subst hac; simpa using hy

/-- **Continuation** (R4): `lineInt φ m c (log y) = 2π G(y)` for every `y > 0`. -/
theorem Hyp.lineInt_log_eq_Gfun_of_pos (H : Hyp φ b C P) (hm : b ≤ m)
    (hF : ∀ x : ℝ, 0 < x →
      HasSum (fun k : ℕ => φ (k : ℂ) * (-(x : ℂ)) ^ k / (k.factorial : ℂ)) (F x))
    {σ : ℝ} (hσ : σ ≤ m + 1) (hFm : AEStronglyMeasurable F (volume.restrict (Ioi 0)))
    (hFi : IntegrableOn (fun x : ℝ => x ^ (σ - 1) * ‖F x‖) (Ioi 0))
    {c : ℝ} (hc : 0 < c) (hcb : c < b) {y : ℝ} (hy : 0 < y) :
    lineInt φ m c (Real.log y) = 2 * π * Gfun F m y := by
  have hP := H.hP
  set θ := min (π / 2) (π - P)
  have hθ : 0 < θ := lt_min (by positivity) (by linarith)
  set U := {u : ℂ | |u.im| < θ}
  have hUo : IsOpen U := isOpen_lt (continuous_abs.comp continuous_im) continuous_const
  have hA : DifferentiableOn ℂ (lineInt φ m c) U := fun u hu =>
    (H.differentiableAt_lineInt hm hc hcb (lt_of_lt_of_le hu (min_le_right _ _))).differentiableWithinAt
  have hB : DifferentiableOn ℂ (Bfun F m) U := fun u hu =>
    (differentiableAt_Bfun hσ hFm hFi (lt_of_lt_of_le hu (min_le_left _ _))).differentiableWithinAt
  have h₀ : (-1 : ℂ) ∈ U := by simp [U, hθ]
  have hreal : ∀ r : ℝ, r < 0 → lineInt φ m c r = Bfun F m r := by
    intro r hr
    have hy0 : 0 < Real.exp r := Real.exp_pos r
    have hy1 : Real.exp r < 1 := Real.exp_lt_one_iff.mpr hr
    have h1 := H.lineInt_log_eq_Gfun hm hF hc hcb hy0 hy1
    have h2 := two_pi_mul_Gfun_eq_Bfun (F := F) (m := m) hy0
    rw [Real.log_exp] at h1 h2
    rw [h1, h2]
  have hfreq : ∃ᶠ z in 𝓝[≠] (-1 : ℂ), lineInt φ m c z = Bfun F m z := by
    set zs : ℕ → ℂ := fun n => (((-1 : ℝ) - 1 / ((n : ℝ) + 1) : ℝ) : ℂ)
    have ht : Tendsto zs atTop (𝓝[≠] (-1 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have := (Complex.continuous_ofReal.tendsto _).comp
          (tendsto_const_nhds (x := (-1 : ℝ)).sub tendsto_one_div_add_atTop_nhds_zero_nat)
        simpa [zs, Function.comp_def] using this
      · simp only [zs, mem_compl_iff, mem_singleton_iff]
        intro h
        have h2 := congrArg Complex.re h
        simp only [Complex.ofReal_re, Complex.neg_re, Complex.one_re] at h2
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    refine ht.frequently (Frequently.of_forall fun n => ?_)
    exact hreal _ (by have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
                      linarith)
  have heq := (hA.analyticOnNhd hUo).eqOn_of_preconnected_of_frequently_eq (hB.analyticOnNhd hUo)
    (convex_strip θ).isPreconnected h₀ hfreq
  rw [heq (by simp [U, hθ] : ((Real.log y : ℝ) : ℂ) ∈ U), two_pi_mul_Gfun_eq_Bfun hy]

end MetaMathlibExt.RamanujanMaster
