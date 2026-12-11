/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import MathlibExt.GameTheory.MFGUniqueness.Duhamel

/-!
# The backward Duhamel term: time derivative (rung V2c)

For a Duhamel source `h` (`DuhamelSource h M L`) with `s ↦ h x s` continuous, the backward Duhamel
term `duhamel h T x t = ∫_{(t, T]} P_{s-t} h(·, s)(x) ds` satisfies, for `t < T`,

  `∂ₜ duhamel h T x t = -h x t - Δ duhamel h T · t (x)`.

Route (no moving integration limits): smooth the hard lower limit with
`step ε r = smoothTransition ((r - ε)/ε)` (`0` for `r ≤ ε`, `1` for `r ≥ 2ε`), i.e.
`W ε t = ∫_{(t,T]} step ε (s - t) P_{s-t} h(s)(x) ds`. Near `t₀` the integrand vanishes on
`(t, t₀ + ε/2]`, so `W ε` is an integral over a FIXED set on which `s - t > 0`, and
`hasDerivAt_integral_of_dominated_loc_of_deriv_le` gives `∂ₜ W ε = G ε` with
`G ε t = -∫ step'(s - t) P_{s-t} h(s) - ∫ step(s - t) Δ P_{s-t} h(s)`.
Then `W ε → duhamel` pointwise (`|·| ≤ 2εM`) and `G ε → -h - Δ duhamel` uniformly near `t₀`
(`|P_r f - f| ≤ L(2d+1)√r/2`, `∫ step' = 1`, uniform continuity of `h x`, and
`∫_t^{t+2ε} dL/√(2(s-t)) ds = dL·2√ε`), and `hasDerivAt_of_tendstoUniformlyOn` concludes
(`DuhamelSource.hasDerivAt_duhamel`).

Rung V2d (joint continuity):
* `DuhamelSource.abs_duhamel_sub_le`: `|duhamel x t - duhamel y t| ≤ L ‖x - y‖ (T - t)⁺`
  (the heat semigroup keeps Lipschitz constants, `abs_initTerm_sub_initTerm_le`);
* `DuhamelSource.continuous_duhamel_time`, `DuhamelSource.continuous_duhamel`: joint continuity
  on all of `(Fin d → ℝ) × ℝ` (`duhamel = 0` from `T` on, `|duhamel| ≤ M (T - t)⁺`);
* `terminalTerm f T x t` (`P_{T-t} f` before `T`, `f` after): `hasDerivAt_terminalTerm`
  (`∂ₜ = -Δ P_{T-t} f`), `contDiff_terminalTerm`, `abs_terminalTerm_le`, and
  `continuous_terminalTerm` (joint continuity up to and past `T` for Lipschitz `f`, from
  `|Pᵣ f - f| ≤ L (2d+1) √r / 2`).
-/

@[expose] public section

open Real Set Filter Topology Metric MeasureTheory
open scoped Interval ContDiff
open MathlibExt.Probability.FokkerPlanck

namespace MathlibExt.GameTheory.MFGUniqueness

variable {d : ℕ}

/-! ### Approximation of the identity by the heat semigroup -/

/-- First moment of `Γ_d` in the sup norm: `∫ ‖v‖ Γ_d(v, r) dv ≤ (2d + 1) √r / 2`. -/
theorem integral_norm_heatD_le {r : ℝ} (hr : 0 < r) :
    Integrable (fun v : Fin d → ℝ => ‖v‖ * heatD v r) ∧
      ∫ v : Fin d → ℝ, ‖v‖ * heatD v r ≤ (2 * d + 1) * √r / 2 := by
  set c := √r with hc_def
  have hc : 0 < c := Real.sqrt_pos.2 hr
  have hcc : c ^ 2 = r := Real.sq_sqrt hr.le
  have hpt : ∀ v : Fin d → ℝ, ‖v‖ * heatD v r ≤
      (1 / (2 * c)) * (‖v‖ ^ 2 * heatD v r) + c / 2 * heatD v r := by
    intro v
    have hg := heatD_nonneg' hr v
    have key : ‖v‖ ≤ (1 / (2 * c)) * ‖v‖ ^ 2 + c / 2 := by
      have h2 : 1 / (2 * c) * ‖v‖ ^ 2 + c / 2 - ‖v‖ = (‖v‖ - c) ^ 2 / (2 * c) := by
        field_simp; ring
      have h3 : 0 ≤ (‖v‖ - c) ^ 2 / (2 * c) := by positivity
      linarith
    nlinarith [mul_le_mul_of_nonneg_right key hg]
  have hI : Integrable (fun v : Fin d → ℝ =>
      (1 / (2 * c)) * (‖v‖ ^ 2 * heatD v r) + c / 2 * heatD v r) :=
    ((integrable_norm_sq_heatD hr).const_mul _).add ((integrable_heatD' hr).const_mul _)
  have hInt : Integrable (fun v : Fin d → ℝ => ‖v‖ * heatD v r) :=
    hI.mono' (continuous_norm.measurable.mul (measurable_heatD r)).aestronglyMeasurable
      (ae_of_all _ fun v => by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (heatD_nonneg' hr v))]
        exact hpt v)
  refine ⟨hInt, ?_⟩
  calc ∫ v : Fin d → ℝ, ‖v‖ * heatD v r
      ≤ ∫ v : Fin d → ℝ, (1 / (2 * c)) * (‖v‖ ^ 2 * heatD v r) + c / 2 * heatD v r :=
        integral_mono hInt hI hpt
    _ = (1 / (2 * c)) * (∫ v : Fin d → ℝ, ‖v‖ ^ 2 * heatD v r) + c / 2 := by
        rw [integral_add ((integrable_norm_sq_heatD hr).const_mul _)
          ((integrable_heatD' hr).const_mul _), integral_const_mul, integral_const_mul,
          integral_heatD hr, mul_one]
    _ ≤ (1 / (2 * c)) * (2 * d * r) + c / 2 := by
        gcongr
        exact integral_norm_sq_heatD_le hr
    _ = (2 * d + 1) * c / 2 := by
        have e : 2 * (d : ℝ) * r = 2 * d * c * c := by rw [← hcc]; ring
        rw [e]; field_simp

/-- **Approximation of the identity**: for `L`-Lipschitz bounded continuous `f`,
`|Pᵣ f(x) - f(x)| ≤ L (2d + 1) √r / 2`. -/
theorem abs_initTerm_sub_self_le {f : (Fin d → ℝ) → ℝ} (hc : Continuous f) {M : ℝ}
    (hM : ∀ y, |f y| ≤ M) {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ y y', |f y - f y'| ≤ L * ‖y - y'‖)
    {r : ℝ} (hr : 0 < r) (x : Fin d → ℝ) :
    |initTerm f x r - f x| ≤ L * ((2 * d + 1) * √r / 2) := by
  obtain ⟨hInt, hle⟩ := integral_norm_heatD_le (d := d) hr
  have hfx : f x = ∫ y, f x * heatD (x - y) r := by
    rw [integral_const_mul]
    have := integral_sub_left_eq_self (fun v : Fin d → ℝ => heatD v r)
      (volume : Measure (Fin d → ℝ)) x
    rw [this, integral_heatD hr, mul_one]
  have hi1 : Integrable (fun y => f y * heatD (x - y) r) :=
    (integrable_heatD hr x).bdd_mul hc.aestronglyMeasurable
      (ae_of_all _ fun w => by simpa only [Real.norm_eq_abs] using hM w)
  have hi2 : Integrable (fun y => f x * heatD (x - y) r) := (integrable_heatD hr x).const_mul _
  have hnorm : Integrable (fun y : Fin d → ℝ => ‖x - y‖ * heatD (x - y) r) :=
    hInt.comp_sub_left x
  rw [initTerm_eq_integral_heatD _ hr, hfx, ← integral_sub hi1 hi2]
  calc |∫ y, (f y * heatD (x - y) r - f x * heatD (x - y) r)|
      ≤ ∫ y, |f y * heatD (x - y) r - f x * heatD (x - y) r| := abs_integral_le_integral_abs
    _ ≤ ∫ y, L * (‖x - y‖ * heatD (x - y) r) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          (hnorm.const_mul L) (ae_of_all _ fun y => ?_)
        simp only
        rw [← sub_mul, abs_mul, abs_of_nonneg (heatD_nonneg' hr _), ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (heatD_nonneg' hr _)
        rw [norm_sub_rev]; exact hL y x
    _ = L * ∫ v : Fin d → ℝ, ‖v‖ * heatD v r := by
        rw [integral_const_mul]
        congr 1
        exact integral_sub_left_eq_self (fun v : Fin d → ℝ => ‖v‖ * heatD v r) _ x
    _ ≤ L * ((2 * d + 1) * √r / 2) := mul_le_mul_of_nonneg_left hle hL0

/-! ### The smooth step -/

/-- Smooth step: `0` for `r ≤ ε`, `1` for `r ≥ 2ε`, monotone. -/
noncomputable def step (ε r : ℝ) : ℝ := smoothTransition ((r - ε) / ε)

section Step

variable {ε : ℝ} (hε : 0 < ε)
include hε

omit hε in
theorem step_contDiff {n : ℕ∞} : ContDiff ℝ n (step ε) := by
  unfold step; fun_prop

theorem step_eq_zero {r : ℝ} (hr : r ≤ ε) : step ε r = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)

theorem step_eq_one {r : ℝ} (hr : 2 * ε ≤ r) : step ε r = 1 :=
  smoothTransition.one_of_one_le (by rw [le_div_iff₀ hε]; linarith)

omit hε in
theorem step_nonneg (r : ℝ) : 0 ≤ step ε r := smoothTransition.nonneg _

omit hε in
theorem step_le_one (r : ℝ) : step ε r ≤ 1 := smoothTransition.le_one _

theorem step_monotone : Monotone (step ε) := fun a b hab =>
  smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hε.le)

theorem deriv_step_nonneg (r : ℝ) : 0 ≤ deriv (step ε) r := (step_monotone hε).deriv_nonneg

omit hε in
theorem hasDerivAt_step (r : ℝ) : HasDerivAt (step ε) (deriv (step ε) r) r :=
  ((step_contDiff (ε := ε) (n := 1)).differentiable one_ne_zero r).hasDerivAt

omit hε in
theorem continuous_deriv_step : Continuous (deriv (step ε)) :=
  (step_contDiff (ε := ε) (n := 1)).continuous_deriv le_rfl

theorem deriv_step_eq_zero_of_lt {r : ℝ} (hr : r < ε) : deriv (step ε) r = 0 := by
  have : step ε =ᶠ[𝓝 r] fun _ => 0 :=
    Filter.mem_of_superset (Iio_mem_nhds hr) fun y hy => step_eq_zero hε (le_of_lt hy)
  rw [this.deriv_eq, deriv_const]

theorem deriv_step_eq_zero_of_gt {r : ℝ} (hr : 2 * ε < r) : deriv (step ε) r = 0 := by
  have : step ε =ᶠ[𝓝 r] fun _ => 1 :=
    Filter.mem_of_superset (Ioi_mem_nhds hr) fun y hy => step_eq_one hε (le_of_lt hy)
  rw [this.deriv_eq, deriv_const]

theorem mem_of_deriv_step_ne_zero {r : ℝ} (hr : deriv (step ε) r ≠ 0) : ε ≤ r ∧ r ≤ 2 * ε := by
  by_contra hc
  rw [not_and_or, not_le, not_le] at hc
  rcases hc with hc | hc
  · exact hr (deriv_step_eq_zero_of_lt hε hc)
  · exact hr (deriv_step_eq_zero_of_gt hε hc)

theorem exists_abs_deriv_step_le : ∃ D, ∀ r, |deriv (step ε) r| ≤ D := by
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := ε) (b := 2 * ε)).exists_bound_of_continuousOn
    (continuous_deriv_step (ε := ε)).continuousOn
  refine ⟨max D 0, fun r => ?_⟩
  by_cases h : deriv (step ε) r = 0
  · rw [h, abs_zero]; exact le_max_right _ _
  · have := hD r (mem_of_deriv_step_ne_zero hε h)
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)

theorem integral_deriv_step {t T : ℝ} (htT : t + 2 * ε ≤ T) :
    ∫ s in Ioc t T, deriv (step ε) (s - t) = 1 := by
  have hle : t ≤ T := by linarith
  rw [← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => step ε (s - t))
      (fun s _ => (hasDerivAt_step (ε := ε) (s - t)).comp_sub_const s t)
      (((continuous_deriv_step (ε := ε)).comp (continuous_sub_right t)).intervalIntegrable _ _),
    step_eq_one hε (by linarith), sub_self, step_eq_zero hε hε.le, sub_zero]

end Step

/-- `∫_{(t, t+a]} 1/√(2(s - t)) ds = √(2a)`. -/
theorem integral_inv_sqrt_sub {t a : ℝ} (ha : 0 ≤ a) :
    ∫ s in Ioc t (t + a), 1 / √(2 * (s - t)) = √(2 * a) := by
  rw [← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_sub_right (fun r => 1 / √(2 * r)) t, sub_self,
    add_sub_cancel_left]
  have hcongr : EqOn (fun r : ℝ => 1 / √(2 * r)) (fun r => (√2)⁻¹ * r ^ (-(1 / 2 : ℝ)))
      (uIcc 0 a) := by
    intro r hr
    rw [uIcc_of_le ha] at hr
    rcases hr.1.eq_or_lt with h0 | hpos
    · subst h0; simp
    · simp only
      rw [Real.sqrt_mul (by norm_num), Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow, one_div,
        mul_inv]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num))]
  rw [Real.zero_rpow (by norm_num), sub_zero, show (-(1 / 2 : ℝ) + 1) = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num)]
  have h2 : (0:ℝ) < √2 := by positivity
  field_simp
  rw [Real.sq_sqrt (by norm_num)]
  ring

/-! ### The smoothed Duhamel term and its time derivative -/

/-- `Δ Pᵣ h(·, s)` at `x`. -/
noncomputable def lapP (h : (Fin d → ℝ) → ℝ → ℝ) (x : Fin d → ℝ) (s r : ℝ) : ℝ :=
  divergence (grad fun y => initTerm (fun w => h w s) y r) x

/-- The Duhamel term with the lower limit smoothed at scale `ε`. -/
noncomputable def duhamelW (h : (Fin d → ℝ) → ℝ → ℝ) (T ε : ℝ) (x : Fin d → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Ioc t T, step ε (s - t) * initTerm (fun y => h y s) x (s - t)

/-- The time derivative of `duhamelW`. -/
noncomputable def duhamelG (h : (Fin d → ℝ) → ℝ → ℝ) (T ε : ℝ) (x : Fin d → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Ioc t T, (-(deriv (step ε) (s - t) * initTerm (fun y => h y s) x (s - t)) -
    step ε (s - t) * lapP h x s (s - t))

namespace DuhamelSource

variable {h : (Fin d → ℝ) → ℝ → ℝ} {M L : ℝ} (H : DuhamelSource h M L)
include H

theorem abs_lapP_le (x : Fin d → ℝ) (s : ℝ) {r : ℝ} (hr : 0 < r) :
    |lapP h x s r| ≤ d * (L / √(2 * r)) := by
  unfold lapP divergence grad
  calc |∑ i, pderiv i (fun y => pderiv i (fun y => initTerm (fun w => h w s) y r) y) x|
      ≤ ∑ i, |pderiv i (fun y => pderiv i (fun y => initTerm (fun w => h w s) y r) y) x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, L / √(2 * r) := Finset.sum_le_sum fun i _ =>
        abs_pderiv_pderiv_initTerm_le (H.cont s) (H.bdd · s) H.lip_nonneg
          (fun y y' => H.lip y y' s) hr x i i
    _ = d * (L / √(2 * r)) := by simp

theorem integrable_lapP (T t : ℝ) (x : Fin d → ℝ) :
    Integrable (fun s => lapP h x s (s - t)) (volume.restrict (Ioc t T)) := by
  unfold lapP divergence grad
  exact integrable_finsetSum _ fun k _ => H.integrable_pderiv_pderiv_integrand T t x k k

/-- `t ↦ P_{s-t} h(s)(x)` has derivative `-Δ P_{s-t} h(s)(x)` where `s - t > 0`. -/
theorem hasDerivAt_initTerm_time (x : Fin d → ℝ) {s t : ℝ} (hst : 0 < s - t) :
    HasDerivAt (fun t => initTerm (fun y => h y s) x (s - t)) (-lapP h x s (s - t)) t := by
  have h1 : HasDerivAt (initTerm (fun y => h y s) x) (lapP h x s (s - t)) (s - t) := by
    rw [lapP, ← initTerm_heat_eq (H.cont s) (H.bdd · s) hst x]
    exact (initTerm_differentiableAt_time (H.cont s) (H.bdd · s) hst x).hasDerivAt
  have h2 := h1.comp t ((hasDerivAt_id t).const_sub s)
  simp only [mul_neg, mul_one] at h2
  exact h2

theorem abs_initTerm_le' (x : Fin d → ℝ) {s r : ℝ} (hr : 0 < r) :
    |initTerm (fun y => h y s) x r| ≤ M :=
  abs_initTerm_le (H.cont s).aestronglyMeasurable (H.bdd · s) hr x

/-- **The smoothed Duhamel term is differentiable in time**, with derivative `duhamelG`. -/
theorem hasDerivAt_duhamelW (T : ℝ) {ε : ℝ} (hε : 0 < ε) (x : Fin d → ℝ) (t₀ : ℝ) :
    HasDerivAt (fun t => duhamelW h T ε x t) (duhamelG h T ε x t₀) t₀ := by
  set c := t₀ + ε / 2 with hc
  set μ := volume.restrict (Ioc c T)
  have : IsFiniteMeasure μ := by
    rw [isFiniteMeasure_restrict]; exact measure_Ioc_lt_top.ne
  set F : ℝ → ℝ → ℝ := fun t s => step ε (s - t) * initTerm (fun y => h y s) x (s - t)
  set F' : ℝ → ℝ → ℝ := fun t s => -(deriv (step ε) (s - t) *
    initTerm (fun y => h y s) x (s - t)) - step ε (s - t) * lapP h x s (s - t)
  have hball : ∀ t ∈ ball t₀ (ε / 2), t < c ∧ c - t < ε := by
    intro t ht
    rw [mem_ball, Real.dist_eq, abs_lt] at ht
    constructor <;> linarith
  -- both integrands vanish on `(t, c]`
  have hzero : ∀ t ∈ ball t₀ (ε / 2), ∀ s ∈ Ioc t T \ Ioc c T,
      step ε (s - t) = 0 ∧ deriv (step ε) (s - t) = 0 := by
    intro t ht s hs
    have hsc : s ≤ c := by
      by_contra hcon
      exact hs.2 ⟨lt_of_not_ge hcon, hs.1.2⟩
    have : s - t < ε := by linarith [(hball t ht).2]
    exact ⟨step_eq_zero hε this.le, deriv_step_eq_zero_of_lt hε this⟩
  have hW : ∀ t ∈ ball t₀ (ε / 2), duhamelW h T ε x t = ∫ s, F t s ∂μ := by
    intro t ht
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
      (Ioc_subset_Ioc_left (hball t ht).1.le) fun s hs => by
        simp only [(hzero t ht s hs).1, zero_mul]
  have hG : duhamelG h T ε x t₀ = ∫ s, F' t₀ s ∂μ := by
    have ht0 : t₀ ∈ ball t₀ (ε / 2) := mem_ball_self (by positivity)
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
      (Ioc_subset_Ioc_left (hball t₀ ht0).1.le) fun s hs => by
        simp only [(hzero t₀ ht0 s hs).1, (hzero t₀ ht0 s hs).2, zero_mul, neg_zero,
          sub_zero]
  have hpos : ∀ᵐ s ∂μ, ∀ t ∈ ball t₀ (ε / 2), 0 < s - t :=
    (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs t ht =>
      by linarith [hs.1, (hball t ht).1])
  have hmeasP : ∀ t ∈ ball t₀ (ε / 2),
      AEStronglyMeasurable (fun s => initTerm (fun y => h y s) x (s - t)) μ := fun t ht =>
    (H.aestronglyMeasurable_integrand T t x).mono_measure
      (Measure.restrict_mono (Ioc_subset_Ioc_left (hball t ht).1.le) le_rfl)
  have hstepc : ∀ t, Continuous fun s => step ε (s - t) := fun t =>
    (step_contDiff (n := 0)).continuous.comp (continuous_sub_right t)
  have hdstepc : ∀ t, Continuous fun s => deriv (step ε) (s - t) := fun t =>
    continuous_deriv_step.comp (continuous_sub_right t)
  obtain ⟨D, hD⟩ := exists_abs_deriv_step_le hε
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have ht0 : t₀ ∈ ball t₀ (ε / 2) := mem_ball_self (by positivity)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := F')
    (x₀ := t₀) (bound := fun _ => D * M + d * (L / √(2 * ε)))
    (ball_mem_nhds t₀ (by positivity : (0:ℝ) < ε / 2))
    (Filter.mem_of_superset (ball_mem_nhds t₀ (by positivity : (0:ℝ) < ε / 2)) fun t ht =>
      (hstepc t).aestronglyMeasurable.mul (hmeasP t ht))
    (by
      refine (integrable_const M).mono' ((hstepc t₀).aestronglyMeasurable.mul (hmeasP t₀ ht0)) ?_
      filter_upwards [hpos] with s hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (step_nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (step_le_one _)).trans
        (H.abs_initTerm_le' x (hs t₀ ht0)))
    (by
      refine ((hdstepc t₀).aestronglyMeasurable.mul (hmeasP t₀ ht0)).neg.sub
        ((hstepc t₀).aestronglyMeasurable.mul ?_)
      exact ((H.integrable_lapP T t₀ x).mono_measure
        (Measure.restrict_mono (Ioc_subset_Ioc_left (hball t₀ ht0).1.le) le_rfl)).1)
    (by
      filter_upwards [hpos] with s hs t ht
      have hst := hs t ht
      rw [Real.norm_eq_abs]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_neg, abs_mul]
        exact mul_le_mul (hD _) (H.abs_initTerm_le' x hst) (abs_nonneg _) hD0
      · rcases le_or_gt (s - t) ε with hle | hlt
        · rw [step_eq_zero hε hle, zero_mul, abs_zero]; positivity [H.lip_nonneg]
        · rw [abs_mul, abs_of_nonneg (step_nonneg _)]
          refine (mul_le_of_le_one_left (abs_nonneg _) (step_le_one _)).trans
            ((H.abs_lapP_le x s hst).trans ?_)
          gcongr
          exact H.lip_nonneg)
    (integrable_const _)
    (by
      filter_upwards [hpos] with s hs t ht
      have hst := hs t ht
      have h1 := ((hasDerivAt_step (ε := ε) (s - t)).comp t ((hasDerivAt_id t).const_sub s))
      have h2 := h1.mul (H.hasDerivAt_initTerm_time x hst)
      convert h2 using 1
      · rfl
      · simp only [F', Function.comp_apply]; ring)
  rw [hG]
  refine key.2.congr_of_eventuallyEq ?_
  exact Filter.mem_of_superset (ball_mem_nhds t₀ (by positivity : (0:ℝ) < ε / 2)) fun t ht =>
    hW t ht

theorem integrableOn_integrand (T t : ℝ) (x : Fin d → ℝ) :
    IntegrableOn (fun s => initTerm (fun y => h y s) x (s - t)) (Ioc t T) := by
  have : IsFiniteMeasure (volume.restrict (Ioc t T)) := by
    rw [isFiniteMeasure_restrict]; exact measure_Ioc_lt_top.ne
  refine (integrable_const M).mono' (H.aestronglyMeasurable_integrand T t x) ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs => ?_)
  rw [Real.norm_eq_abs]; exact H.abs_initTerm_le' x (sub_pos.2 hs.1)

/-- `|duhamel - duhamelW ε| ≤ 2 ε M`. -/
theorem abs_duhamel_sub_duhamelW_le {ε : ℝ} (hε : 0 < ε) {T t : ℝ} (htT : t ≤ T)
    (x : Fin d → ℝ) : |duhamel h T x t - duhamelW h T ε x t| ≤ 2 * ε * M := by
  have hI := H.integrableOn_integrand T t x
  have hI2 : IntegrableOn (fun s => step ε (s - t) * initTerm (fun y => h y s) x (s - t))
      (Ioc t T) :=
    hI.bdd_mul ((step_contDiff (n := 0)).continuous.comp
      (continuous_sub_right t)).aestronglyMeasurable
      (ae_of_all _ fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg (step_nonneg _)]; exact step_le_one _)
  unfold duhamel duhamelW
  rw [← integral_sub hI hI2]
  set m := min T (t + 2 * ε)
  have htm : t ≤ m := le_min htT (by linarith)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
    (Ioc_subset_Ioc_right (min_le_left _ _) : Ioc t m ⊆ Ioc t T) (fun s hs => by
      have h2 : t + 2 * ε < s := by
        by_contra hcon
        exact hs.2 ⟨hs.1.1, le_min hs.1.2 (not_lt.1 hcon)⟩
      simp only [step_eq_one hε (by linarith : 2 * ε ≤ s - t), one_mul, sub_self])]
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := M) measure_Ioc_lt_top fun s hs => ?_).trans ?_
  · rw [Real.norm_eq_abs, ← one_sub_mul, abs_mul,
      abs_of_nonneg (sub_nonneg.2 (step_le_one _))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [step_nonneg (ε := ε) (s - t)])).trans
      (H.abs_initTerm_le' x (sub_pos.2 hs.1))
  · rw [Real.volume_real_Ioc_of_le htm]
    have : m - t ≤ 2 * ε := by linarith [min_le_right T (t + 2 * ε)]
    nlinarith [H.M_nonneg]

theorem tendsto_duhamelW {T t : ℝ} (htT : t ≤ T) (x : Fin d → ℝ) :
    Tendsto (fun ε => duhamelW h T ε x t) (𝓝[>] 0) (𝓝 (duhamel h T x t)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun ε : ℝ => 2 * ε * M) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ => 2 * ε * M) (𝓝 0) (𝓝 (2 * 0 * M)) :=
      ((continuous_const.mul continuous_id).mul continuous_const).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact H.abs_duhamel_sub_duhamelW_le hε htT x

/-- The uniform estimate for the smoothed derivative. -/
theorem abs_duhamelG_sub_le {ε : ℝ} (hε : 0 < ε) {T t : ℝ} (htT : t + 2 * ε ≤ T)
    (x : Fin d → ℝ) {η : ℝ}
    (hη : ∀ s ∈ Icc (t + ε) (t + 2 * ε), |h x t - initTerm (fun y => h y s) x (s - t)| ≤ η) :
    |duhamelG h T ε x t - (-h x t - ∫ s in Ioc t T, lapP h x s (s - t))| ≤
      η + d * L * √(2 * (2 * ε)) := by
  obtain ⟨D, hD⟩ := exists_abs_deriv_step_le hε
  have hI := H.integrableOn_integrand T t x
  have hΛ := H.integrable_lapP T t x
  have hdc : Continuous fun s => deriv (step ε) (s - t) :=
    continuous_deriv_step.comp (continuous_sub_right t)
  have hsc : Continuous fun s => step ε (s - t) :=
    (step_contDiff (n := 0)).continuous.comp (continuous_sub_right t)
  have hfin : IsFiniteMeasure (volume.restrict (Ioc t T)) := by
    rw [isFiniteMeasure_restrict]; exact measure_Ioc_lt_top.ne
  have hA : IntegrableOn (fun s => deriv (step ε) (s - t) * initTerm (fun y => h y s) x (s - t))
      (Ioc t T) :=
    hI.bdd_mul hdc.aestronglyMeasurable (ae_of_all _ fun s => by
      rw [Real.norm_eq_abs]; exact hD _)
  have hB : IntegrableOn (fun s => step ε (s - t) * lapP h x s (s - t)) (Ioc t T) :=
    hΛ.bdd_mul hsc.aestronglyMeasurable (ae_of_all _ fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (step_nonneg _)]; exact step_le_one _)
  have hS' : IntegrableOn (fun s => deriv (step ε) (s - t)) (Ioc t T) :=
    hdc.integrableOn_Ioc
  have hsplit : duhamelG h T ε x t - (-h x t - ∫ s in Ioc t T, lapP h x s (s - t)) =
      (∫ s in Ioc t T, deriv (step ε) (s - t) * (h x t - initTerm (fun y => h y s) x (s - t))) +
      ∫ s in Ioc t T, (1 - step ε (s - t)) * lapP h x s (s - t) := by
    unfold duhamelG
    have e1 : ∫ s in Ioc t T, deriv (step ε) (s - t) * (h x t -
        initTerm (fun y => h y s) x (s - t)) =
        h x t - ∫ s in Ioc t T, deriv (step ε) (s - t) * initTerm (fun y => h y s) x (s - t) := by
      simp_rw [mul_sub]
      rw [integral_sub (hS'.mul_const _) hA, integral_mul_const, integral_deriv_step hε htT,
        one_mul]
    have e2 : ∫ s in Ioc t T, (1 - step ε (s - t)) * lapP h x s (s - t) =
        (∫ s in Ioc t T, lapP h x s (s - t)) -
          ∫ s in Ioc t T, step ε (s - t) * lapP h x s (s - t) := by
      simp_rw [sub_mul, one_mul]
      exact integral_sub hΛ hB
    have hAn : IntegrableOn (fun s => -(deriv (step ε) (s - t) *
        initTerm (fun y => h y s) x (s - t))) (Ioc t T) := hA.neg
    rw [e1, e2, integral_sub hAn hB, integral_neg]
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (g := fun s => deriv (step ε) (s - t) * η)
      (hS'.mul_const η) ?_).trans ?_
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (deriv_step_nonneg hε _)]
      by_cases h0 : deriv (step ε) (s - t) = 0
      · rw [h0, zero_mul, zero_mul]
      · obtain ⟨h1, h2⟩ := mem_of_deriv_step_ne_zero hε h0
        exact mul_le_mul_of_nonneg_left (hη s ⟨by linarith, by linarith⟩)
          (deriv_step_nonneg hε _)
    · rw [integral_mul_const, integral_deriv_step hε htT, one_mul]
  · have hsub : Ioc t (t + 2 * ε) ⊆ Ioc t T := Ioc_subset_Ioc_right htT
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc hsub (fun s hs => by
      have h2 : t + 2 * ε < s := by
        by_contra hcon
        exact hs.2 ⟨hs.1.1, not_lt.1 hcon⟩
      simp only [step_eq_one hε (by linarith : 2 * ε ≤ s - t), sub_self, zero_mul])]
    rw [← Real.norm_eq_abs]
    have hg : IntegrableOn (fun s => d * L * (1 / √(2 * (s - t)))) (Ioc t (t + 2 * ε)) :=
      (integrableOn_inv_sqrt_sub t (t + 2 * ε)).const_mul _
    refine (norm_integral_le_of_norm_le hg ?_).trans ?_
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.2 (step_le_one _))]
      refine (mul_le_of_le_one_left (abs_nonneg _)
        (by linarith [step_nonneg (ε := ε) (s - t)])).trans ?_
      refine (H.abs_lapP_le x s (sub_pos.2 hs.1)).trans (le_of_eq ?_)
      ring
    · rw [integral_const_mul, integral_inv_sqrt_sub (by linarith)]

/-- **Time derivative of the Duhamel term**: for `t < T` and `s ↦ h x s` continuous,
`∂ₜ duhamel h T x t = -h x t - Δ duhamel h T · t (x)`. -/
theorem hasDerivAt_duhamel (x : Fin d → ℝ) (hx : Continuous fun s => h x s) {T t : ℝ}
    (htT : t < T) :
    HasDerivAt (fun τ => duhamel h T x τ)
      (-h x t - divergence (grad fun y => duhamel h T y t) x) t := by
  have hlap : ∀ τ, divergence (grad fun y => duhamel h T y τ) x =
      ∫ s in Ioc τ T, lapP h x s (s - τ) := fun τ => H.duhamel_laplacian T τ x
  rw [hlap]
  set a := t - 1
  set b := (t + T) / 2
  have hbT : b < T := by simp only [b]; linarith
  refine hasDerivAt_of_tendstoUniformlyOn (l := 𝓝[>] (0:ℝ))
    (f := fun ε τ => duhamelW h T ε x τ) (f' := fun ε τ => duhamelG h T ε x τ)
    (g' := fun τ => -h x τ - ∫ s in Ioc τ T, lapP h x s (s - τ)) (s := Ioo a b) isOpen_Ioo
    ?_ ?_ ?_ ⟨by simp only [a]; linarith, by simp only [b]; linarith⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    have huc := (isCompact_Icc (a := a) (b := T)).uniformContinuousOn_of_continuous hx.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ, hδh⟩ := huc (η / 3) (by positivity)
    have ev : ∀ f : ℝ → ℝ, Continuous f → f 0 = 0 → ∀ c > 0, ∀ᶠ ε in 𝓝[>] (0:ℝ), f ε < c :=
      fun f hf h0 c hc =>
        ((hf.tendsto 0).eventually (gt_mem_nhds (by rw [h0]; exact hc))).filter_mono
          nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,
      ev (fun ε => 2 * ε) (by fun_prop) (by simp) δ hδ,
      ev (fun ε => 2 * ε) (by fun_prop) (by simp) (T - b) (by linarith),
      ev (fun ε => L * ((2 * d + 1) * √(2 * ε) / 2)) (by fun_prop) (by simp) (η / 3)
        (by positivity),
      ev (fun ε => d * L * √(2 * (2 * ε))) (by fun_prop) (by simp) (η / 3) (by positivity)]
      with ε hε h1 h2 h3 h4
    have hε : 0 < ε := hε
    intro τ hτ
    have hτa := hτ.1
    have hτb := hτ.2
    have hτT : τ + 2 * ε ≤ T := by linarith [hτ.2]
    have hb := H.abs_duhamelG_sub_le hε hτT x (η := η / 3 + L * ((2 * d + 1) * √(2 * ε) / 2))
      (fun s hs => by
        have hsτ : 0 < s - τ := by linarith [hs.1]
        have e1 : |h x τ - h x s| < η / 3 := by
          have := hδh τ ⟨hτ.1.le, by linarith⟩ s ⟨by linarith [hτ.1], by linarith [hs.2]⟩
            (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
          rwa [Real.dist_eq] at this
        have e2 := abs_initTerm_sub_self_le (H.cont s) (H.bdd · s) H.lip_nonneg
          (fun y y' => H.lip y y' s) hsτ x
        have e3 : L * ((2 * d + 1) * √(s - τ) / 2) ≤ L * ((2 * d + 1) * √(2 * ε) / 2) := by
          gcongr
          · exact H.lip_nonneg
          · linarith [hs.2]
        calc |h x τ - initTerm (fun y => h y s) x (s - τ)|
            ≤ |h x τ - h x s| + |initTerm (fun y => h y s) x (s - τ) - h x s| := by
              rw [abs_sub_comm (initTerm _ _ _)]; exact abs_sub_le _ _ _
          _ ≤ η / 3 + L * ((2 * d + 1) * √(2 * ε) / 2) := by linarith)
    rw [Real.dist_eq, abs_sub_comm]
    linarith
  · filter_upwards [self_mem_nhdsWithin] with ε hε τ _
    exact H.hasDerivAt_duhamelW T hε x τ
  · intro τ hτ
    exact H.tendsto_duhamelW (by linarith [hτ.2]) x

end DuhamelSource

/-! ### Joint continuity (rung V2d) -/

/-- The heat semigroup preserves the Lipschitz constant. -/
theorem abs_initTerm_sub_initTerm_le {f : (Fin d → ℝ) → ℝ} (hc : Continuous f) {M : ℝ}
    (hM : ∀ y, |f y| ≤ M) {L : ℝ} (hL : ∀ y y', |f y - f y'| ≤ L * ‖y - y'‖) {r : ℝ}
    (hr : 0 < r) (x y : Fin d → ℝ) :
    |initTerm f x r - initTerm f y r| ≤ L * ‖x - y‖ := by
  have hxy : x = y + (x - y) := by abel
  have hc' : Continuous fun w => f (w + (x - y)) := hc.comp (continuous_id.add continuous_const)
  rw [hxy, initTerm_add_right hr, ← initTerm_sub hc' (fun w => hM _) hc hM hr, ← hxy]
  refine abs_initTerm_le (hc'.sub hc).aestronglyMeasurable (fun w => ?_) hr y
  have := hL (w + (x - y)) w
  rwa [add_sub_cancel_left] at this

namespace DuhamelSource

variable {h : (Fin d → ℝ) → ℝ → ℝ} {M L : ℝ} (H : DuhamelSource h M L)
include H

omit H in
theorem duhamel_eq_zero {T t : ℝ} (hTt : T ≤ t) (x : Fin d → ℝ) : duhamel h T x t = 0 := by
  unfold duhamel; rw [Ioc_eq_empty (not_lt.2 hTt), Measure.restrict_empty, integral_zero_measure]

/-- `|duhamel h T x t| ≤ M (T - t)⁺`, for every `t`. -/
theorem abs_duhamel_le' (T t : ℝ) (x : Fin d → ℝ) : |duhamel h T x t| ≤ M * max (T - t) 0 := by
  rcases le_or_gt t T with htT | htT
  · rw [max_eq_left (by linarith)]; exact H.abs_duhamel_le htT x
  · rw [duhamel_eq_zero (h := h) htT.le, abs_zero]; exact mul_nonneg H.M_nonneg (le_max_right _ _)

/-- The Duhamel term is Lipschitz in `x`: `|duhamel x t - duhamel y t| ≤ L (T - t)⁺ ‖x - y‖`. -/
theorem abs_duhamel_sub_le (T t : ℝ) (x y : Fin d → ℝ) :
    |duhamel h T x t - duhamel h T y t| ≤ L * ‖x - y‖ * max (T - t) 0 := by
  rcases le_or_gt t T with htT | htT
  · unfold duhamel
    rw [← integral_sub (H.integrableOn_integrand T t x) (H.integrableOn_integrand T t y),
      ← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (C := L * ‖x - y‖) measure_Ioc_lt_top
      fun s hs => ?_).trans ?_
    · rw [Real.norm_eq_abs]
      exact abs_initTerm_sub_initTerm_le (H.cont s) (H.bdd · s) (fun y y' => H.lip y y' s)
        (sub_pos.2 hs.1) x y
    · rw [Real.volume_real_Ioc_of_le htT, max_eq_left (by linarith)]
  · rw [duhamel_eq_zero (h := h) htT.le, duhamel_eq_zero (h := h) htT.le, sub_zero, abs_zero]
    exact mul_nonneg (mul_nonneg H.lip_nonneg (norm_nonneg _)) (le_max_right _ _)

/-- `t ↦ duhamel h T x t` is continuous on `ℝ` (differentiable before `T`, `O(T - t)` at `T`,
zero after). -/
theorem continuous_duhamel_time (x : Fin d → ℝ) (hx : Continuous fun s => h x s) (T : ℝ) :
    Continuous fun t => duhamel h T x t := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_or_ge t T with htT | hTt
  · exact (H.hasDerivAt_duhamel x hx htT).continuousAt
  · rw [ContinuousAt, duhamel_eq_zero (h := h) hTt, tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero, Real.norm_eq_abs]
    have h0 : Tendsto (fun τ : ℝ => M * max (T - τ) 0) (𝓝 t) (𝓝 0) := by
      have : Tendsto (fun τ : ℝ => M * max (T - τ) 0) (𝓝 t) (𝓝 (M * max (T - t) 0)) :=
        (continuous_const.mul ((continuous_const.sub continuous_id).max continuous_const)).tendsto t
      rwa [max_eq_right (by linarith), mul_zero] at this
    exact squeeze_zero (fun _ => abs_nonneg _) (fun τ => H.abs_duhamel_le' T τ x) h0

/-- **Joint continuity of the Duhamel term** on all of `(Fin d → ℝ) × ℝ`, for a source whose
time slices `s ↦ h y s` are continuous. -/
theorem continuous_duhamel (hc : ∀ y, Continuous fun s => h y s) (T : ℝ) :
    Continuous fun q : (Fin d → ℝ) × ℝ => duhamel h T q.1 q.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, t₀⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ q : (Fin d → ℝ) × ℝ, ‖duhamel h T q.1 q.2 - duhamel h T x₀ t₀‖ ≤
      L * ‖q.1 - x₀‖ * max (T - q.2) 0 + |duhamel h T x₀ q.2 - duhamel h T x₀ t₀| := by
    intro q
    rw [Real.norm_eq_abs]
    calc |duhamel h T q.1 q.2 - duhamel h T x₀ t₀|
        ≤ |duhamel h T q.1 q.2 - duhamel h T x₀ q.2| +
            |duhamel h T x₀ q.2 - duhamel h T x₀ t₀| := abs_sub_le _ _ _
      _ ≤ _ := by gcongr; exact H.abs_duhamel_sub_le T q.2 q.1 x₀
  refine squeeze_zero (fun _ => norm_nonneg _) hb ?_
  have h1 : Tendsto (fun q : (Fin d → ℝ) × ℝ => L * ‖q.1 - x₀‖ * max (T - q.2) 0)
      (𝓝 (x₀, t₀)) (𝓝 (L * ‖x₀ - x₀‖ * max (T - t₀) 0)) :=
    ((continuous_const.mul (continuous_fst.sub continuous_const).norm).mul
      ((continuous_const.sub continuous_snd).max continuous_const)).tendsto _
  have h2 : Tendsto (fun q : (Fin d → ℝ) × ℝ => |duhamel h T x₀ q.2 - duhamel h T x₀ t₀|)
      (𝓝 (x₀, t₀)) (𝓝 |duhamel h T x₀ t₀ - duhamel h T x₀ t₀|) :=
    (((H.continuous_duhamel_time x₀ (hc x₀) T).comp continuous_snd).sub
      continuous_const).abs.tendsto _
  simpa using h1.add h2

end DuhamelSource

/-! ### The terminal term `P_{T-t} f` (rung V2d) -/

/-- The backward heat flow of terminal data `f`: `P_{T-t} f` before `T`, `f` from `T` on. -/
noncomputable def terminalTerm (f : (Fin d → ℝ) → ℝ) (T : ℝ) (x : Fin d → ℝ) (t : ℝ) : ℝ :=
  if t < T then initTerm f x (T - t) else f x

section Terminal

variable {f : (Fin d → ℝ) → ℝ} (hc : Continuous f) {M : ℝ} (hM : ∀ y, |f y| ≤ M)
include hc hM

/-- `t ↦ P_{T-t} f(x)` has derivative `-Δ P_{T-t} f(x)` before `T`. -/
theorem hasDerivAt_terminalTerm (x : Fin d → ℝ) {T t : ℝ} (htT : t < T) :
    HasDerivAt (fun τ => terminalTerm f T x τ)
      (-divergence (grad fun y => initTerm f y (T - t)) x) t := by
  have hpos : 0 < T - t := sub_pos.2 htT
  have h1 : HasDerivAt (initTerm f x) (divergence (grad fun y => initTerm f y (T - t)) x)
      (T - t) := by
    rw [← initTerm_heat_eq hc hM hpos x]
    exact (initTerm_differentiableAt_time hc hM hpos x).hasDerivAt
  have h2 := h1.comp t ((hasDerivAt_id t).const_sub T)
  simp only [mul_neg, mul_one] at h2
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds htT] with τ hτ
  simp [terminalTerm, show τ < T from hτ]

theorem contDiff_terminalTerm {T t : ℝ} (htT : t < T) :
    ContDiff ℝ ∞ (fun y => terminalTerm f T y t) := by
  simp only [terminalTerm, htT, ite_true]
  exact initTerm_contDiff_space hc hM (sub_pos.2 htT)

theorem abs_terminalTerm_le (T t : ℝ) (x : Fin d → ℝ) : |terminalTerm f T x t| ≤ M := by
  unfold terminalTerm
  split_ifs with htT
  · exact abs_initTerm_le hc.aestronglyMeasurable hM (sub_pos.2 htT) x
  · exact hM x

theorem abs_terminalTerm_sub_self_le {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ y y', |f y - f y'| ≤ L * ‖y - y'‖) (T t : ℝ) (x : Fin d → ℝ) :
    |terminalTerm f T x t - f x| ≤ L * ((2 * d + 1) * √(max (T - t) 0) / 2) := by
  unfold terminalTerm
  split_ifs with htT
  · rw [max_eq_left (by linarith)]
    exact abs_initTerm_sub_self_le hc hM hL0 hL (sub_pos.2 htT) x
  · rw [sub_self, abs_zero]; positivity

/-- **Joint continuity of the terminal term** on `(Fin d → ℝ) × ℝ` (Lipschitz data). -/
theorem continuous_terminalTerm {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ y y', |f y - f y'| ≤ L * ‖y - y'‖) (T : ℝ) :
    Continuous fun q : (Fin d → ℝ) × ℝ => terminalTerm f T q.1 q.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, t₀⟩
  rcases lt_or_ge t₀ T with htT | hTt
  · have hca : ContinuousAt (fun q : (Fin d → ℝ) × ℝ => initTerm f q.1 (T - q.2)) (x₀, t₀) := by
      have h1 := (initTerm_contDiffAt hc hM (x := x₀) (sub_pos.2 htT)).continuousAt
      have h2 : Continuous fun q : (Fin d → ℝ) × ℝ => (q.1, T - q.2) :=
        continuous_fst.prodMk (continuous_const.sub continuous_snd)
      have h3 := ContinuousAt.comp_of_eq (g := fun q : (Fin d → ℝ) × ℝ => initTerm f q.1 q.2)
        (f := fun q : (Fin d → ℝ) × ℝ => (q.1, T - q.2)) (x := (x₀, t₀)) h1 h2.continuousAt rfl
      exact h3
    refine hca.congr ?_
    have : {q : (Fin d → ℝ) × ℝ | q.2 < T} ∈ 𝓝 (x₀, t₀) :=
      (isOpen_lt continuous_snd continuous_const).mem_nhds htT
    filter_upwards [this] with q hq
    simp [terminalTerm, show q.2 < T from hq]
  · rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hval : terminalTerm f T x₀ t₀ = f x₀ := by simp [terminalTerm, not_lt.2 hTt]
    rw [hval]
    have hb : ∀ q : (Fin d → ℝ) × ℝ, ‖terminalTerm f T q.1 q.2 - f x₀‖ ≤
        L * ((2 * d + 1) * √(max (T - q.2) 0) / 2) + |f q.1 - f x₀| := fun q => by
      rw [Real.norm_eq_abs]
      calc |terminalTerm f T q.1 q.2 - f x₀|
          ≤ |terminalTerm f T q.1 q.2 - f q.1| + |f q.1 - f x₀| := abs_sub_le _ _ _
        _ ≤ _ := by gcongr; exact abs_terminalTerm_sub_self_le hc hM hL0 hL T q.2 q.1
    refine squeeze_zero (fun _ => norm_nonneg _) hb ?_
    have h1 : Tendsto (fun q : (Fin d → ℝ) × ℝ => L * ((2 * d + 1) * √(max (T - q.2) 0) / 2))
        (𝓝 (x₀, t₀)) (𝓝 (L * ((2 * d + 1) * √(max (T - t₀) 0) / 2))) :=
      (continuous_const.mul ((continuous_const.mul ((continuous_const.sub
        continuous_snd).max continuous_const).sqrt).div_const _)).tendsto _
    have h2 : Tendsto (fun q : (Fin d → ℝ) × ℝ => |f q.1 - f x₀|) (𝓝 (x₀, t₀))
        (𝓝 |f x₀ - f x₀|) := ((hc.comp continuous_fst).sub continuous_const).abs.tendsto _
    have h3 := h1.add h2
    rwa [max_eq_right (by linarith), Real.sqrt_zero, mul_zero, zero_div, mul_zero, sub_self,
      abs_zero, add_zero] at h3

end Terminal

end MathlibExt.GameTheory.MFGUniqueness
