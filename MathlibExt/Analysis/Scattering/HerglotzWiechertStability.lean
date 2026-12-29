/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime

/-! # Stability of the Herglotz–Wiechert inversion

Quantitative versions of the uniqueness theorems of `HerglotzWaveguideRayData` and
`HerglotzBenndorfTravelTime`, for two media `n₁, n₂` that satisfy Herglotz's condition and have the
same `ρ(R) = P`. The data are the radial ray integrals (not 3D geodesic travel times).

* `integral_weight_one`, `integral_weight_two`: `∫_s^P dp / √(p² - s²) = arcosh (P / s)` and
  `∫_s^P dp / (p √(p² - s²)) = arccos (s / P) / s`.
* `abs_log_le_of_rayAngle`: angle data within `δ` on `(s, P)` give
  `|log (r₂ / r₁)| ≤ (δ / π) arcosh (P / s)` for the radii with `ρ₁(r₁) = ρ₂(r₂) = s`;
  `abs_index_sub_le_of_rayAngle` turns this into a bound on `|n₁(r₁) - n₂(r₁)|` when `ρ₂` is
  Lipschitz.
* `abs_delayTime_sub_le`, `abs_rayAngle_sub_le_of_rayTime`: time data within `δ` give delay times
  within `δ (1 - p / P)` and angles within `2δ / p` (where the times are finite);
  `abs_log_le_of_rayTime`: `|log (r₂ / r₁)| ≤ 2 arccos (s / P) / (π s) · δ < δ / s`.
* `abs_slope_sub_le_landau`: two curves `D₁, D₂` on `(0, π)` within `δ` of each other, with
  antitone `M`-Lipschitz slopes and `16 δ < M π²`, have slopes within `2 √(M δ)` everywhere on
  `(0, π)` (a Landau-type squeeze, no boundary values needed).

Classical on paper (Herglotz 1907, Wiechert–Geiger 1910, Gerver–Markushevich 1966, Bessonova et al.
1974 for the `τ`–`p` route; Landau-type squeeze after Landau 1913). Not covered here: see
`HerglotzSlopeStability` for the bounds from the slopes and from `D(θ)`, under the order relation
`IsAngleSlope`; deriving `IsAngleSlope` and `D(θ)` from the 3D boundary distance is #1476's. -/

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HerglotzWiechertStability

open MeasureTheory Set Real Filter Topology
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
open MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime
open scoped ENNReal

/-! ## The two Abel weights in closed form -/

theorem weight_one_hasDerivAt {s p : ℝ} (hs : 0 < s) (hp : s < p) :
    HasDerivAt (fun p => arcosh (p / s)) (1 / √(p ^ 2 - s ^ 2)) p := by
  have h1 : p / s ∈ Ioi 1 := by rw [mem_Ioi, one_lt_div hs]; exact hp
  have := (hasDerivAt_arcosh h1).comp p ((hasDerivAt_id p).div_const s)
  refine HasDerivAt.congr_deriv this ?_
  have hsq : (p / s) ^ 2 - 1 = (p ^ 2 - s ^ 2) / s ^ 2 := by field_simp
  rw [hsq, sqrt_div' _ (sq_nonneg s), sqrt_sq hs.le]
  field_simp

theorem weight_one_continuousOn {s P : ℝ} (hs : 0 < s) :
    ContinuousOn (fun p => arcosh (p / s)) (Icc s P) :=
  continuousOn_arcosh.comp (continuousOn_id.div_const s) fun p hp => by
    rw [mem_Ici, le_div_iff₀ hs, one_mul]; exact hp.1

theorem weight_one_integrableOn {s P : ℝ} (hs : 0 < s) :
    IntegrableOn (fun p => 1 / √(p ^ 2 - s ^ 2)) (Ioc s P) :=
  intervalIntegral.integrableOn_deriv_of_nonneg (weight_one_continuousOn hs)
    (fun _ hp => weight_one_hasDerivAt hs hp.1) (fun _ _ => by positivity)

/-- `∫_s^P dp / √(p² - s²) = arcosh (P / s)`. -/
theorem integral_weight_one {s P : ℝ} (hs : 0 < s) (hsP : s ≤ P) :
    ∫ p in Ioo s P, 1 / √(p ^ 2 - s ^ 2) = arcosh (P / s) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hsP,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsP (weight_one_continuousOn hs)
      (fun _ hp => weight_one_hasDerivAt hs hp.1)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hsP).2 (weight_one_integrableOn hs)),
    div_self hs.ne', arcosh_zero, sub_zero]

theorem weight_two_hasDerivAt {s p : ℝ} (hs : 0 < s) (hp : s < p) :
    HasDerivAt (fun p => -(arcsin (s / p) / s)) (1 / (p * √(p ^ 2 - s ^ 2))) p := by
  have hp0 : 0 < p := hs.trans hp
  have hx1 : s / p ≠ 1 := by rw [Ne, div_eq_one_iff_eq hp0.ne']; exact hp.ne
  have hxm1 : s / p ≠ -1 := by
    intro h; have : 0 < s / p := div_pos hs hp0; linarith
  have hd := ((hasDerivAt_arcsin hxm1 hx1).comp p ((hasDerivAt_const p s).div (hasDerivAt_id p)
    hp0.ne')).div_const s |>.neg
  refine HasDerivAt.congr_deriv hd ?_
  have hsq : 1 - (s / p) ^ 2 = (p ^ 2 - s ^ 2) / p ^ 2 := by field_simp
  rw [hsq, sqrt_div' _ (sq_nonneg p), sqrt_sq hp0.le]
  have : 0 < √(p ^ 2 - s ^ 2) := sqrt_pos.2 (by nlinarith)
  field_simp
  ring

theorem weight_two_continuousOn {s P : ℝ} (hs : 0 < s) :
    ContinuousOn (fun p => -(arcsin (s / p) / s)) (Icc s P) :=
  ((continuous_arcsin.comp_continuousOn (continuousOn_const.div continuousOn_id
    fun p (hp : p ∈ Icc s P) => (hs.trans_le hp.1).ne')).div_const s).neg

theorem weight_two_integrableOn {s P : ℝ} (hs : 0 < s) :
    IntegrableOn (fun p => 1 / (p * √(p ^ 2 - s ^ 2))) (Ioc s P) :=
  intervalIntegral.integrableOn_deriv_of_nonneg (weight_two_continuousOn hs)
    (fun _ hp => weight_two_hasDerivAt hs hp.1)
    (fun p hp => by have := hs.trans hp.1; positivity)

/-- `∫_s^P dp / (p √(p² - s²)) = arccos (s / P) / s`. -/
theorem integral_weight_two {s P : ℝ} (hs : 0 < s) (hsP : s ≤ P) :
    ∫ p in Ioo s P, 1 / (p * √(p ^ 2 - s ^ 2)) = arccos (s / P) / s := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hsP,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsP (weight_two_continuousOn hs)
      (fun _ hp => weight_two_hasDerivAt hs hp.1)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hsP).2 (weight_two_integrableOn hs)),
    div_self hs.ne', arcsin_one, arccos_eq_pi_div_two_sub_arcsin]
  ring

/-! ## Two radii with the same `ρ` -/

/-- `|b - a| ≤ R |log (b / a)|` for `a, b ∈ (0, R]`. -/
theorem abs_sub_le_mul_abs_log {a b R : ℝ} (ha : 0 < a) (hb : 0 < b) (haR : a ≤ R)
    (hbR : b ≤ R) : |b - a| ≤ R * |Real.log (b / a)| := by
  rcases le_total a b with h | h
  · have hl := one_sub_inv_le_log_of_pos (div_pos hb ha)
    rw [inv_div] at hl
    have : (b - a) / b ≤ Real.log (b / a) := by
      have : (b - a) / b = 1 - a / b := by field_simp
      linarith
    rw [abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg (le_trans (div_nonneg (sub_nonneg.2 h)
      hb.le) this)]
    rw [div_le_iff₀ hb] at this
    nlinarith [Real.log_nonneg ((one_le_div ha).2 h)]
  · have hl := one_sub_inv_le_log_of_pos (div_pos ha hb)
    rw [inv_div] at hl
    have : (a - b) / a ≤ Real.log (a / b) := by
      have : (a - b) / a = 1 - b / a := by field_simp
      linarith
    have hlog : Real.log (b / a) = -Real.log (a / b) := by
      rw [← Real.log_inv, inv_div]
    rw [abs_of_nonpos (sub_nonpos.2 h), hlog, abs_neg,
      abs_of_nonneg (le_trans (div_nonneg (sub_nonneg.2 h) ha.le) this)]
    rw [div_le_iff₀ ha] at this
    nlinarith [Real.log_nonneg ((one_le_div hb).2 h)]

/-- The core estimate: if the angle data differ by at most `g` almost everywhere on `(s, P)`, the
two radii with `ρ₁(r₁) = ρ₂(r₂) = s` satisfy `|log (r₂ / r₁)| ≤ π⁻¹ ∫_s^P g / √(p² - s²)`. -/
theorem abs_log_le_of_rayAngle_ae {n₁ n₂ : ℝ → ℝ} {R r₁ r₂ : ℝ} {g : ℝ → ℝ}
    (hn₁ : ContinuousOn n₁ (Icc 0 R)) (hn₂ : ContinuousOn n₂ (Icc 0 R))
    (hm₁ : StrictMonoOn (rho n₁) (Icc 0 R)) (hm₂ : StrictMonoOn (rho n₂) (Icc 0 R))
    (hr₁ : r₁ ∈ Ioo 0 R) (hr₂ : r₂ ∈ Ioo 0 R) (hs : rho n₁ r₁ = rho n₂ r₂)
    (hP : rho n₁ R = rho n₂ R)
    (hgi : IntegrableOn (fun p => g p / √(p ^ 2 - rho n₁ r₁ ^ 2)) (Ioo (rho n₁ r₁) (rho n₁ R)))
    (hδ : ∀ᵐ p ∂(volume.restrict (Ioo (rho n₁ r₁) (rho n₁ R))),
      |rayAngle n₁ R p - rayAngle n₂ R p| ≤ g p) :
    |Real.log (r₂ / r₁)| ≤
      π⁻¹ * ∫ p in Ioo (rho n₁ r₁) (rho n₁ R), g p / √(p ^ 2 - rho n₁ r₁ ^ 2) := by
  obtain ⟨s, hsd⟩ : ∃ s, s = rho n₁ r₁ := ⟨_, rfl⟩
  obtain ⟨P, hPd⟩ : ∃ P, P = rho n₁ R := ⟨_, rfl⟩
  rw [← hsd, ← hPd] at hgi hδ ⊢
  have e₁ := herglotz_wiechert_inversion hn₁ hm₁ hr₁
  have e₂ := herglotz_wiechert_inversion hn₂ hm₂ hr₂
  rw [← hsd, ← hPd] at e₁
  rw [← hs, ← hsd, ← hP, ← hPd] at e₂
  set f₁ := fun p => rayAngle n₁ R p / √(p ^ 2 - s ^ 2) with hf₁
  set f₂ := fun p => rayAngle n₂ R p / √(p ^ 2 - s ^ 2) with hf₂
  have hpos : ∀ {r}, r ∈ Ioo 0 R → 0 < Real.log (R / r) := fun hr =>
    Real.log_pos ((one_lt_div hr.1).2 hr.2)
  have hint : ∀ {f : ℝ → ℝ} {r}, r ∈ Ioo 0 R →
      Real.log (R / r) = π⁻¹ * ∫ p in Ioo s P, f p → IntegrableOn f (Ioo s P) := by
    intro f r hr he
    by_contra hni
    have := hpos hr
    rw [he, integral_undef hni, mul_zero] at this
    exact lt_irrefl _ this
  have hi₁ := hint hr₁ e₁
  have hi₂ := hint hr₂ e₂
  have hlog : Real.log (r₂ / r₁) = Real.log (R / r₁) - Real.log (R / r₂) := by
    rw [← Real.log_div (div_pos (hr₁.1.trans hr₁.2) hr₁.1).ne'
      (div_pos (hr₂.1.trans hr₂.2) hr₂.1).ne']
    congr 1; field_simp [hr₁.1.ne', hr₂.1.ne', (hr₁.1.trans hr₁.2).ne']
  rw [hlog, e₁, e₂, ← mul_sub, ← integral_sub hi₁ hi₂, abs_mul,
    abs_of_pos (inv_pos.2 pi_pos)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 pi_pos).le
  refine norm_integral_le_of_norm_le (f := fun p => f₁ p - f₂ p) hgi ?_
  filter_upwards [hδ, ae_restrict_mem measurableSet_Ioo] with p hp hpm
  have hsq : 0 ≤ √(p ^ 2 - s ^ 2) := sqrt_nonneg _
  simp only [hf₁, hf₂, Real.norm_eq_abs, ← sub_div, abs_div, abs_of_nonneg hsq]
  exact div_le_div_of_nonneg_right hp hsq

/-! ## Stability from noisy angles -/

/-- **Lipschitz stability from the angle data.** If the angle data of two media with the same
`ρ(R) = P` differ by at most `δ` on `(s, P)`, the radii where `ρ₁(r₁) = ρ₂(r₂) = s` satisfy
`|log (r₂ / r₁)| ≤ (δ / π) arcosh (P / s)`. -/
theorem abs_log_le_of_rayAngle {n₁ n₂ : ℝ → ℝ} {R r₁ r₂ δ : ℝ}
    (hn₁ : ContinuousOn n₁ (Icc 0 R)) (hn₂ : ContinuousOn n₂ (Icc 0 R))
    (hm₁ : StrictMonoOn (rho n₁) (Icc 0 R)) (hm₂ : StrictMonoOn (rho n₂) (Icc 0 R))
    (hr₁ : r₁ ∈ Ioo 0 R) (hr₂ : r₂ ∈ Ioo 0 R) (hs : rho n₁ r₁ = rho n₂ r₂)
    (hP : rho n₁ R = rho n₂ R)
    (hδ : ∀ p ∈ Ioo (rho n₁ r₁) (rho n₁ R), |rayAngle n₁ R p - rayAngle n₂ R p| ≤ δ) :
    |Real.log (r₂ / r₁)| ≤ δ / π * arcosh (rho n₁ R / rho n₁ r₁) := by
  have hR : 0 ≤ R := (hr₁.1.trans hr₁.2).le
  have hs0 : 0 < rho n₁ r₁ := by
    have := hm₁ ⟨le_rfl, hR⟩ ⟨hr₁.1.le, hr₁.2.le⟩ hr₁.1; rwa [rho_zero] at this
  have hsP : rho n₁ r₁ ≤ rho n₁ R := (hm₁ ⟨hr₁.1.le, hr₁.2.le⟩ ⟨hR, le_rfl⟩ hr₁.2).le
  have hgi : IntegrableOn (fun p => δ / √(p ^ 2 - rho n₁ r₁ ^ 2))
      (Ioo (rho n₁ r₁) (rho n₁ R)) := by
    have := ((weight_one_integrableOn (P := rho n₁ R) hs0).mono_set Ioo_subset_Ioc_self).const_mul δ
    exact IntegrableOn.congr_fun this (fun p _ => mul_one_div δ _) measurableSet_Ioo
  have := abs_log_le_of_rayAngle_ae (g := fun _ => δ) hn₁ hn₂ hm₁ hm₂ hr₁ hr₂ hs hP hgi
    ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall hδ))
  refine this.trans (le_of_eq ?_)
  have h1 : (fun p => δ / √(p ^ 2 - rho n₁ r₁ ^ 2)) =
      fun p => δ * (1 / √(p ^ 2 - rho n₁ r₁ ^ 2)) := by
    ext p; ring
  rw [h1, integral_const_mul, integral_weight_one hs0 hsP]
  ring

/-- **Lipschitz stability of the index from the angle data**: with `ρ₂` `L`-Lipschitz,
`|n₁(r₁) - n₂(r₁)| ≤ L R δ arcosh (P / ρ₁(r₁)) / (π r₁)`. -/
theorem abs_index_sub_le_of_rayAngle {n₁ n₂ : ℝ → ℝ} {R r₁ r₂ δ L : ℝ}
    (hn₁ : ContinuousOn n₁ (Icc 0 R)) (hn₂ : ContinuousOn n₂ (Icc 0 R))
    (hm₁ : StrictMonoOn (rho n₁) (Icc 0 R)) (hm₂ : StrictMonoOn (rho n₂) (Icc 0 R))
    (hr₁ : r₁ ∈ Ioo 0 R) (hr₂ : r₂ ∈ Ioo 0 R) (hs : rho n₁ r₁ = rho n₂ r₂)
    (hP : rho n₁ R = rho n₂ R)
    (hδ : ∀ p ∈ Ioo (rho n₁ r₁) (rho n₁ R), |rayAngle n₁ R p - rayAngle n₂ R p| ≤ δ)
    (hL0 : 0 ≤ L) (hL : ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R, |rho n₂ x - rho n₂ y| ≤ L * |x - y|) :
    |n₁ r₁ - n₂ r₁| ≤ L * R * (δ / π * arcosh (rho n₁ R / rho n₁ r₁)) / r₁ := by
  have hlog := abs_log_le_of_rayAngle hn₁ hn₂ hm₁ hm₂ hr₁ hr₂ hs hP hδ
  have hr := abs_sub_le_mul_abs_log hr₁.1 hr₂.1 hr₁.2.le hr₂.2.le
  have hρ := hL r₂ ⟨hr₂.1.le, hr₂.2.le⟩ r₁ ⟨hr₁.1.le, hr₁.2.le⟩
  rw [← hs] at hρ
  have hR : 0 ≤ R := (hr₁.1.trans hr₁.2).le
  have hn : n₁ r₁ - n₂ r₁ = (rho n₁ r₁ - rho n₂ r₁) / r₁ := by
    rw [rho, rho]; field_simp [hr₁.1.ne']
  rw [hn, abs_div, abs_of_pos hr₁.1]
  refine div_le_div_of_nonneg_right ?_ hr₁.1.le
  calc |rho n₁ r₁ - rho n₂ r₁| ≤ L * |r₂ - r₁| := hρ
    _ ≤ L * (R * |Real.log (r₂ / r₁)|) := mul_le_mul_of_nonneg_left hr hL0
    _ ≤ L * R * (δ / π * arcosh (rho n₁ R / rho n₁ r₁)) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hlog (mul_nonneg hL0 hR)

/-! ## Stability from noisy times -/

/-- `∫_p^P dq / q² = 1/p - 1/P`. -/
theorem integral_inv_sq {p P : ℝ} (hp : 0 < p) (hpP : p ≤ P) :
    ∫ q in Ioo p P, 1 / q ^ 2 = 1 / p - 1 / P := by
  have hpos : ∀ x ∈ uIcc p P, 0 < x := fun x hx => by
    rw [uIcc_of_le hpP] at hx; exact hp.trans_le hx.1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpP,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun q => -q⁻¹) (f' := fun q => 1 / q ^ 2)
      (fun x hx => by
        have := (hasDerivAt_inv (hpos x hx).ne').neg
        refine this.congr_deriv ?_
        rw [neg_neg, one_div])
      (ContinuousOn.intervalIntegrable fun x hx => (continuousAt_const.div
        (continuousAt_id.pow 2) (pow_ne_zero 2 (hpos x hx).ne')).continuousWithinAt)]
  simp only [one_div]; ring

/-- The delay time over `p` as a Bochner integral of the times, `τ(p)/p = ∫_p^P T(q)/q² dq`,
with the integrand integrable. -/
theorem delayTime_div_eq_integral {n : ℝ → ℝ} {R p : ℝ} (hR : 0 < R)
    (hn : ContinuousOn n (Icc 0 R)) (hm : StrictMonoOn (rho n) (Icc 0 R))
    (hp : p ∈ Ioo 0 (rho n R)) :
    IntegrableOn (fun q => rayTime n R q / q ^ 2) (Ioo p (rho n R)) ∧
      delayTime n R p / p = ∫ q in Ioo p (rho n R), rayTime n R q / q ^ 2 := by
  obtain ⟨L, hLm, hLeq, hLint⟩ := delay_tonelli hR hn hm hp
  have hfin : ∫⁻ q in Ioo p (rho n R), L q ≠ ⊤ := by rw [hLint]; exact ENNReal.ofReal_ne_top
  have hae : ∀ᵐ q ∂(volume.restrict (Ioo p (rho n R))), rayTime n R q / q ^ 2 = (L q).toReal := by
    filter_upwards [timeL_ae_ne_top hR hn hm hp, ae_restrict_mem measurableSet_Ioo] with q hq hqS
    have hq0 : 0 ≤ q := (hp.1.trans hqS.1).le
    rw [hLeq q hqS, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      rayTime_eq_toReal hR.le hn hq0]
    ring
  have hint : Integrable (fun q => (L q).toReal) (volume.restrict (Ioo p (rho n R))) :=
    integrable_toReal_of_lintegral_ne_top hLm.aemeasurable hfin
  refine ⟨hint.congr (hae.mono fun _ h => h.symm), ?_⟩
  rw [integral_congr_ae hae, integral_toReal hLm.aemeasurable (ae_lt_top hLm hfin), hLint,
    ENNReal.toReal_ofReal (div_nonneg (delayTime_nonneg hR.le hp.1.le) hp.1.le)]

/-- Noisy times give noisy delay times: `|τ₁(p) - τ₂(p)| ≤ δ (1 - p / P)`. -/
theorem abs_delayTime_sub_le {n₁ n₂ : ℝ → ℝ} {R p δ : ℝ} (hR : 0 < R)
    (hn₁ : ContinuousOn n₁ (Icc 0 R)) (hn₂ : ContinuousOn n₂ (Icc 0 R))
    (hm₁ : StrictMonoOn (rho n₁) (Icc 0 R)) (hm₂ : StrictMonoOn (rho n₂) (Icc 0 R))
    (hP : rho n₁ R = rho n₂ R) (hp : p ∈ Ioo 0 (rho n₁ R))
    (hδ : ∀ q ∈ Ioo p (rho n₁ R), |rayTime n₁ R q - rayTime n₂ R q| ≤ δ) :
    |delayTime n₁ R p - delayTime n₂ R p| ≤ δ * (1 - p / rho n₁ R) := by
  obtain ⟨hi₁, e₁⟩ := delayTime_div_eq_integral hR hn₁ hm₁ hp
  obtain ⟨hi₂, e₂⟩ := delayTime_div_eq_integral hR hn₂ hm₂ (hP ▸ hp)
  rw [← hP] at hi₂ e₂
  have hp0 := hp.1
  have hsplit : delayTime n₁ R p - delayTime n₂ R p =
      p * ∫ q in Ioo p (rho n₁ R), (rayTime n₁ R q / q ^ 2 - rayTime n₂ R q / q ^ 2) := by
    rw [integral_sub hi₁ hi₂, ← e₁, ← e₂]; field_simp
  have hg : IntegrableOn (fun q => δ * (1 / q ^ 2)) (Ioo p (rho n₁ R)) := by
    refine (ContinuousOn.integrableOn_Icc (continuousOn_const.mul (continuousOn_const.div
      (continuousOn_id.pow 2) fun x hx => pow_ne_zero 2 (hp0.trans_le hx.1).ne'))).mono_set
      Ioo_subset_Icc_self
  have hb := norm_integral_le_of_norm_le
    (f := fun q => rayTime n₁ R q / q ^ 2 - rayTime n₂ R q / q ^ 2) hg (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
      have hq2 : 0 < q ^ 2 := by have := hp0.trans hq.1; positivity
      rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hq2, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_right (hδ q hq) (by positivity))
  rw [integral_const_mul, integral_inv_sq hp0 hp.2.le, Real.norm_eq_abs] at hb
  rw [hsplit, abs_mul, abs_of_pos hp0]
  calc p * |∫ q in Ioo p (rho n₁ R), (rayTime n₁ R q / q ^ 2 - rayTime n₂ R q / q ^ 2)| ≤
        p * (δ * (1 / p - 1 / rho n₁ R)) := mul_le_mul_of_nonneg_left hb hp0.le
    _ = δ * (1 - p / rho n₁ R) := by field_simp

/-- **Noisy times give noisy angles**: `|ΔΘ₁(p) - ΔΘ₂(p)| ≤ 2δ / p` wherever both times are
finite. -/
theorem abs_rayAngle_sub_le_of_rayTime {n₁ n₂ : ℝ → ℝ} {R p δ : ℝ} (hR : 0 < R)
    (hn₁ : ContinuousOn n₁ (Icc 0 R)) (hn₂ : ContinuousOn n₂ (Icc 0 R))
    (hm₁ : StrictMonoOn (rho n₁) (Icc 0 R)) (hm₂ : StrictMonoOn (rho n₂) (Icc 0 R))
    (hP : rho n₁ R = rho n₂ R) (hp : p ∈ Ioo 0 (rho n₁ R))
    (hδ : ∀ q ∈ Ico p (rho n₁ R), |rayTime n₁ R q - rayTime n₂ R q| ≤ δ)
    (hf₁ : timeL n₁ R p ≠ ⊤) (hf₂ : timeL n₂ R p ≠ ⊤) :
    |rayAngle n₁ R p - rayAngle n₂ R p| ≤ 2 * δ / p := by
  have hp0 := hp.1
  have hd := abs_delayTime_sub_le hR hn₁ hn₂ hm₁ hm₂ hP hp fun q hq => hδ q ⟨hq.1.le, hq.2⟩
  have hT := hδ p ⟨le_rfl, hp.2⟩
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hT
  have hpP : 0 ≤ p / rho n₁ R := div_nonneg hp0.le (hp0.trans hp.2).le
  have e₁ := rayTime_eq_delay_add hR.le hn₁ hm₁ hp0 hf₁
  have e₂ := rayTime_eq_delay_add hR.le hn₂ hm₂ hp0 hf₂
  have hkey : p * (rayAngle n₁ R p - rayAngle n₂ R p) =
      (rayTime n₁ R p - rayTime n₂ R p) - (delayTime n₁ R p - delayTime n₂ R p) := by
    rw [e₁, e₂]; ring
  have h2 : |p * (rayAngle n₁ R p - rayAngle n₂ R p)| ≤ 2 * δ := by
    rw [hkey]
    refine (abs_sub _ _).trans ?_
    nlinarith
  rw [abs_mul, abs_of_pos hp0] at h2
  rw [le_div_iff₀ hp0, mul_comm]; exact h2

/-- **Lipschitz stability from the time data.** If the times of two media with the same
`ρ(R) = P` differ by at most `δ` on `(0, P)`, then the radii with `ρ₁(r₁) = ρ₂(r₂) = s` satisfy
`|log (r₂ / r₁)| ≤ 2 arccos (s / P) / (π s) · δ`. -/
theorem abs_log_le_of_rayTime {n₁ n₂ : ℝ → ℝ} {R r₁ r₂ δ : ℝ}
    (hn₁ : ContinuousOn n₁ (Icc 0 R)) (hn₂ : ContinuousOn n₂ (Icc 0 R))
    (hm₁ : StrictMonoOn (rho n₁) (Icc 0 R)) (hm₂ : StrictMonoOn (rho n₂) (Icc 0 R))
    (hr₁ : r₁ ∈ Ioo 0 R) (hr₂ : r₂ ∈ Ioo 0 R) (hs : rho n₁ r₁ = rho n₂ r₂)
    (hP : rho n₁ R = rho n₂ R)
    (hδ : ∀ q ∈ Ioo 0 (rho n₁ R), |rayTime n₁ R q - rayTime n₂ R q| ≤ δ) :
    |Real.log (r₂ / r₁)| ≤
      2 * arccos (rho n₁ r₁ / rho n₁ R) / (π * rho n₁ r₁) * δ := by
  have hR : 0 < R := hr₁.1.trans hr₁.2
  have hs0 : 0 < rho n₁ r₁ := by
    have := hm₁ ⟨le_rfl, hR.le⟩ ⟨hr₁.1.le, hr₁.2.le⟩ hr₁.1; rwa [rho_zero] at this
  have hsP : rho n₁ r₁ < rho n₁ R := hm₁ ⟨hr₁.1.le, hr₁.2.le⟩ ⟨hR.le, le_rfl⟩ hr₁.2
  have hsI : rho n₁ r₁ ∈ Ioo 0 (rho n₁ R) := ⟨hs0, hsP⟩
  have hsI₂ : rho n₁ r₁ ∈ Ioo 0 (rho n₂ R) := hP ▸ hsI
  have ha₁ := timeL_ae_ne_top hR hn₁ hm₁ hsI
  have ha₂ := timeL_ae_ne_top hR hn₂ hm₂ hsI₂
  rw [← hP] at ha₂
  have hgi : IntegrableOn (fun p => 2 * δ / p / √(p ^ 2 - rho n₁ r₁ ^ 2))
      (Ioo (rho n₁ r₁) (rho n₁ R)) := by
    have := ((weight_two_integrableOn (P := rho n₁ R) hs0).mono_set
      Ioo_subset_Ioc_self).const_mul (2 * δ)
    exact IntegrableOn.congr_fun this (fun p _ => by rw [div_div, mul_one_div])
      measurableSet_Ioo
  have := abs_log_le_of_rayAngle_ae (g := fun p => 2 * δ / p) hn₁ hn₂ hm₁ hm₂ hr₁ hr₂ hs hP hgi
    (by
      filter_upwards [ha₁, ha₂, ae_restrict_mem measurableSet_Ioo] with p h₁ h₂ hp
      exact abs_rayAngle_sub_le_of_rayTime hR hn₁ hn₂ hm₁ hm₂ hP ⟨hs0.trans hp.1, hp.2⟩
        (fun q hq => hδ q ⟨hs0.trans (hp.1.trans_le hq.1), hq.2⟩) h₁ h₂)
  refine this.trans (le_of_eq ?_)
  have h1 : (fun p => 2 * δ / p / √(p ^ 2 - rho n₁ r₁ ^ 2)) =
      fun p => 2 * δ * (1 / (p * √(p ^ 2 - rho n₁ r₁ ^ 2))) := by
    ext p; rw [div_div, mul_one_div]
  rw [h1, integral_const_mul, integral_weight_two hs0 hsP.le]
  field_simp

/-- The time bound is below `δ / s`. -/
theorem abs_log_lt_of_rayTime {n₁ n₂ : ℝ → ℝ} {R r₁ r₂ δ : ℝ}
    (hn₁ : ContinuousOn n₁ (Icc 0 R)) (hn₂ : ContinuousOn n₂ (Icc 0 R))
    (hm₁ : StrictMonoOn (rho n₁) (Icc 0 R)) (hm₂ : StrictMonoOn (rho n₂) (Icc 0 R))
    (hr₁ : r₁ ∈ Ioo 0 R) (hr₂ : r₂ ∈ Ioo 0 R) (hs : rho n₁ r₁ = rho n₂ r₂)
    (hP : rho n₁ R = rho n₂ R) (hδ0 : 0 < δ)
    (hδ : ∀ q ∈ Ioo 0 (rho n₁ R), |rayTime n₁ R q - rayTime n₂ R q| ≤ δ) :
    |Real.log (r₂ / r₁)| < δ / rho n₁ r₁ := by
  have hR : 0 < R := hr₁.1.trans hr₁.2
  have hs0 : 0 < rho n₁ r₁ := by
    have := hm₁ ⟨le_rfl, hR.le⟩ ⟨hr₁.1.le, hr₁.2.le⟩ hr₁.1; rwa [rho_zero] at this
  have hP0 : 0 < rho n₁ R := hs0.trans (hm₁ ⟨hr₁.1.le, hr₁.2.le⟩ ⟨hR.le, le_rfl⟩ hr₁.2)
  have ha : arccos (rho n₁ r₁ / rho n₁ R) < π / 2 :=
    arccos_lt_pi_div_two.2 (div_pos hs0 hP0)
  refine (abs_log_le_of_rayTime hn₁ hn₂ hm₁ hm₂ hr₁ hr₂ hs hP hδ).trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_div_iff₀ (mul_pos pi_pos hs0) hs0]
  have := mul_lt_mul_of_pos_right ha (mul_pos hδ0 hs0)
  nlinarith [pi_pos]

/-! ## A Landau squeeze for the travel-time curve -/

theorem le_of_deriv_nonpos {f f' : ℝ → ℝ} {x y : ℝ} (hxy : x ≤ y)
    (hd : ∀ t ∈ Icc x y, HasDerivAt f (f' t) t) (hn : ∀ t ∈ Icc x y, f' t ≤ 0) : f y ≤ f x :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc x y)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => hn t (interior_subset ht)) ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy

/-- One side of the squeeze. -/
theorem landau_one_side {D₁ D₂ p₁ p₂ : ℝ → ℝ} {M δ θ : ℝ} (hM : 0 < M) (hδ : 0 < δ)
    (hsmall : 16 * δ < M * π ^ 2)
    (hD₁ : ∀ t ∈ Ioo 0 π, HasDerivAt D₁ (p₁ t) t) (hD₂ : ∀ t ∈ Ioo 0 π, HasDerivAt D₂ (p₂ t) t)
    (ha₁ : AntitoneOn p₁ (Ioo 0 π)) (ha₂ : AntitoneOn p₂ (Ioo 0 π))
    (hL₁ : ∀ x ∈ Ioo 0 π, ∀ y ∈ Ioo 0 π, |p₁ x - p₁ y| ≤ M * |x - y|)
    (hL₂ : ∀ x ∈ Ioo 0 π, ∀ y ∈ Ioo 0 π, |p₂ x - p₂ y| ≤ M * |x - y|)
    (hclose : ∀ t ∈ Ioo 0 π, |D₁ t - D₂ t| ≤ δ) (hθ : θ ∈ Ioo 0 π) :
    p₁ θ - p₂ θ ≤ 2 * √(M * δ) := by
  set h := 2 * √(δ / M) with hh
  have hpos : 0 < h := by positivity
  have hh2 : h ^ 2 = 4 * δ / M := by
    rw [hh, mul_pow, sq_sqrt (div_nonneg hδ.le hM.le)]; ring
  have hhπ : h < π / 2 := by
    have : h ^ 2 < (π / 2) ^ 2 := by
      rw [hh2, div_pow, div_lt_div_iff₀ hM (by norm_num)]; nlinarith
    exact (pow_lt_pow_iff_left₀ hpos.le (by positivity) two_ne_zero).1 this
  have hprod : h * (2 * √(M * δ)) = 4 * δ := by
    rw [hh, show 2 * √(δ / M) * (2 * √(M * δ)) = 4 * (√(δ / M) * √(M * δ)) by ring,
      ← sqrt_mul (div_nonneg hδ.le hM.le), show δ / M * (M * δ) = δ ^ 2 by field_simp,
      sqrt_sq hδ.le]
  have hMh : M * h ^ 2 = 4 * δ := by rw [hh2]; field_simp
  -- the key inequality: h (p₁ θ - p₂ θ) ≤ 4δ
  suffices hk : h * (p₁ θ - p₂ θ) ≤ 4 * δ by
    rw [← hprod] at hk; exact le_of_mul_le_mul_left hk hpos
  have hsub : ∀ {x y}, x ∈ Ioo 0 π → y ∈ Ioo 0 π → Icc x y ⊆ Ioo 0 π := fun hx hy _ ht =>
    ⟨hx.1.trans_le ht.1, ht.2.trans_lt hy.2⟩
  rcases lt_or_ge (θ + h) π with hcase | hcase
  · -- forward step
    have hy : θ + h ∈ Ioo 0 π := ⟨by linarith [hθ.1], hcase⟩
    have hxy : θ ≤ θ + h := by linarith
    have hS := hsub hθ hy
    -- D₁(θ+h) - D₁(θ) ≥ h p₁ θ - M h² / 2
    have l₁ := le_of_deriv_nonpos (f := fun t => -(D₁ t - D₁ θ - (t - θ) * p₁ θ) -
        M / 2 * (t - θ) ^ 2) (f' := fun t => -(p₁ t - p₁ θ) - M * (t - θ)) hxy
      (fun t ht => by
        have := (((hD₁ t (hS ht)).sub_const (D₁ θ)).sub
          (((hasDerivAt_id t).sub_const θ).mul_const (p₁ θ))).neg.sub
          ((((hasDerivAt_id t).sub_const θ).pow 2).const_mul (M / 2))
        refine this.congr_deriv ?_
        simp only [id]; ring)
      (fun t ht => by
        have := hL₁ t (hS ht) θ hθ
        rw [abs_of_nonneg (sub_nonneg.2 ht.1)] at this
        have := (neg_abs_le (p₁ t - p₁ θ)).trans' (neg_le_neg this)
        linarith)
    -- D₂(θ+h) - D₂(θ) ≤ h p₂ θ
    have l₂ := le_of_deriv_nonpos (f := fun t => D₂ t - D₂ θ - (t - θ) * p₂ θ)
      (f' := fun t => p₂ t - p₂ θ) hxy
      (fun t ht => by
        have := ((hD₂ t (hS ht)).sub_const (D₂ θ)).sub
          (((hasDerivAt_id t).sub_const θ).mul_const (p₂ θ))
        refine this.congr_deriv ?_
        ring)
      (fun t ht => sub_nonpos.2 (ha₂ hθ (hS ht) ht.1))
    have e : θ + h - θ = h := by ring
    simp only [sub_self, zero_mul, neg_zero, e] at l₁ l₂
    have c₁ := hclose θ hθ
    have c₂ := hclose (θ + h) hy
    rw [abs_le] at c₁ c₂
    linarith
  · -- backward step
    have hx : θ - h ∈ Ioo 0 π := ⟨by linarith [hθ.2], by linarith [hθ.2]⟩
    have hxy : θ - h ≤ θ := by linarith
    have hS := hsub hx hθ
    -- D₁(θ) - D₁(θ - h) ≥ h p₁ θ
    have l₁ := le_of_deriv_nonpos (f := fun t => (D₁ θ - D₁ t) - (θ - t) * p₁ θ)
      (f' := fun t => p₁ θ - p₁ t) hxy
      (fun t ht => by
        have := ((hD₁ t (hS ht)).const_sub (D₁ θ)).sub
          (((hasDerivAt_id t).const_sub θ).mul_const (p₁ θ))
        refine this.congr_deriv ?_
        ring)
      (fun t ht => by
        have h' : p₁ θ ≤ p₁ t := ha₁ (hS ht) hθ ht.2
        linarith)
    -- D₂(θ) - D₂(θ - h) ≤ h p₂ θ + M h² / 2
    have l₂ := le_of_deriv_nonpos (f := fun t => -(D₂ θ - D₂ t) + (θ - t) * p₂ θ +
        M / 2 * (θ - t) ^ 2) (f' := fun t => p₂ t - p₂ θ - M * (θ - t)) hxy
      (fun t ht => by
        have := ((((hD₂ t (hS ht)).const_sub (D₂ θ)).neg.add
          (((hasDerivAt_id t).const_sub θ).mul_const (p₂ θ))).add
          ((((hasDerivAt_id t).const_sub θ).pow 2).const_mul (M / 2)))
        refine this.congr_deriv ?_
        simp only [id]; ring)
      (fun t ht => by
        have := hL₂ t (hS ht) θ hθ
        rw [abs_of_nonpos (sub_nonpos.2 ht.2)] at this
        have := (le_abs_self (p₂ t - p₂ θ)).trans this
        linarith)
    have e : θ - (θ - h) = h := by ring
    simp only [sub_self, zero_mul, neg_zero, e] at l₁ l₂
    have c₁ := hclose θ hθ
    have c₂ := hclose (θ - h) hx
    rw [abs_le] at c₁ c₂
    linarith

/-- **The Landau squeeze.** Two travel-time curves `D₁, D₂` on `(0, π)` with antitone,
`M`-Lipschitz slopes `p₁, p₂` that stay within `δ` of each other, with `16 δ < M π²`, have
slopes within `2 √(M δ)` of each other on all of `(0, π)`. -/
theorem abs_slope_sub_le_landau {D₁ D₂ p₁ p₂ : ℝ → ℝ} {M δ : ℝ} (hM : 0 < M) (hδ : 0 < δ)
    (hsmall : 16 * δ < M * π ^ 2)
    (hD₁ : ∀ t ∈ Ioo 0 π, HasDerivAt D₁ (p₁ t) t) (hD₂ : ∀ t ∈ Ioo 0 π, HasDerivAt D₂ (p₂ t) t)
    (ha₁ : AntitoneOn p₁ (Ioo 0 π)) (ha₂ : AntitoneOn p₂ (Ioo 0 π))
    (hL₁ : ∀ x ∈ Ioo 0 π, ∀ y ∈ Ioo 0 π, |p₁ x - p₁ y| ≤ M * |x - y|)
    (hL₂ : ∀ x ∈ Ioo 0 π, ∀ y ∈ Ioo 0 π, |p₂ x - p₂ y| ≤ M * |x - y|)
    (hclose : ∀ t ∈ Ioo 0 π, |D₁ t - D₂ t| ≤ δ) :
    ∀ θ ∈ Ioo 0 π, |p₁ θ - p₂ θ| ≤ 2 * √(M * δ) := by
  intro θ hθ
  rw [abs_le]
  refine ⟨?_, landau_one_side hM hδ hsmall hD₁ hD₂ ha₁ ha₂ hL₁ hL₂ hclose hθ⟩
  have := landau_one_side hM hδ hsmall hD₂ hD₁ ha₂ ha₁ hL₂ hL₁
    (fun t ht => by rw [abs_sub_comm]; exact hclose t ht) hθ
  linarith

end MathlibExt.Analysis.Scattering.HerglotzWiechertStability
