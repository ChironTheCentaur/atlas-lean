/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData

/-! # Uniqueness from the time ray integrals (Benndorf, Herglotz)

The radial ray integrals of `HerglotzWaveguideRayData`, with the delay time
`delayTime n R p = 2 ∫ √(ρ² - p²) / r dr` over `turn n R p < r < R`.

* `delay_tonelli`: under Herglotz's condition, `delayTime(p) / p = ∫_p^{ρ(R)} T(q) / q² dq`
  (as lower integrals, by Tonelli; no differentiability of `n`).
* `rayTime_eq_delay_add`: `T(p) = delayTime(p) + p ΔΘ(p)` wherever the time integral is finite,
  which is almost every `p`.
* `rayTime_determines_index`: so under Herglotz's condition the time data, with `ρ(R)`, determine
  `n` on `[0, R]`; `herglotz_condition_needed_for_rayTime`: the condition cannot be dropped.
* `delayTime_eq_integral_rayAngle`: `delayTime(p) = ∫_p^{ρ(R)} ΔΘ(q) dq` (Tonelli again).
* `benndorf_law`: Benndorf's law `dT = p dΔΘ` in difference form, when `ΔΘ` decreases in `p`
  (no triplication): `p₂ (ΔΘ₂ - ΔΘ₁) ≤ T₂ - T₁ ≤ p₁ (ΔΘ₂ - ΔΘ₁)` for `p₂ < p₁`.
* `tendsto_rayTime_div_rayAngle`: `T(p) / ΔΘ(p) → ρ(R)` as `p → ρ(R)⁻`: the boundary value
  `ρ(R) = R n(R)` is the grazing limit of the data.

Not covered: Benndorf's law through the inverse function `p(ΔΘ)` (it needs `ΔΘ` continuous, for
example `n` of class `C¹`), and uniqueness from the time-versus-angle curve alone.

Classical (Benndorf 1905–1906, Herglotz 1907). The delay time and the `τ`–`p` route are those of
Gerver–Markushevich (Geophys. J. R. astr. Soc. 11 (1966) 165–173) and Bessonova, Fishman, Ryaboy
and Sitnikova, "The tau method for inversion of travel times — I" (Geophys. J. R. astr. Soc. 36
(1974) 377–398). These are statements about the ray INTEGRALS: nothing
here derives them from the geodesics of `n(r)² |dx|²` in 3D. -/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime

open MeasureTheory Set Real Filter Topology
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
open scoped ENNReal

/-- The delay-time (intercept-time) ray integral `τ(p)` (the `τ` of the tau method:
Gerver–Markushevich 1966; Bessonova et al. 1974). -/
def delayTime (n : ℝ → ℝ) (R p : ℝ) : ℝ :=
  2 * ∫ r in Ioo (turn n R p) R, √(rho n r ^ 2 - p ^ 2) / r

/-! ## The kernel `1 / (q² √(u² - q²))` -/

/-- An antiderivative of `1 / (q² √(u² - q²))`. -/
def tkF (u q : ℝ) : ℝ := -(√(u ^ 2 - q ^ 2) / (u ^ 2 * q))

theorem tkF_hasDerivAt {u q : ℝ} (hq : q ∈ Ioo 0 u) :
    HasDerivAt (tkF u) (1 / (q ^ 2 * √(u ^ 2 - q ^ 2))) q := by
  obtain ⟨hq0, hqu⟩ := hq
  have hb : 0 < u ^ 2 - q ^ 2 := by nlinarith
  have hu : 0 < u := hq0.trans hqu
  have hs : HasDerivAt (fun x => √(u ^ 2 - x ^ 2)) (-(2 * q) / (2 * √(u ^ 2 - q ^ 2))) q := by
    have := ((hasDerivAt_pow 2 q).const_sub (u ^ 2)).sqrt hb.ne'
    convert this using 1; push_cast; ring
  have hd : HasDerivAt (fun x => u ^ 2 * x) (u ^ 2) q := by
    simpa using (hasDerivAt_id' q).const_mul (u ^ 2)
  have h := (hs.div hd (by positivity)).neg
  have hfun : tkF u = fun x => -(√(u ^ 2 - x ^ 2) / (u ^ 2 * x)) := rfl
  rw [hfun]
  convert h using 1
  have hsq := sq_sqrt hb.le
  have hpos : 0 < √(u ^ 2 - q ^ 2) := sqrt_pos.2 hb
  field_simp
  linear_combination -hsq

theorem tkF_continuousOn {u p : ℝ} (hp : 0 < p) : ContinuousOn (tkF u) (Icc p u) := by
  have hfun : tkF u = fun x => -(√(u ^ 2 - x ^ 2) / (u ^ 2 * x)) := rfl
  rw [hfun]
  refine (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_).neg
  have hx0 : 0 < x := hp.trans_le hx.1
  have hu : 0 < u := hx0.trans_le hx.2
  positivity

theorem tk_nonneg {u q : ℝ} (hq : q ∈ Ioo 0 u) : 0 ≤ 1 / (q ^ 2 * √(u ^ 2 - q ^ 2)) := by
  have := hq.1; positivity

theorem tk_integrableOn {u p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun q => 1 / (q ^ 2 * √(u ^ 2 - q ^ 2))) (Ioc p u) :=
  intervalIntegral.integrableOn_deriv_of_nonneg (tkF_continuousOn hp)
    (fun _ hq => tkF_hasDerivAt ⟨hp.trans hq.1, hq.2⟩) (fun _ hq => tk_nonneg ⟨hp.trans hq.1, hq.2⟩)

theorem tk_lintegral {u p : ℝ} (hp : 0 < p) (hpu : p < u) :
    ∫⁻ q in Ioo p u, ENNReal.ofReal (1 / (q ^ 2 * √(u ^ 2 - q ^ 2))) =
      ENNReal.ofReal (√(u ^ 2 - p ^ 2) / (u ^ 2 * p)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal ((tk_integrableOn hp).mono_set Ioo_subset_Ioc_self)
    ((ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun q hq => tk_nonneg ⟨hp.trans hq.1, hq.2⟩)),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpu.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpu.le (tkF_continuousOn hp)
      (fun _ hq => tkF_hasDerivAt ⟨hp.trans hq.1, hq.2⟩)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpu.le).2 (tk_integrableOn hp))]
  simp [tkF]

/-! ## Facts on the ray domain -/

theorem mem_ray_domain {n : ℝ → ℝ} {R q r : ℝ} (hR : 0 ≤ R) (hn : ContinuousOn n (Icc 0 R))
    (hm : StrictMonoOn (rho n) (Icc 0 R)) (hq : 0 ≤ q) (hr : r ∈ Ioo (turn n R q) R) :
    0 < r ∧ r ∈ Icc 0 R ∧ q < rhoE n R r := by
  have hr0 : 0 < r := (turn_nonneg hR hq).trans_lt hr.1
  have hrI : r ∈ Icc 0 R := ⟨hr0.le, hr.2.le⟩
  exact ⟨hr0, hrI, by rw [rhoE_eq hrI]; exact (turn_lt_iff hR hn hm hq hrI).1 hr.1⟩

/-- A ray integral written with `rho` equals the same integral written with `rhoE`. -/
theorem setIntegral_rhoE {n : ℝ → ℝ} {R q : ℝ} (hR : 0 ≤ R) (hq : 0 ≤ q) (g : ℝ → ℝ → ℝ) :
    ∫ r in Ioo (turn n R q) R, g r (rho n r) = ∫ r in Ioo (turn n R q) R, g r (rhoE n R r) := by
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have hr0 : 0 < r := (turn_nonneg hR hq).trans_lt hr.1
  rw [rhoE_eq ⟨hr0.le, hr.2.le⟩]

/-- The time integral as a lower integral. -/
def timeL (n : ℝ → ℝ) (R q : ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Ioo (turn n R q) R,
    ENNReal.ofReal (2 * rhoE n R r ^ 2 / (r * √(rhoE n R r ^ 2 - q ^ 2)))

theorem rayTime_eq_toReal {n : ℝ → ℝ} {R q : ℝ} (hR : 0 ≤ R) (hn : ContinuousOn n (Icc 0 R))
    (hq : 0 ≤ q) : rayTime n R q = (timeL n R q).toReal := by
  have hc := rhoE_continuous hR hn
  have hmeas : Measurable fun r => 2 * rhoE n R r ^ 2 / (r * √(rhoE n R r ^ 2 - q ^ 2)) := by
    have := hc.measurable; fun_prop
  rw [rayTime, setIntegral_rhoE hR hq (fun r x => x ^ 2 / (r * √(x ^ 2 - q ^ 2))),
    ← integral_const_mul]
  simp_rw [← mul_div_assoc]
  rw [integral_eq_lintegral_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun r hr => by
      have := (turn_nonneg hR hq).trans_lt hr.1; positivity)) hmeas.aestronglyMeasurable, timeL]

/-! ## The delay-time identity by Tonelli -/

/-- The double integrand of the delay-time identity. -/
def dtK (n : ℝ → ℝ) (R : ℝ) (q : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / q.1 ^ 2 * (2 * rhoE n R q.2 ^ 2 / (q.2 * √(rhoE n R q.2 ^ 2 - q.1 ^ 2))))

/-- **The delay-time identity.** Under Herglotz's condition, for `0 < p < ρ(R)`,
`delayTime(p) / p = ∫_p^{ρ(R)} T(q) / q² dq`, with `T` as the lower integral `timeL`. The
integrand is presented as a measurable `L`. -/
theorem delay_tonelli {n : ℝ → ℝ} {R p : ℝ} (hR : 0 < R) (hn : ContinuousOn n (Icc 0 R))
    (hm : StrictMonoOn (rho n) (Icc 0 R)) (hp : p ∈ Ioo 0 (rho n R)) :
    ∃ L : ℝ → ℝ≥0∞, Measurable L ∧
      (∀ q ∈ Ioo p (rho n R), L q = ENNReal.ofReal (1 / q ^ 2) * timeL n R q) ∧
      ∫⁻ q in Ioo p (rho n R), L q = ENNReal.ofReal (delayTime n R p / p) := by
  obtain ⟨hp0, hpP⟩ := hp
  have hRmem : R ∈ Icc 0 R := ⟨hR.le, le_rfl⟩
  have hc := rhoE_continuous hR.le hn
  obtain ⟨P, hP⟩ : ∃ P, P = rho n R := ⟨_, rfl⟩
  rw [← hP] at hpP ⊢
  have hER : rhoE n R R = P := by rw [rhoE_eq hRmem, hP]
  set F : ℝ × ℝ → ℝ≥0∞ := (hwRegion n R p).indicator (dtK n R) with hF
  have hKm : Measurable (dtK n R) := by
    have := hc.measurable
    unfold dtK
    apply ENNReal.measurable_ofReal.comp
    fun_prop
  have hFm : Measurable F := hKm.indicator (hwRegion_measurable p hc)
  set L : ℝ → ℝ≥0∞ := fun q => ∫⁻ r, F (q, r) with hL
  have hLm : Measurable L := hFm.lintegral_prod_right'
  refine ⟨L, hLm, ?_, ?_⟩
  · -- the slice at `q`
    intro q hq
    have hq0 : 0 < q := hp0.trans hq.1
    have hturn : ∀ r, r ∈ Ioo (turn n R q) R ↔ (q, r) ∈ hwRegion n R p := by
      intro r
      rw [mem_hwRegion, hER]
      constructor
      · intro hr
        obtain ⟨hr0, -, h5⟩ := mem_ray_domain hR.le hn hm hq0.le hr
        exact ⟨hq.1, hq.2, hr0, hr.2, h5⟩
      · rintro ⟨-, -, h3, h4, h5⟩
        have hrI : r ∈ Icc 0 R := ⟨h3.le, h4.le⟩
        rw [rhoE_eq hrI] at h5
        exact ⟨(turn_lt_iff hR.le hn hm hq0.le hrI).2 h5, h4⟩
    rw [hL, timeL, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun r => ?_
    by_cases hr : r ∈ Ioo (turn n R q) R
    · rw [hF, Set.indicator_of_mem ((hturn r).1 hr), Set.indicator_of_mem hr, dtK,
        ENNReal.ofReal_mul (by positivity)]
    · rw [hF, Set.indicator_of_notMem (fun h => hr ((hturn r).2 h)), Set.indicator_of_notMem hr]
  -- the slice at `r`
  have hslice_r : ∀ r, (∫⁻ q, F (q, r)) = (Ioo (turn n R p) R).indicator
      (fun r => ENNReal.ofReal (2 * √(rhoE n R r ^ 2 - p ^ 2) / (r * p))) r := by
    intro r
    by_cases hr : r ∈ Ioo (turn n R p) R
    · obtain ⟨hr0, hrI, hpr⟩ := mem_ray_domain hR.le hn hm hp0.le hr
      rw [rhoE_eq hrI] at hpr
      have hu0 : 0 < rho n r := hp0.trans hpr
      rw [Set.indicator_of_mem hr]
      have hset : ∀ q, F (q, r) = (Ioo p (rho n r)).indicator
          (fun q => ENNReal.ofReal (1 / (q ^ 2 * √(rho n r ^ 2 - q ^ 2))) *
            ENNReal.ofReal (2 * rho n r ^ 2 / r)) q := by
        intro q
        by_cases hq : q ∈ Ioo p (rho n r)
        · have hq0 : 0 < q := hp0.trans hq.1
          have hmem : (q, r) ∈ hwRegion n R p := by
            refine mem_hwRegion.2 ⟨hq.1, ?_, hr0, hr.2, ?_⟩
            · rw [hER, hP]; exact hq.2.trans (hm hrI hRmem hr.2)
            · rw [rhoE_eq hrI]; exact hq.2
          rw [hF, Set.indicator_of_mem hmem, Set.indicator_of_mem hq, dtK, rhoE_eq hrI,
            ← ENNReal.ofReal_mul (tk_nonneg ⟨hq0, hq.2⟩)]
          congr 1
          have hb : 0 < √(rho n r ^ 2 - q ^ 2) := sqrt_pos.2 (by nlinarith [hq.2])
          field_simp
        · rw [Set.indicator_of_notMem hq, hF, Set.indicator_of_notMem]
          intro hmem
          obtain ⟨h1, -, -, -, h5⟩ := mem_hwRegion.1 hmem
          rw [rhoE_eq hrI] at h5
          exact hq ⟨h1, h5⟩
      simp_rw [hset]
      rw [lintegral_indicator measurableSet_Ioo, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
        tk_lintegral hp0 hpr, ← ENNReal.ofReal_mul (by positivity), rhoE_eq hrI]
      congr 1
      field_simp
    · rw [Set.indicator_of_notMem hr]
      refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun q => ?_)
      change (hwRegion n R p).indicator (dtK n R) (q, r) = 0
      rw [Set.indicator_of_notMem]
      intro hmem
      obtain ⟨h1, -, h3, h4, h5⟩ := mem_hwRegion.1 hmem
      have hrI : r ∈ Icc 0 R := ⟨h3.le, h4.le⟩
      rw [rhoE_eq hrI] at h5
      exact hr ⟨(turn_lt_iff hR.le hn hm hp0.le hrI).2 (h1.trans h5), h4⟩
  -- support and total
  have hLsupp : Function.support L ⊆ Ioo p P := by
    intro q hq
    by_contra hqI
    apply hq
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun r => ?_)
    change (hwRegion n R p).indicator (dtK n R) (q, r) = 0
    rw [Set.indicator_of_notMem]
    intro hmem
    obtain ⟨h1, h2, -, -, -⟩ := mem_hwRegion.1 hmem
    exact hqI ⟨h1, hER ▸ h2⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hn
  have hgm : Measurable fun r => 2 * √(rhoE n R r ^ 2 - p ^ 2) / (r * p) := by
    have := hc.measurable; fun_prop
  have hint : IntegrableOn (fun r => 2 * √(rhoE n R r ^ 2 - p ^ 2) / (r * p))
      (Ioo (turn n R p) R) := by
    refine Measure.integrableOn_of_bounded (M := 2 * C / p) (by simp)
      hgm.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioo).2
        (Eventually.of_forall fun r hr => ?_))
    obtain ⟨hr0, hrI, -⟩ := mem_ray_domain hR.le hn hm hp0.le hr
    have h1 : √(rhoE n R r ^ 2 - p ^ 2) ≤ r * C := by
      calc √(rhoE n R r ^ 2 - p ^ 2) ≤ √(rhoE n R r ^ 2) := sqrt_le_sqrt (by nlinarith)
        _ = |rhoE n R r| := sqrt_sq_eq_abs _
        _ = r * ‖n r‖ := by rw [rhoE_eq hrI, rho, abs_mul, abs_of_pos hr0, Real.norm_eq_abs]
        _ ≤ r * C := mul_le_mul_of_nonneg_left (hC r hrI) hr0.le
    rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    have e : 2 * C / p * (r * p) = 2 * (r * C) := by field_simp
    rw [e]; linarith
  rw [setLIntegral_eq_of_support_subset hLsupp, hL,
    lintegral_lintegral_swap (f := fun q r => F (q, r))
      (show AEMeasurable (Function.uncurry fun q r => F (q, r)) _ from hFm.aemeasurable)]
  simp_rw [hslice_r]
  rw [lintegral_indicator measurableSet_Ioo, ← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun r hr => by
      have := (mem_ray_domain hR.le hn hm hp0.le hr).1; positivity)),
    delayTime, setIntegral_rhoE hR.le hp0.le (fun r x => √(x ^ 2 - p ^ 2) / r)]
  congr 1
  rw [mul_div_assoc, ← integral_div, ← integral_const_mul]
  congr 1; ext r; ring

/-! ## The time integral splits into delay time and angle -/

theorem rayTime_eq_delay_add {n : ℝ → ℝ} {R q : ℝ} (hR : 0 ≤ R) (hn : ContinuousOn n (Icc 0 R))
    (hm : StrictMonoOn (rho n) (Icc 0 R)) (hq : 0 < q) (hfin : timeL n R q ≠ ⊤) :
    rayTime n R q = delayTime n R q + q * rayAngle n R q := by
  have hc := rhoE_continuous hR hn
  have hcm := hc.measurable
  set S := Ioo (turn n R q) R with hS
  set gT : ℝ → ℝ := fun r => 2 * rhoE n R r ^ 2 / (r * √(rhoE n R r ^ 2 - q ^ 2)) with hgT
  set gD : ℝ → ℝ := fun r => √(rhoE n R r ^ 2 - q ^ 2) / r with hgD
  set gA : ℝ → ℝ := fun r => 1 / (r * √(rhoE n R r ^ 2 - q ^ 2)) with hgA
  have hTm : Measurable gT := by fun_prop
  have hDm : Measurable gD := by fun_prop
  have hAm : Measurable gA := by fun_prop
  have hdom : ∀ r ∈ S, 0 < r ∧ 0 < √(rhoE n R r ^ 2 - q ^ 2) ∧
      √(rhoE n R r ^ 2 - q ^ 2) ^ 2 = rhoE n R r ^ 2 - q ^ 2 := by
    intro r hr
    obtain ⟨hr0, -, hqr⟩ := mem_ray_domain hR hn hm hq.le hr
    have ha : 0 < rhoE n R r ^ 2 - q ^ 2 := by nlinarith
    exact ⟨hr0, sqrt_pos.2 ha, sq_sqrt ha.le⟩
  have hTnn : ∀ r ∈ S, 0 ≤ gT r := fun r hr => by
    obtain ⟨hr0, hb, -⟩ := hdom r hr; simp only [hgT]; positivity
  have hTi : IntegrableOn gT S := by
    refine ⟨hTm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall hTnn))).2 ?_⟩
    exact lt_top_iff_ne_top.2 hfin
  have hsplit : ∀ r ∈ S, gT r = 2 * gD r + 2 * q ^ 2 * gA r := by
    intro r hr
    obtain ⟨hr0, hb, hsq⟩ := hdom r hr
    simp only [hgT, hgD, hgA]
    field_simp
    linear_combination -hsq
  have hDi : IntegrableOn gD S := by
    refine Integrable.mono' (hTi.div_const 2) hDm.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun r hr => ?_))
    obtain ⟨hr0, hb, -⟩ := hdom r hr
    have hA0 : 0 ≤ gA r := by simp only [hgA]; positivity
    rw [Real.norm_of_nonneg (by simp only [hgD]; positivity), hsplit r hr]
    nlinarith
  have hAi : IntegrableOn gA S := by
    refine Integrable.mono' (hTi.div_const (2 * q ^ 2)) hAm.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun r hr => ?_))
    obtain ⟨hr0, hb, -⟩ := hdom r hr
    have hD0 : 0 ≤ gD r := by simp only [hgD]; positivity
    rw [Real.norm_of_nonneg (by simp only [hgA]; positivity), hsplit r hr,
      le_div_iff₀ (by positivity)]
    nlinarith
  have eT : rayTime n R q = ∫ r in S, gT r := by
    rw [rayTime, setIntegral_rhoE hR hq.le (fun r x => x ^ 2 / (r * √(x ^ 2 - q ^ 2))),
      ← integral_const_mul]
    simp_rw [← mul_div_assoc]
    rfl
  have eD : delayTime n R q = 2 * ∫ r in S, gD r := by
    rw [delayTime, setIntegral_rhoE hR hq.le (fun r x => √(x ^ 2 - q ^ 2) / r)]
  have eA : rayAngle n R q = 2 * q * ∫ r in S, gA r := by
    rw [rayAngle, setIntegral_rhoE hR hq.le (fun r x => 1 / (r * √(x ^ 2 - q ^ 2)))]
  rw [eT, eD, eA, setIntegral_congr_fun measurableSet_Ioo hsplit,
    integral_add (hDi.const_mul 2) (hAi.const_mul _), integral_const_mul, integral_const_mul]
  ring

/-! ## Uniqueness from the time data -/

/-- `rayAngle_determines_index` with the angle data equal only almost everywhere above each
`ρ(r₀)`. -/
theorem rayAngle_determines_index_ae {n₁ n₂ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hn₁ : ContinuousOn n₁ (Icc 0 R)) (hn₂ : ContinuousOn n₂ (Icc 0 R))
    (hm₁ : StrictMonoOn (rho n₁) (Icc 0 R)) (hm₂ : StrictMonoOn (rho n₂) (Icc 0 R))
    (hRR : rho n₁ R = rho n₂ R)
    (hdata : ∀ s ∈ Ioo 0 (rho n₁ R),
      ∀ᵐ p ∂(volume.restrict (Ioo s (rho n₁ R))), rayAngle n₁ R p = rayAngle n₂ R p) :
    EqOn n₁ n₂ (Icc 0 R) := by
  have hRmem : R ∈ Icc 0 R := ⟨hR.le, le_rfl⟩
  have hIoo : EqOn n₁ n₂ (Ioc 0 R) := by
    intro r hr
    rcases eq_or_lt_of_le hr.2 with hrR | hrR
    · subst hrR
      have := hRR; unfold rho at this
      exact mul_left_cancel₀ hr.1.ne' this
    have hrI : r ∈ Icc 0 R := ⟨hr.1.le, hr.2⟩
    have hs0 : 0 < rho n₁ r := by
      have := hm₁ ⟨le_rfl, hR.le⟩ hrI hr.1; rwa [rho_zero] at this
    have hsP : rho n₁ r < rho n₁ R := hm₁ hrI hRmem hrR
    obtain ⟨r₂, hr₂I, hr₂⟩ : ∃ r₂ ∈ Icc 0 R, rho n₂ r₂ = rho n₁ r := by
      have hρ₂ : ContinuousOn (rho n₂) (Icc 0 R) := continuousOn_id.mul hn₂
      have := intermediate_value_Icc hR.le hρ₂
      rw [rho_zero] at this
      exact this ⟨hs0.le, hRR ▸ hsP.le⟩
    have hr₂0 : 0 < r₂ := by
      rcases eq_or_lt_of_le hr₂I.1 with h | h
      · rw [← h, rho_zero] at hr₂; exact absurd hr₂.symm hs0.ne'
      · exact h
    have hr₂R : r₂ < R := by
      rcases eq_or_lt_of_le hr₂I.2 with h | h
      · rw [h, ← hRR] at hr₂; exact absurd hr₂ hsP.ne'
      · exact h
    have e₁ := herglotz_wiechert_inversion hn₁ hm₁ ⟨hr.1, hrR⟩
    have e₂ := herglotz_wiechert_inversion hn₂ hm₂ ⟨hr₂0, hr₂R⟩
    rw [hr₂, ← hRR] at e₂
    have hint : ∫ p in Ioo (rho n₁ r) (rho n₁ R), rayAngle n₁ R p / √(p ^ 2 - rho n₁ r ^ 2) =
        ∫ p in Ioo (rho n₁ r) (rho n₁ R), rayAngle n₂ R p / √(p ^ 2 - rho n₁ r ^ 2) :=
      setIntegral_congr_ae measurableSet_Ioo
        (((ae_restrict_iff' measurableSet_Ioo).1 (hdata _ ⟨hs0, hsP⟩)).mono fun p hp hpI => by
          rw [hp hpI])
    have hlog : Real.log (R / r) = Real.log (R / r₂) := by rw [e₁, e₂, hint]
    have hdiv : R / r = R / r₂ :=
      Real.log_injOn_pos (div_pos hR hr.1) (div_pos hR hr₂0) hlog
    have hrr : r = r₂ := by
      rw [div_eq_div_iff hr.1.ne' hr₂0.ne'] at hdiv
      exact (mul_left_cancel₀ hR.ne' hdiv).symm
    rw [← hrr] at hr₂
    unfold rho at hr₂
    exact (mul_left_cancel₀ hr.1.ne' hr₂).symm
  refine hIoo.of_subset_closure hn₁ hn₂ Ioc_subset_Icc_self ?_
  rw [closure_Ioc hR.ne]

theorem delayTime_nonneg {n : ℝ → ℝ} {R p : ℝ} (hR : 0 ≤ R) (hp : 0 ≤ p) :
    0 ≤ delayTime n R p :=
  mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ioo fun _ hr =>
    div_nonneg (sqrt_nonneg _) ((turn_nonneg hR hp).trans hr.1.le))

/-- The time integral is finite at almost every `q` above any `p > 0`. -/
theorem timeL_ae_ne_top {n : ℝ → ℝ} {R p : ℝ} (hR : 0 < R) (hn : ContinuousOn n (Icc 0 R))
    (hm : StrictMonoOn (rho n) (Icc 0 R)) (hp : p ∈ Ioo 0 (rho n R)) :
    ∀ᵐ q ∂(volume.restrict (Ioo p (rho n R))), timeL n R q ≠ ⊤ := by
  obtain ⟨L, hLm, hLeq, hLint⟩ := delay_tonelli hR hn hm hp
  have hfin : ∫⁻ q in Ioo p (rho n R), L q ≠ ⊤ := by rw [hLint]; exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' hLm.aemeasurable.restrict hfin, ae_restrict_mem measurableSet_Ioo]
    with q hq hqI
  intro htop
  have hq0 : 0 < q := hp.1.trans hqI.1
  rw [hLeq q hqI, htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne'] at hq
  exact lt_irrefl _ hq

/-- The time data determine the delay time (through `delay_tonelli`). -/
theorem delayTime_eq_of_rayTime {n₁ n₂ : ℝ → ℝ} {R p : ℝ} (hR : 0 < R)
    (hn₁ : ContinuousOn n₁ (Icc 0 R)) (hn₂ : ContinuousOn n₂ (Icc 0 R))
    (hm₁ : StrictMonoOn (rho n₁) (Icc 0 R)) (hm₂ : StrictMonoOn (rho n₂) (Icc 0 R))
    (hRR : rho n₁ R = rho n₂ R)
    (hdata : ∀ q ∈ Ioo 0 (rho n₁ R), rayTime n₁ R q = rayTime n₂ R q)
    (hp : p ∈ Ioo 0 (rho n₁ R)) : delayTime n₁ R p = delayTime n₂ R p := by
  have hp₂ : p ∈ Ioo 0 (rho n₂ R) := ⟨hp.1, hRR ▸ hp.2⟩
  obtain ⟨L₁, -, hL₁, hI₁⟩ := delay_tonelli hR hn₁ hm₁ hp
  obtain ⟨L₂, -, hL₂, hI₂⟩ := delay_tonelli hR hn₂ hm₂ hp₂
  have hf₁ := timeL_ae_ne_top hR hn₁ hm₁ hp
  have hf₂ := timeL_ae_ne_top hR hn₂ hm₂ hp₂
  rw [← hRR] at hL₂ hI₂ hf₂
  have heq : ∫⁻ q in Ioo p (rho n₁ R), L₁ q = ∫⁻ q in Ioo p (rho n₁ R), L₂ q := by
    refine lintegral_congr_ae ?_
    filter_upwards [hf₁, hf₂, ae_restrict_mem measurableSet_Ioo] with q h₁ h₂ hq
    have hq0 : 0 < q := hp.1.trans hq.1
    rw [hL₁ q hq, hL₂ q hq, ← ENNReal.ofReal_toReal h₁, ← ENNReal.ofReal_toReal h₂,
      ← rayTime_eq_toReal hR.le hn₁ hq0.le, ← rayTime_eq_toReal hR.le hn₂ hq0.le,
      hdata q ⟨hq0, hq.2⟩]
  rw [hI₁, hI₂] at heq
  have h := (ENNReal.ofReal_eq_ofReal_iff (div_nonneg (delayTime_nonneg hR.le hp.1.le) hp.1.le)
    (div_nonneg (delayTime_nonneg hR.le hp.1.le) hp.1.le)).1 heq
  exact (div_left_inj₀ hp.1.ne').1 h

/-- **Uniqueness from the times.** Under Herglotz's condition the time data, with the boundary
value `ρ(R)`, determine the index `n` on `[0, R]`. -/
theorem rayTime_determines_index {n₁ n₂ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hn₁ : ContinuousOn n₁ (Icc 0 R)) (hn₂ : ContinuousOn n₂ (Icc 0 R))
    (hm₁ : StrictMonoOn (rho n₁) (Icc 0 R)) (hm₂ : StrictMonoOn (rho n₂) (Icc 0 R))
    (hRR : rho n₁ R = rho n₂ R)
    (hdata : ∀ p ∈ Ioo 0 (rho n₁ R), rayTime n₁ R p = rayTime n₂ R p) :
    EqOn n₁ n₂ (Icc 0 R) := by
  refine rayAngle_determines_index_ae hR hn₁ hn₂ hm₁ hm₂ hRR fun s hs => ?_
  have hs₂ : s ∈ Ioo 0 (rho n₂ R) := ⟨hs.1, hRR ▸ hs.2⟩
  have hf₂ := timeL_ae_ne_top hR hn₂ hm₂ hs₂
  rw [← hRR] at hf₂
  filter_upwards [timeL_ae_ne_top hR hn₁ hm₁ hs, hf₂, ae_restrict_mem measurableSet_Ioo]
    with q h₁ h₂ hq
  have hq0 : 0 < q := hs.1.trans hq.1
  have hqI : q ∈ Ioo 0 (rho n₁ R) := ⟨hq0, hq.2⟩
  have e₁ := rayTime_eq_delay_add hR.le hn₁ hm₁ hq0 h₁
  have e₂ := rayTime_eq_delay_add hR.le hn₂ hm₂ hq0 h₂
  rw [hdata q hqI, e₂, delayTime_eq_of_rayTime hR hn₁ hn₂ hm₁ hm₂ hRR hdata hqI] at e₁
  exact (mul_left_cancel₀ hq0.ne' (add_left_cancel e₁)).symm

/-- Herglotz's condition cannot be dropped from `rayTime_determines_index` (the waveguide of
`waveguide_blind_zone`). -/
theorem herglotz_condition_needed_for_rayTime :
    ¬ ∀ n₁ n₂ : ℝ → ℝ, ContinuousOn n₁ (Icc 0 3) → ContinuousOn n₂ (Icc 0 3) →
      rho n₁ 3 = rho n₂ 3 → (∀ p ∈ Ioo 0 (rho n₁ 3), rayTime n₁ 3 p = rayTime n₂ 3 p) →
      EqOn n₁ n₂ (Icc 0 3) := by
  intro h
  obtain ⟨c₁, c₂, -, -, hne, hR, hdata⟩ := waveguide_blind_zone
  exact hne (h _ _ c₁.continuousOn c₂.continuousOn hR (fun p _ => (hdata p).2)
    ⟨(exp_pos _).le, (exp_le_exp.2 (by norm_num : (1 : ℝ) / 4 ≤ 1)).trans e_lt_three.le⟩)

/-! ## Benndorf's law and the boundary speed -/

/-- An antiderivative of `2q / √(u² - q²)`. -/
def akF (u q : ℝ) : ℝ := -(2 * √(u ^ 2 - q ^ 2))

theorem akF_hasDerivAt {u q : ℝ} (hq : q ∈ Ioo 0 u) :
    HasDerivAt (akF u) (2 * q / √(u ^ 2 - q ^ 2)) q := by
  obtain ⟨hq0, hqu⟩ := hq
  have hb : 0 < u ^ 2 - q ^ 2 := by nlinarith
  have := (((hasDerivAt_pow 2 q).const_sub (u ^ 2)).sqrt hb.ne').const_mul 2 |>.neg
  have hfun : akF u = fun x => -(2 * √(u ^ 2 - x ^ 2)) := rfl
  rw [hfun]
  convert this using 1
  have hpos : 0 < √(u ^ 2 - q ^ 2) := sqrt_pos.2 hb
  push_cast
  field_simp

theorem ak_nonneg {u q : ℝ} (hq : q ∈ Ioo 0 u) : 0 ≤ 2 * q / √(u ^ 2 - q ^ 2) := by
  have := hq.1; positivity

theorem ak_lintegral {u p : ℝ} (hp : 0 < p) (hpu : p < u) :
    ∫⁻ q in Ioo p u, ENNReal.ofReal (2 * q / √(u ^ 2 - q ^ 2)) =
      ENNReal.ofReal (2 * √(u ^ 2 - p ^ 2)) := by
  have hcont : ContinuousOn (akF u) (Icc p u) := by unfold akF; fun_prop
  have hint : IntegrableOn (fun q => 2 * q / √(u ^ 2 - q ^ 2)) (Ioc p u) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hcont
      (fun _ hq => akF_hasDerivAt ⟨hp.trans hq.1, hq.2⟩)
      (fun _ hq => ak_nonneg ⟨hp.trans hq.1, hq.2⟩)
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.mono_set Ioo_subset_Ioc_self)
    ((ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun q hq => ak_nonneg ⟨hp.trans hq.1, hq.2⟩)),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpu.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpu.le hcont
      (fun _ hq => akF_hasDerivAt ⟨hp.trans hq.1, hq.2⟩)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpu.le).2 hint)]
  simp [akF]

/-- The angle integral as a lower integral. -/
def angleL (n : ℝ → ℝ) (R q : ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Ioo (turn n R q) R, ENNReal.ofReal (2 * q / (r * √(rhoE n R r ^ 2 - q ^ 2)))

theorem rayAngle_eq_toReal {n : ℝ → ℝ} {R q : ℝ} (hR : 0 ≤ R) (hn : ContinuousOn n (Icc 0 R))
    (hq : 0 ≤ q) : rayAngle n R q = (angleL n R q).toReal := by
  have hc := rhoE_continuous hR hn
  have hmeas : Measurable fun r => 2 * q / (r * √(rhoE n R r ^ 2 - q ^ 2)) := by
    have := hc.measurable; fun_prop
  rw [rayAngle, setIntegral_rhoE hR hq (fun r x => 1 / (r * √(x ^ 2 - q ^ 2))),
    ← integral_const_mul]
  simp_rw [mul_one_div]
  rw [integral_eq_lintegral_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun r hr => by
      have := (turn_nonneg hR hq).trans_lt hr.1; positivity)) hmeas.aestronglyMeasurable, angleL]

/-- The double integrand of the second delay-time identity. -/
def daK (n : ℝ → ℝ) (R : ℝ) (q : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * q.1 / (q.2 * √(rhoE n R q.2 ^ 2 - q.1 ^ 2)))

/-- **The delay time integrates the angle**: `delayTime(p) = ∫_p^{ρ(R)} ΔΘ(q) dq`, and `ΔΘ` is
integrable there (Tonelli, under Herglotz's condition). -/
theorem delayTime_eq_integral_rayAngle {n : ℝ → ℝ} {R p : ℝ} (hR : 0 < R)
    (hn : ContinuousOn n (Icc 0 R)) (hm : StrictMonoOn (rho n) (Icc 0 R))
    (hp : p ∈ Ioo 0 (rho n R)) :
    IntegrableOn (rayAngle n R) (Ioo p (rho n R)) ∧
      delayTime n R p = ∫ q in Ioo p (rho n R), rayAngle n R q := by
  obtain ⟨hp0, hpP⟩ := hp
  have hRmem : R ∈ Icc 0 R := ⟨hR.le, le_rfl⟩
  have hc := rhoE_continuous hR.le hn
  obtain ⟨P, hP⟩ : ∃ P, P = rho n R := ⟨_, rfl⟩
  rw [← hP] at hpP ⊢
  have hER : rhoE n R R = P := by rw [rhoE_eq hRmem, hP]
  set F : ℝ × ℝ → ℝ≥0∞ := (hwRegion n R p).indicator (daK n R) with hF
  have hKm : Measurable (daK n R) := by
    have := hc.measurable
    unfold daK
    apply ENNReal.measurable_ofReal.comp
    fun_prop
  have hFm : Measurable F := hKm.indicator (hwRegion_measurable p hc)
  set L : ℝ → ℝ≥0∞ := fun q => ∫⁻ r, F (q, r) with hL
  have hLm : Measurable L := hFm.lintegral_prod_right'
  -- the slice at `q` is the angle integral
  have hLq : ∀ q ∈ Ioo p P, L q = angleL n R q := by
    intro q hq
    have hq0 : 0 < q := hp0.trans hq.1
    have hturn : ∀ r, r ∈ Ioo (turn n R q) R ↔ (q, r) ∈ hwRegion n R p := by
      intro r
      rw [mem_hwRegion, hER]
      constructor
      · intro hr
        obtain ⟨hr0, -, h5⟩ := mem_ray_domain hR.le hn hm hq0.le hr
        exact ⟨hq.1, hq.2, hr0, hr.2, h5⟩
      · rintro ⟨-, -, h3, h4, h5⟩
        have hrI : r ∈ Icc 0 R := ⟨h3.le, h4.le⟩
        rw [rhoE_eq hrI] at h5
        exact ⟨(turn_lt_iff hR.le hn hm hq0.le hrI).2 h5, h4⟩
    rw [hL, angleL, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun r => ?_
    by_cases hr : r ∈ Ioo (turn n R q) R
    · rw [hF, Set.indicator_of_mem ((hturn r).1 hr), Set.indicator_of_mem hr, daK]
    · rw [hF, Set.indicator_of_notMem (fun h => hr ((hturn r).2 h)), Set.indicator_of_notMem hr]
  -- the slice at `r`
  have hslice_r : ∀ r, (∫⁻ q, F (q, r)) = (Ioo (turn n R p) R).indicator
      (fun r => ENNReal.ofReal (2 * √(rhoE n R r ^ 2 - p ^ 2) / r)) r := by
    intro r
    by_cases hr : r ∈ Ioo (turn n R p) R
    · obtain ⟨hr0, hrI, hpr⟩ := mem_ray_domain hR.le hn hm hp0.le hr
      rw [rhoE_eq hrI] at hpr
      rw [Set.indicator_of_mem hr]
      have hset : ∀ q, F (q, r) = (Ioo p (rho n r)).indicator
          (fun q => ENNReal.ofReal (2 * q / √(rho n r ^ 2 - q ^ 2)) *
            ENNReal.ofReal (1 / r)) q := by
        intro q
        by_cases hq : q ∈ Ioo p (rho n r)
        · have hq0 : 0 < q := hp0.trans hq.1
          have hmem : (q, r) ∈ hwRegion n R p := by
            refine mem_hwRegion.2 ⟨hq.1, ?_, hr0, hr.2, ?_⟩
            · rw [hER, hP]; exact hq.2.trans (hm hrI hRmem hr.2)
            · rw [rhoE_eq hrI]; exact hq.2
          rw [hF, Set.indicator_of_mem hmem, Set.indicator_of_mem hq, daK, rhoE_eq hrI,
            ← ENNReal.ofReal_mul (ak_nonneg ⟨hq0, hq.2⟩)]
          congr 1
          have hb : 0 < √(rho n r ^ 2 - q ^ 2) := sqrt_pos.2 (by nlinarith [hq.2])
          field_simp
        · rw [Set.indicator_of_notMem hq, hF, Set.indicator_of_notMem]
          intro hmem
          obtain ⟨h1, -, -, -, h5⟩ := mem_hwRegion.1 hmem
          rw [rhoE_eq hrI] at h5
          exact hq ⟨h1, h5⟩
      simp_rw [hset]
      rw [lintegral_indicator measurableSet_Ioo, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
        ak_lintegral hp0 hpr, ← ENNReal.ofReal_mul (by positivity), rhoE_eq hrI]
      congr 1
      field_simp
    · rw [Set.indicator_of_notMem hr]
      refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun q => ?_)
      change (hwRegion n R p).indicator (daK n R) (q, r) = 0
      rw [Set.indicator_of_notMem]
      intro hmem
      obtain ⟨h1, -, h3, h4, h5⟩ := mem_hwRegion.1 hmem
      have hrI : r ∈ Icc 0 R := ⟨h3.le, h4.le⟩
      rw [rhoE_eq hrI] at h5
      exact hr ⟨(turn_lt_iff hR.le hn hm hp0.le hrI).2 (h1.trans h5), h4⟩
  have hLsupp : Function.support L ⊆ Ioo p P := by
    intro q hq
    by_contra hqI
    apply hq
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun r => ?_)
    change (hwRegion n R p).indicator (daK n R) (q, r) = 0
    rw [Set.indicator_of_notMem]
    intro hmem
    obtain ⟨h1, h2, -, -, -⟩ := mem_hwRegion.1 hmem
    exact hqI ⟨h1, hER ▸ h2⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hn
  have hgm : Measurable fun r => 2 * √(rhoE n R r ^ 2 - p ^ 2) / r := by
    have := hc.measurable; fun_prop
  have hint : IntegrableOn (fun r => 2 * √(rhoE n R r ^ 2 - p ^ 2) / r)
      (Ioo (turn n R p) R) := by
    refine Measure.integrableOn_of_bounded (M := 2 * C) (by simp)
      hgm.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioo).2
        (Eventually.of_forall fun r hr => ?_))
    obtain ⟨hr0, hrI, -⟩ := mem_ray_domain hR.le hn hm hp0.le hr
    have h1 : √(rhoE n R r ^ 2 - p ^ 2) ≤ r * C := by
      calc √(rhoE n R r ^ 2 - p ^ 2) ≤ √(rhoE n R r ^ 2) := sqrt_le_sqrt (by nlinarith)
        _ = |rhoE n R r| := sqrt_sq_eq_abs _
        _ = r * ‖n r‖ := by rw [rhoE_eq hrI, rho, abs_mul, abs_of_pos hr0, Real.norm_eq_abs]
        _ ≤ r * C := mul_le_mul_of_nonneg_left (hC r hrI) hr0.le
    rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ hr0]
    linarith
  have htot : ∫⁻ q in Ioo p P, L q = ENNReal.ofReal (delayTime n R p) := by
    rw [setLIntegral_eq_of_support_subset hLsupp, hL,
      lintegral_lintegral_swap (f := fun q r => F (q, r))
        (show AEMeasurable (Function.uncurry fun q r => F (q, r)) _ from hFm.aemeasurable)]
    simp_rw [hslice_r]
    rw [lintegral_indicator measurableSet_Ioo, ← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun r hr => by
        have := (mem_ray_domain hR.le hn hm hp0.le hr).1; positivity)),
      delayTime, setIntegral_rhoE hR.le hp0.le (fun r x => √(x ^ 2 - p ^ 2) / r),
      ← integral_const_mul]
    congr 1; congr 1; ext r; ring
  have hfin : ∫⁻ q in Ioo p P, L q ≠ ⊤ := by rw [htot]; exact ENNReal.ofReal_ne_top
  have hae : ∀ᵐ q ∂(volume.restrict (Ioo p P)), (L q).toReal = rayAngle n R q := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
    rw [hLq q hq, rayAngle_eq_toReal hR.le hn (hp0.trans hq.1).le]
  refine ⟨(integrable_toReal_of_lintegral_ne_top hLm.aemeasurable.restrict hfin).congr hae, ?_⟩
  rw [← integral_congr_ae hae, integral_toReal hLm.aemeasurable.restrict
    (ae_lt_top' hLm.aemeasurable.restrict hfin), htot,
    ENNReal.toReal_ofReal (delayTime_nonneg hR.le hp0.le)]

/-- **Benndorf's law** `dT = p dΔΘ`, in difference form. If the angle decreases in the ray
parameter (no triplication), then for `p₂ < p₁` at which the time integrals are finite,
`p₂ (ΔΘ₂ - ΔΘ₁) ≤ T₂ - T₁ ≤ p₁ (ΔΘ₂ - ΔΘ₁)`. -/
theorem benndorf_law {n : ℝ → ℝ} {R p₁ p₂ : ℝ} (hR : 0 < R) (hn : ContinuousOn n (Icc 0 R))
    (hm : StrictMonoOn (rho n) (Icc 0 R)) (hanti : AntitoneOn (rayAngle n R) (Ioo 0 (rho n R)))
    (hp₂ : 0 < p₂) (h21 : p₂ < p₁) (hp₁ : p₁ < rho n R)
    (hf₁ : timeL n R p₁ ≠ ⊤) (hf₂ : timeL n R p₂ ≠ ⊤) :
    p₂ * (rayAngle n R p₂ - rayAngle n R p₁) ≤ rayTime n R p₂ - rayTime n R p₁ ∧
      rayTime n R p₂ - rayTime n R p₁ ≤ p₁ * (rayAngle n R p₂ - rayAngle n R p₁) := by
  have hp₁0 : 0 < p₁ := hp₂.trans h21
  obtain ⟨hi₂, e₂⟩ := delayTime_eq_integral_rayAngle hR hn hm ⟨hp₂, h21.trans hp₁⟩
  obtain ⟨-, e₁⟩ := delayTime_eq_integral_rayAngle hR hn hm ⟨hp₁0, hp₁⟩
  have hii : IntervalIntegrable (rayAngle n R) volume p₂ (rho n R) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (h21.trans hp₁).le).2 hi₂
  have hi21 : IntervalIntegrable (rayAngle n R) volume p₂ p₁ :=
    hii.mono_set (by
      rw [uIcc_of_le h21.le, uIcc_of_le (h21.trans hp₁).le]; exact Icc_subset_Icc_right hp₁.le)
  have hi1P : IntervalIntegrable (rayAngle n R) volume p₁ (rho n R) :=
    hii.mono_set (by
      rw [uIcc_of_le hp₁.le, uIcc_of_le (h21.trans hp₁).le]; exact Icc_subset_Icc_left h21.le)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (h21.trans hp₁).le,
    ← intervalIntegral.integral_add_adjacent_intervals hi21 hi1P] at e₂
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hp₁.le] at e₁
  have hmem : ∀ x ∈ Icc p₂ p₁, x ∈ Ioo 0 (rho n R) := fun x hx =>
    ⟨hp₂.trans_le hx.1, hx.2.trans_lt hp₁⟩
  have hlo : (p₁ - p₂) * rayAngle n R p₁ ≤ ∫ q in p₂..p₁, rayAngle n R q := by
    have := intervalIntegral.integral_mono_on h21.le intervalIntegrable_const hi21
      (fun x hx => hanti (hmem x hx) (hmem p₁ ⟨h21.le, le_rfl⟩) hx.2)
    simpa [intervalIntegral.integral_const] using this
  have hhi : ∫ q in p₂..p₁, rayAngle n R q ≤ (p₁ - p₂) * rayAngle n R p₂ := by
    have := intervalIntegral.integral_mono_on h21.le hi21 intervalIntegrable_const
      (fun x hx => hanti (hmem p₂ ⟨le_rfl, h21.le⟩) (hmem x hx) hx.1)
    simpa [intervalIntegral.integral_const] using this
  have t₁ := rayTime_eq_delay_add hR.le hn hm hp₁0 hf₁
  have t₂ := rayTime_eq_delay_add hR.le hn hm hp₂ hf₂
  constructor <;> nlinarith

/-- The ratio `T / ΔΘ` lies between `p` and `ρ(R)² / p`. -/
theorem rayTime_div_rayAngle_mem {n : ℝ → ℝ} {R p : ℝ} (hR : 0 < R)
    (hn : ContinuousOn n (Icc 0 R)) (hm : StrictMonoOn (rho n) (Icc 0 R))
    (hp : p ∈ Ioo 0 (rho n R)) (hfin : timeL n R p ≠ ⊤) (hA : 0 < rayAngle n R p) :
    p ≤ rayTime n R p / rayAngle n R p ∧ rayTime n R p / rayAngle n R p ≤ rho n R ^ 2 / p := by
  obtain ⟨hp0, hpP⟩ := hp
  have hRmem : R ∈ Icc 0 R := ⟨hR.le, le_rfl⟩
  have hc := rhoE_continuous hR.le hn
  have hcm := hc.measurable
  set S := Ioo (turn n R p) R with hS
  set gT : ℝ → ℝ := fun r => 2 * rhoE n R r ^ 2 / (r * √(rhoE n R r ^ 2 - p ^ 2)) with hgT
  set gA : ℝ → ℝ := fun r => 1 / (r * √(rhoE n R r ^ 2 - p ^ 2)) with hgA
  have eT : rayTime n R p = ∫ r in S, gT r := by
    rw [rayTime, setIntegral_rhoE hR.le hp0.le (fun r x => x ^ 2 / (r * √(x ^ 2 - p ^ 2))),
      ← integral_const_mul]
    simp_rw [← mul_div_assoc]
    rfl
  have eA : rayAngle n R p = 2 * p * ∫ r in S, gA r := by
    rw [rayAngle, setIntegral_rhoE hR.le hp0.le (fun r x => 1 / (r * √(x ^ 2 - p ^ 2)))]
  have hAi : IntegrableOn gA S := by
    by_contra h
    rw [eA, integral_undef h, mul_zero] at hA
    exact lt_irrefl _ hA
  have hle : ∀ r ∈ S, gT r ≤ 2 * rho n R ^ 2 * gA r := by
    intro r hr
    obtain ⟨hr0, hrI, hpr⟩ := mem_ray_domain hR.le hn hm hp0.le hr
    have hρ : rhoE n R r ≤ rho n R := by rw [rhoE_eq hrI]; exact hm.monotoneOn hrI hRmem hr.2.le
    have hb : 0 < √(rhoE n R r ^ 2 - p ^ 2) := sqrt_pos.2 (by nlinarith)
    have hsq : rhoE n R r ^ 2 ≤ rho n R ^ 2 := pow_le_pow_left₀ (hp0.trans hpr).le hρ 2
    simp only [hgT, hgA]
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hTm : Measurable gT := by fun_prop
  have hTi : IntegrableOn gT S :=
    Integrable.mono' (hAi.const_mul (2 * rho n R ^ 2)) hTm.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun r hr => by
        obtain ⟨hr0, -, hpr⟩ := mem_ray_domain hR.le hn hm hp0.le hr
        have hb : 0 < √(rhoE n R r ^ 2 - p ^ 2) := sqrt_pos.2 (by nlinarith)
        rw [Real.norm_of_nonneg (by simp only [hgT]; positivity)]
        exact hle r hr))
  have hup : rayTime n R p ≤ rho n R ^ 2 / p * rayAngle n R p := by
    rw [eT, eA]
    calc ∫ r in S, gT r ≤ ∫ r in S, 2 * rho n R ^ 2 * gA r :=
          setIntegral_mono_on hTi (hAi.const_mul _) measurableSet_Ioo hle
      _ = rho n R ^ 2 / p * (2 * p * ∫ r in S, gA r) := by
          rw [integral_const_mul]; field_simp
  have t := rayTime_eq_delay_add hR.le hn hm hp0 hfin
  have hD := delayTime_nonneg (n := n) hR.le hp0.le
  constructor
  · rw [le_div_iff₀ hA]; nlinarith
  · rw [div_le_iff₀ hA]; linarith

/-- **Boundary speed.** If the time integrals are finite and the angles positive near
`p = ρ(R)`, then `T(p) / ΔΘ(p) → ρ(R)` as `p → ρ(R)⁻`: the boundary value `ρ(R) = R n(R)` is the
grazing limit of the data. -/
theorem tendsto_rayTime_div_rayAngle {n : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hn : ContinuousOn n (Icc 0 R)) (hm : StrictMonoOn (rho n) (Icc 0 R))
    (hP : 0 < rho n R) (hfin : ∀ p ∈ Ioo 0 (rho n R), timeL n R p ≠ ⊤)
    (hA : ∀ p ∈ Ioo 0 (rho n R), 0 < rayAngle n R p) :
    Tendsto (fun p => rayTime n R p / rayAngle n R p) (𝓝[<] (rho n R)) (𝓝 (rho n R)) := by
  have hup : Tendsto (fun p => rho n R ^ 2 / p) (𝓝[<] (rho n R)) (𝓝 (rho n R)) := by
    have h : Tendsto (fun p => rho n R ^ 2 / p) (𝓝 (rho n R)) (𝓝 (rho n R ^ 2 / rho n R)) :=
      tendsto_const_nhds.div tendsto_id hP.ne'
    rw [show rho n R ^ 2 / rho n R = rho n R by field_simp] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id) hup ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT hP] with p hp
    exact (rayTime_div_rayAngle_mem hR hn hm hp (hfin p hp) (hA p hp)).1
  · filter_upwards [Ioo_mem_nhdsLT hP] with p hp
    exact (rayTime_div_rayAngle_mem hR hn hm hp (hfin p hp) (hA p hp)).2

end MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime
