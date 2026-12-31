/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HerglotzWiechertStability

/-! # Stability of the radii from the slope of the travel-time curve

For a medium with Herglotz's condition, write `P = ρ(R)` and `ΔΘ = rayAngle n R` (radial
ray-integral data, not 3D geodesic travel times).
A slope function `pθ` on `(0, π)` is tied to the angle data by
the order relation `IsAngleSlope`: `θ < ΔΘ(q) ↔ q < pθ(θ)`. For the travel-time curve `D(θ)` this
`pθ` is `D'`, the ray parameter of the ray with angle `θ` (Benndorf).

* `arcosh_sub_le_sqrt`: `0 ≤ arcosh u - arcosh v ≤ √(2 (u - v))` for `1 ≤ v ≤ u`.
* `pi_mul_log_eq_integral_arcosh`: if no ray turns by more than `π`, the Herglotz–Wiechert
  inversion in dual form, `π log (R / r) = ∫_0^π arcosh (clampP P p pθ θ / p) dθ` with
  `p = ρ(r)` and `pθ` clamped to `[p, P]` (Tonelli; no derivative of `pθ` needed).
* `abs_log_le_of_slope`: slopes within `ε` give `|log (r₂ / r₁)| ≤ √(2 ε / p)` for
  `ρ₁(r₁) = ρ₂(r₂) = p`; `abs_index_sub_le_of_slope` bounds `|n₁(r₁) - n₂(r₁)|`.
* `abs_log_le_of_travelTime`: with the Landau squeeze of `HerglotzWiechertStability`,
  travel-time curves within `δ` give `|log (r₂ / r₁)| ≤ √(4 √(M δ) / p) = 2 (M δ)^{1/4} / √p`.

* The homogeneous ball `n ≡ 1` (`isAngleSlope_one`, `rayAngle_one`, `timeL_one_ne_top`, ...)
  satisfies every hypothesis set here, so none is vacuous.

All bounds are at matched levels `ρ₁(r₁) = ρ₂(r₂) = p` and degenerate like `p^{-1/2}` toward the
centre. Classical on paper (Abel 1826, Herglotz 1907). Not covered here: the boundary-distance form,
that is deriving `D(θ)` and `IsAngleSlope` from the 3D boundary distance `radialBdryDist`, which
needs the module of atlas-lean #1476. -/

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HerglotzSlopeStability

open MeasureTheory Set Real Filter Topology
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
open MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime
open MathlibExt.Analysis.Scattering.HerglotzWiechertStability
open scoped ENNReal

/-! ## `arcosh` is `1/2`-Hölder -/

theorem sq_sub_le_cosh_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (b - a) ^ 2 / 2 ≤ cosh b - cosh a := by
  set m := (a + b) / 2
  set h := (b - a) / 2
  have hb : b = m + h := by simp only [m, h]; ring
  have ha' : a = m - h := by simp only [m, h]; ring
  have hh : 0 ≤ h := by simp only [h]; linarith
  have hmh : h ≤ m := by simp only [m, h]; linarith
  have e : cosh b - cosh a = 2 * sinh m * sinh h := by
    rw [hb, ha', cosh_add, cosh_sub]; ring
  have s1 : h ≤ sinh h := self_le_sinh_iff.2 hh
  have s2 : sinh h ≤ sinh m := sinh_le_sinh.2 hmh
  rw [e, show (b - a) ^ 2 / 2 = 2 * h * h by simp only [h]; ring]
  have : 0 ≤ sinh h := hh.trans s1
  nlinarith

/-- `0 ≤ arcosh u - arcosh v ≤ √(2 (u - v))` for `1 ≤ v ≤ u`. -/
theorem arcosh_sub_le_sqrt {u v : ℝ} (hv : 1 ≤ v) (hvu : v ≤ u) :
    arcosh u - arcosh v ≤ √(2 * (u - v)) := by
  have hu : 1 ≤ u := hv.trans hvu
  have h0 : 0 ≤ arcosh v := arcosh_nonneg hv
  have hle : arcosh v ≤ arcosh u :=
    (arcosh_le_arcosh (by linarith) (by linarith)).2 hvu
  have := sq_sub_le_cosh_sub h0 hle
  rw [cosh_arcosh hu, cosh_arcosh hv] at this
  exact Real.le_sqrt_of_sq_le (by linarith)

theorem abs_arcosh_sub_le {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    |arcosh u - arcosh v| ≤ √(2 * |u - v|) := by
  rcases le_total v u with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg (sub_nonneg.2 ((arcosh_le_arcosh
      (by linarith) (by linarith)).2 h))]
    exact arcosh_sub_le_sqrt hv h
  · rw [abs_sub_comm, abs_sub_comm u, abs_of_nonneg (sub_nonneg.2 h),
      abs_of_nonneg (sub_nonneg.2 ((arcosh_le_arcosh (by linarith) (by linarith)).2 h))]
    exact arcosh_sub_le_sqrt hu h

theorem measurable_arcosh : Measurable arcosh := by
  unfold arcosh; fun_prop

/-! ## The dual identity -/

/-- The slope `pθ θ` clamped to `[p, P]`. -/
def clampP (P p : ℝ) (pθ : ℝ → ℝ) (θ : ℝ) : ℝ := min P (max p (pθ θ))

theorem p_le_clampP {P p : ℝ} {pθ : ℝ → ℝ} (hpP : p ≤ P) (θ : ℝ) : p ≤ clampP P p pθ θ :=
  le_min hpP (le_max_left _ _)

theorem clampP_le {P p : ℝ} {pθ : ℝ → ℝ} (θ : ℝ) : clampP P p pθ θ ≤ P := min_le_left _ _

theorem lt_clampP_iff {P p q : ℝ} {pθ : ℝ → ℝ} {θ : ℝ} (hq : q ∈ Ioo p P) :
    q < clampP P p pθ θ ↔ q < pθ θ := by
  simp only [clampP, lt_min_iff, lt_max_iff, hq.2, true_and, not_lt.2 hq.1.le, false_or]

theorem rayAngle_nonneg {n : ℝ → ℝ} {R p : ℝ} (hR : 0 ≤ R) (hp : 0 ≤ p) :
    0 ≤ rayAngle n R p :=
  mul_nonneg (mul_nonneg zero_le_two hp) (setIntegral_nonneg measurableSet_Ioo fun _ hr =>
    div_nonneg zero_le_one (mul_nonneg ((turn_nonneg hR hp).trans hr.1.le) (sqrt_nonneg _)))

/-- The order relation between the angle data and the slope: `θ < ΔΘ(q) ↔ q < p(θ)`. -/
def IsAngleSlope (n : ℝ → ℝ) (R : ℝ) (pθ : ℝ → ℝ) : Prop :=
  ∀ q ∈ Ioo 0 (rho n R), ∀ θ ∈ Ioo 0 π, θ < rayAngle n R q ↔ q < pθ θ

theorem clampP_antitoneOn {n : ℝ → ℝ} {R p : ℝ} {pθ : ℝ → ℝ} (hgal : IsAngleSlope n R pθ)
    (hp : 0 < p) (hpP : p ≤ rho n R) : AntitoneOn (clampP (rho n R) p pθ) (Ioo 0 π) := by
  intro θ hθ θ' hθ' hle
  by_contra hlt
  push Not at hlt
  obtain ⟨q, hq1, hq2⟩ := exists_between hlt
  have hqI : q ∈ Ioo p (rho n R) :=
    ⟨(p_le_clampP hpP θ).trans_lt hq1, hq2.trans_le (clampP_le θ')⟩
  have hq0 : q ∈ Ioo 0 (rho n R) := ⟨hp.trans hqI.1, hqI.2⟩
  have h1 : θ' < rayAngle n R q := (hgal q hq0 θ' hθ').2 ((lt_clampP_iff hqI).1 hq2)
  have h2 : q < pθ θ := (hgal q hq0 θ hθ).1 (hle.trans_lt h1)
  exact absurd ((lt_clampP_iff hqI).2 h2) (not_lt.2 hq1.le)

theorem measurableSet_region {c : ℝ → ℝ} (hc : AntitoneOn c (Ioo 0 π)) :
    MeasurableSet {z : ℝ × ℝ | z.1 ∈ Ioo 0 π ∧ z.2 < c z.1} := by
  have e : {z : ℝ × ℝ | z.1 ∈ Ioo 0 π ∧ z.2 < c z.1} =
      ⋃ t : ℚ, {θ | θ ∈ Ioo 0 π ∧ (t : ℝ) < c θ} ×ˢ Iio (t : ℝ) := by
    ext ⟨θ, q⟩
    simp only [mem_ofPred_eq, mem_iUnion, mem_prod, mem_Iio]
    constructor
    · rintro ⟨hθ, hq⟩
      obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn hq
      exact ⟨t, ⟨hθ, ht2⟩, ht1⟩
    · rintro ⟨t, ⟨hθ, ht⟩, hq⟩
      exact ⟨hθ, hq.trans ht⟩
  rw [e]
  refine MeasurableSet.iUnion fun t => MeasurableSet.prod ?_ measurableSet_Iio
  refine Set.OrdConnected.measurableSet ⟨fun x hx y hy z hz => ⟨⟨hx.1.1.trans_le hz.1,
    hz.2.trans_lt hy.1.2⟩, hy.2.trans_le (hc ⟨hx.1.1.trans_le hz.1, hz.2.trans_lt hy.1.2⟩ hy.1
    hz.2)⟩⟩

/-- **The dual Herglotz–Wiechert identity.** If the slope `pθ` and the angle data are in the order
relation `IsAngleSlope` and no ray turns by more than `π`, then for `r ∈ (0, R)` with `p = ρ(r)`,
`π log (R / r) = ∫_0^π arcosh (clampP P p pθ θ / p) dθ`. -/
theorem pi_mul_log_eq_integral_arcosh {n : ℝ → ℝ} {R r : ℝ} {pθ : ℝ → ℝ}
    (hn : ContinuousOn n (Icc 0 R)) (hm : StrictMonoOn (rho n) (Icc 0 R)) (hr : r ∈ Ioo 0 R)
    (hgal : IsAngleSlope n R pθ) (hAπ : ∀ q ∈ Ioo 0 (rho n R), rayAngle n R q ≤ π) :
    π * Real.log (R / r) =
      ∫ θ in Ioo 0 π, arcosh (clampP (rho n R) (rho n r) pθ θ / rho n r) := by
  have hR : 0 < R := hr.1.trans hr.2
  obtain ⟨p, hpd⟩ : ∃ p, p = rho n r := ⟨_, rfl⟩
  obtain ⟨P, hPd⟩ : ∃ P, P = rho n R := ⟨_, rfl⟩
  have hp0 : 0 < p := by
    have := hm ⟨le_rfl, hR.le⟩ ⟨hr.1.le, hr.2.le⟩ hr.1; rwa [rho_zero, ← hpd] at this
  have hpP : p < P := by rw [hpd, hPd]; exact hm ⟨hr.1.le, hr.2.le⟩ ⟨hR.le, le_rfl⟩ hr.2
  have e₀ := herglotz_wiechert_inversion hn hm hr
  rw [← hpd, ← hPd] at e₀
  rw [← hpd, ← hPd]
  have hgal0 := hgal
  unfold IsAngleSlope at hgal
  rw [← hPd] at hgal hAπ
  set A := rayAngle n R with hA
  set c := clampP P p pθ with hc
  -- integrability of the angle side
  have hI : IntegrableOn (fun q => A q / √(q ^ 2 - p ^ 2)) (Ioo p P) := by
    by_contra hni
    have := Real.log_pos ((one_lt_div hr.1).2 hr.2)
    rw [e₀, integral_undef hni, mul_zero] at this
    exact lt_irrefl _ this
  have hLHS : π * Real.log (R / r) = ∫ q in Ioo p P, A q / √(q ^ 2 - p ^ 2) := by
    rw [e₀, ← mul_assoc, mul_inv_cancel₀ pi_pos.ne', one_mul]
  have hAnn : ∀ q ∈ Ioo p P, 0 ≤ A q := fun q hq => rayAngle_nonneg hR.le (hp0.trans hq.1).le
  have hca : AntitoneOn c (Ioo 0 π) := by
    rw [hc, hPd]; rw [hPd] at hpP; exact clampP_antitoneOn hgal0 hp0 hpP.le
  -- the region and the kernel
  set S := {z : ℝ × ℝ | z.1 ∈ Ioo 0 π ∧ z.2 < c z.1} with hS
  have hSm : MeasurableSet S := measurableSet_region hca
  set g : ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (1 / √(q ^ 2 - p ^ 2)) with hg
  have hgm : Measurable g := by simp only [hg]; fun_prop
  set F : ℝ → ℝ → ℝ≥0∞ := fun θ q => S.indicator (fun z => g z.2) (θ, q) with hF
  have hFm : Measurable (Function.uncurry F) := (hgm.comp measurable_snd).indicator hSm
  -- the q-side
  have hq_side : ∀ q ∈ Ioo p P,
      ∫⁻ θ in Ioo 0 π, F θ q = ENNReal.ofReal (A q / √(q ^ 2 - p ^ 2)) := by
    intro q hq
    have hq0 : q ∈ Ioo 0 P := ⟨hp0.trans hq.1, hq.2⟩
    rw [setLIntegral_congr_fun measurableSet_Ioo (g := (Iio (A q)).indicator fun _ => g q)
      (fun θ hθ => by
        simp only [hF, indicator, hS, mem_ofPred_eq, hθ, true_and, mem_Iio]
        exact if_congr ((lt_clampP_iff hq).trans (hgal q hq0 θ hθ).symm) rfl rfl)]
    rw [lintegral_indicator_const measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
      show Iio (A q) ∩ Ioo 0 π = Ioo 0 (A q) by
        ext x; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
        constructor
        · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
        · rintro ⟨h2, h1⟩; exact ⟨h1, h2, h1.trans_le (hAπ q hq0)⟩,
      Real.volume_Ioo, sub_zero, hg, ← ENNReal.ofReal_mul (by positivity), one_div_mul_eq_div]
  -- the θ-side
  have hθ_side : ∀ θ ∈ Ioo 0 π, ∫⁻ q in Ioo p P, F θ q = ENNReal.ofReal (arcosh (c θ / p)) := by
    intro θ hθ
    have hcp : p ≤ c θ := p_le_clampP hpP.le θ
    rw [setLIntegral_congr_fun measurableSet_Ioo (g := (Iio (c θ)).indicator g)
      (fun q _ => by simp only [hF, indicator, hS, mem_ofPred_eq, hθ, true_and, mem_Iio])]
    rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      show Iio (c θ) ∩ Ioo p P = Ioo p (c θ) by
        ext x; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
        constructor
        · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
        · rintro ⟨h2, h1⟩; exact ⟨h1, h2, h1.trans_le (clampP_le θ)⟩,
      ← integral_weight_one hp0 hcp]
    rw [ofReal_integral_eq_lintegral_ofReal
      ((weight_one_integrableOn (P := c θ) hp0).mono_set Ioo_subset_Ioc_self)
      ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun _ _ => by positivity))]
  -- Tonelli
  have hswap := lintegral_lintegral_swap (μ := volume.restrict (Ioo 0 π))
    (ν := volume.restrict (Ioo p P)) hFm.aemeasurable
  rw [setLIntegral_congr_fun measurableSet_Ioo hθ_side,
    setLIntegral_congr_fun measurableSet_Ioo hq_side] at hswap
  -- back to Bochner integrals
  have hcm : AEMeasurable c (volume.restrict (Ioo 0 π)) :=
    aemeasurable_restrict_of_antitoneOn measurableSet_Ioo hca
  have hRm : AEStronglyMeasurable (fun θ => arcosh (c θ / p)) (volume.restrict (Ioo 0 π)) :=
    (measurable_arcosh.comp_aemeasurable (hcm.div_const p)).aestronglyMeasurable
  rw [hLHS, integral_eq_lintegral_of_nonneg_ae ((ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun q hq => div_nonneg (hAnn q hq) (sqrt_nonneg _))) hI.1,
    integral_eq_lintegral_of_nonneg_ae ((ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun θ _ => arcosh_nonneg ((one_le_div hp0).2
        (p_le_clampP hpP.le θ)))) hRm, hswap]

theorem integrableOn_arcosh_clampP {n : ℝ → ℝ} {R p : ℝ} {pθ : ℝ → ℝ}
    (hgal : IsAngleSlope n R pθ) (hp : 0 < p) (hpP : p ≤ rho n R) :
    IntegrableOn (fun θ => arcosh (clampP (rho n R) p pθ θ / p)) (Ioo 0 π) := by
  have hca := clampP_antitoneOn hgal hp hpP
  refine ⟨(measurable_arcosh.comp_aemeasurable
      ((aemeasurable_restrict_of_antitoneOn measurableSet_Ioo hca).div_const
        p)).aestronglyMeasurable,
    HasFiniteIntegral.restrict_of_bounded (C := arcosh (rho n R / p))
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top) (Eventually.of_forall fun θ => ?_)⟩
  have h1 : 1 ≤ clampP (rho n R) p pθ θ / p := (one_le_div hp).2 (p_le_clampP hpP θ)
  rw [Real.norm_eq_abs, abs_of_nonneg (arcosh_nonneg h1)]
  exact (arcosh_le_arcosh (by linarith) (div_pos (hp.trans_le hpP) hp)).2
    (div_le_div_of_nonneg_right (clampP_le θ) hp.le)

theorem abs_clampP_sub_le {P p : ℝ} {f g : ℝ → ℝ} (θ : ℝ) :
    |clampP P p f θ - clampP P p g θ| ≤ |f θ - g θ| := by
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), max_comm p, max_comm p]
  exact abs_max_sub_max_le_abs _ _ _

/-! ## Stability from the slopes -/

/-- **Stability of the radii from the slopes.** Two media with Herglotz's condition, the same
`ρ(R)`, angle data in the order relation with slopes `p₁, p₂` that are within `ε` on `(0, π)`,
and no ray turning by more than `π`: the radii with `ρ₁(r₁) = ρ₂(r₂) = p` satisfy
`|log (r₂ / r₁)| ≤ √(2 ε / p)`. -/
theorem abs_log_le_of_slope {n₁ n₂ pθ₁ pθ₂ : ℝ → ℝ} {R r₁ r₂ ε : ℝ}
    (hn₁ : ContinuousOn n₁ (Icc 0 R)) (hn₂ : ContinuousOn n₂ (Icc 0 R))
    (hm₁ : StrictMonoOn (rho n₁) (Icc 0 R)) (hm₂ : StrictMonoOn (rho n₂) (Icc 0 R))
    (hr₁ : r₁ ∈ Ioo 0 R) (hr₂ : r₂ ∈ Ioo 0 R) (hs : rho n₁ r₁ = rho n₂ r₂)
    (hP : rho n₁ R = rho n₂ R)
    (hg₁ : IsAngleSlope n₁ R pθ₁) (hg₂ : IsAngleSlope n₂ R pθ₂)
    (hA₁ : ∀ q ∈ Ioo 0 (rho n₁ R), rayAngle n₁ R q ≤ π)
    (hA₂ : ∀ q ∈ Ioo 0 (rho n₂ R), rayAngle n₂ R q ≤ π)
    (hε : ∀ θ ∈ Ioo 0 π, |pθ₁ θ - pθ₂ θ| ≤ ε) :
    |Real.log (r₂ / r₁)| ≤ √(2 * ε / rho n₁ r₁) := by
  have hR : 0 < R := hr₁.1.trans hr₁.2
  have hp0 : 0 < rho n₁ r₁ := by
    have := hm₁ ⟨le_rfl, hR.le⟩ ⟨hr₁.1.le, hr₁.2.le⟩ hr₁.1; rwa [rho_zero] at this
  have hpP : rho n₁ r₁ ≤ rho n₁ R := (hm₁ ⟨hr₁.1.le, hr₁.2.le⟩ ⟨hR.le, le_rfl⟩ hr₁.2).le
  have e₁ := pi_mul_log_eq_integral_arcosh hn₁ hm₁ hr₁ hg₁ hA₁
  have e₂ := pi_mul_log_eq_integral_arcosh hn₂ hm₂ hr₂ hg₂ hA₂
  rw [← hs, ← hP] at e₂
  have i₁ := integrableOn_arcosh_clampP hg₁ hp0 hpP
  have i₂ := integrableOn_arcosh_clampP hg₂ hp0 (hP ▸ hpP)
  rw [← hP] at i₂
  have hlog : Real.log (r₂ / r₁) = Real.log (R / r₁) - Real.log (R / r₂) := by
    rw [← Real.log_div (div_pos hR hr₁.1).ne' (div_pos hR hr₂.1).ne']
    congr 1; field_simp [hr₁.1.ne', hr₂.1.ne', hR.ne']
  have key : |π * (Real.log (R / r₁) - Real.log (R / r₂))| ≤ π * √(2 * ε / rho n₁ r₁) := by
    rw [mul_sub, e₁, e₂, ← integral_sub i₁ i₂]
    have hb := norm_integral_le_of_norm_le (f := fun θ =>
      arcosh (clampP (rho n₁ R) (rho n₁ r₁) pθ₁ θ / rho n₁ r₁) -
        arcosh (clampP (rho n₁ R) (rho n₁ r₁) pθ₂ θ / rho n₁ r₁))
      (integrableOn_const (s := Ioo (0 : ℝ) π) (C := √(2 * ε / rho n₁ r₁))
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
      ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun θ hθ => by
        rw [Real.norm_eq_abs]
        refine (abs_arcosh_sub_le ((one_le_div hp0).2 (p_le_clampP hpP θ))
          ((one_le_div hp0).2 (p_le_clampP hpP θ))).trans (sqrt_le_sqrt ?_)
        rw [← sub_div, abs_div, abs_of_pos hp0, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          ((abs_clampP_sub_le θ).trans (hε θ hθ)) hp0.le) zero_le_two))
    rw [Real.norm_eq_abs] at hb
    refine hb.trans (le_of_eq ?_)
    rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ, Real.volume_real_Ioo,
      sub_zero, max_eq_left pi_pos.le]
  rw [abs_mul, abs_of_pos pi_pos] at key
  rw [hlog]
  exact le_of_mul_le_mul_left key pi_pos

/-- The index bound on the shell: with `ρ₂` `L`-Lipschitz on `[0, R]`,
`|n₁(r₁) - n₂(r₁)| ≤ L R √(2 ε / ρ₁(r₁)) / r₁`. -/
theorem abs_index_sub_le_of_slope {n₁ n₂ pθ₁ pθ₂ : ℝ → ℝ} {R r₁ r₂ ε L : ℝ}
    (hn₁ : ContinuousOn n₁ (Icc 0 R)) (hn₂ : ContinuousOn n₂ (Icc 0 R))
    (hm₁ : StrictMonoOn (rho n₁) (Icc 0 R)) (hm₂ : StrictMonoOn (rho n₂) (Icc 0 R))
    (hr₁ : r₁ ∈ Ioo 0 R) (hr₂ : r₂ ∈ Ioo 0 R) (hs : rho n₁ r₁ = rho n₂ r₂)
    (hP : rho n₁ R = rho n₂ R)
    (hg₁ : IsAngleSlope n₁ R pθ₁) (hg₂ : IsAngleSlope n₂ R pθ₂)
    (hA₁ : ∀ q ∈ Ioo 0 (rho n₁ R), rayAngle n₁ R q ≤ π)
    (hA₂ : ∀ q ∈ Ioo 0 (rho n₂ R), rayAngle n₂ R q ≤ π)
    (hε : ∀ θ ∈ Ioo 0 π, |pθ₁ θ - pθ₂ θ| ≤ ε)
    (hL0 : 0 ≤ L) (hL : ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R, |rho n₂ x - rho n₂ y| ≤ L * |x - y|) :
    |n₁ r₁ - n₂ r₁| ≤ L * R * √(2 * ε / rho n₁ r₁) / r₁ := by
  have hlog := abs_log_le_of_slope hn₁ hn₂ hm₁ hm₂ hr₁ hr₂ hs hP hg₁ hg₂ hA₁ hA₂ hε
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
    _ ≤ L * R * √(2 * ε / rho n₁ r₁) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hlog (mul_nonneg hL0 hR)

/-- **From noisy travel-time curves**, with D5's Landau squeeze: if `D₁, D₂` with slopes
`p₁, p₂` (antitone, `M`-Lipschitz) are within `δ` on `(0, π)` and `16 δ < M π²`, then
`|log (r₂ / r₁)| ≤ √(4 √(M δ) / p) = 2 (M δ)^{1/4} / √p`. Here `D₁, D₂` are any functions whose
derivatives are the slopes `pθ₁, pθ₂`; that they are the travel-time curves of `n₁, n₂`, and that
the slopes are antitone and `M`-Lipschitz, are hypotheses, not derived (the derivation from
`radialBdryDist` is in #1476). -/
theorem abs_log_le_of_travelTime {n₁ n₂ D₁ D₂ pθ₁ pθ₂ : ℝ → ℝ} {R r₁ r₂ M δ : ℝ}
    (hn₁ : ContinuousOn n₁ (Icc 0 R)) (hn₂ : ContinuousOn n₂ (Icc 0 R))
    (hm₁ : StrictMonoOn (rho n₁) (Icc 0 R)) (hm₂ : StrictMonoOn (rho n₂) (Icc 0 R))
    (hr₁ : r₁ ∈ Ioo 0 R) (hr₂ : r₂ ∈ Ioo 0 R) (hs : rho n₁ r₁ = rho n₂ r₂)
    (hP : rho n₁ R = rho n₂ R)
    (hg₁ : IsAngleSlope n₁ R pθ₁) (hg₂ : IsAngleSlope n₂ R pθ₂)
    (hA₁ : ∀ q ∈ Ioo 0 (rho n₁ R), rayAngle n₁ R q ≤ π)
    (hA₂ : ∀ q ∈ Ioo 0 (rho n₂ R), rayAngle n₂ R q ≤ π)
    (hM : 0 < M) (hδ : 0 < δ) (hsmall : 16 * δ < M * π ^ 2)
    (hD₁ : ∀ t ∈ Ioo 0 π, HasDerivAt D₁ (pθ₁ t) t) (hD₂ : ∀ t ∈ Ioo 0 π, HasDerivAt D₂ (pθ₂ t) t)
    (ha₁ : AntitoneOn pθ₁ (Ioo 0 π)) (ha₂ : AntitoneOn pθ₂ (Ioo 0 π))
    (hL₁ : ∀ x ∈ Ioo 0 π, ∀ y ∈ Ioo 0 π, |pθ₁ x - pθ₁ y| ≤ M * |x - y|)
    (hL₂ : ∀ x ∈ Ioo 0 π, ∀ y ∈ Ioo 0 π, |pθ₂ x - pθ₂ y| ≤ M * |x - y|)
    (hclose : ∀ t ∈ Ioo 0 π, |D₁ t - D₂ t| ≤ δ) :
    |Real.log (r₂ / r₁)| ≤ √(2 * (2 * √(M * δ)) / rho n₁ r₁) :=
  abs_log_le_of_slope hn₁ hn₂ hm₁ hm₂ hr₁ hr₂ hs hP hg₁ hg₂ hA₁ hA₂
    (abs_slope_sub_le_landau hM hδ hsmall hD₁ hD₂ ha₁ ha₂ hL₁ hL₂ hclose)

/-! ## Witness: the homogeneous ball

For `n ≡ 1` on `[0, R]`: `ρ = r`, `ΔΘ(p) = 2 arccos (p / R)`, the times are finite, and the slope
`pθ θ = R cos (θ / 2)` (the derivative of the chord length `2 R sin (θ / 2)`) is in the order
relation `IsAngleSlope`. So every hypothesis set above, and those of `benndorf_law` and
`tendsto_rayTime_div_rayAngle`, is satisfiable. -/

theorem rho_one (r : ℝ) : rho (fun _ => (1 : ℝ)) r = r := by simp [rho]

theorem turn_one {R p : ℝ} (hp : p ∈ Icc 0 R) : turn (fun _ => (1 : ℝ)) R p = p := by
  have : {r | r ∈ Icc 0 R ∧ rho (fun _ => (1 : ℝ)) r ≤ p} = Icc 0 p := by
    ext r; simp only [rho_one, mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨⟨h0, _⟩, h⟩; exact ⟨h0, h⟩
    · rintro ⟨h0, h⟩; exact ⟨⟨h0, h.trans hp.2⟩, h⟩
  rw [turn, this, csSup_Icc hp.1]

theorem rayAngle_one {R p : ℝ} (hp : p ∈ Ioo 0 R) :
    rayAngle (fun _ => (1 : ℝ)) R p = 2 * arccos (p / R) := by
  rw [rayAngle, turn_one ⟨hp.1.le, hp.2.le⟩]
  simp only [rho_one]
  rw [integral_weight_two hp.1 hp.2.le]
  field_simp [hp.1.ne']

theorem continuousOn_one (R : ℝ) : ContinuousOn (fun _ => (1 : ℝ)) (Icc 0 R) :=
  continuousOn_const

theorem strictMonoOn_rho_one (R : ℝ) : StrictMonoOn (rho fun _ => (1 : ℝ)) (Icc 0 R) :=
  fun x _ y _ h => by simpa [rho_one] using h

theorem rayAngle_one_pos {R p : ℝ} (hp : p ∈ Ioo 0 R) : 0 < rayAngle (fun _ => (1 : ℝ)) R p := by
  rw [rayAngle_one hp]
  exact mul_pos two_pos (arccos_pos.2 ((div_lt_one (hp.1.trans hp.2)).2 hp.2))

theorem rayAngle_one_le_pi {R p : ℝ} (hp : p ∈ Ioo 0 R) : rayAngle (fun _ => (1 : ℝ)) R p ≤ π := by
  rw [rayAngle_one hp]
  have := arccos_le_pi_div_two.2 (div_nonneg hp.1.le (hp.1.trans hp.2).le)
  linarith

theorem antitoneOn_rayAngle_one (R : ℝ) :
    AntitoneOn (rayAngle (fun _ => (1 : ℝ)) R) (Ioo 0 (rho (fun _ => (1 : ℝ)) R)) := by
  rw [rho_one]
  intro x hx y hy hxy
  rw [rayAngle_one hx, rayAngle_one hy]
  have hR : 0 < R := hx.1.trans hx.2
  have hmem : ∀ z ∈ Ioo 0 R, z / R ∈ Icc (-1 : ℝ) 1 := fun z hz =>
    ⟨by have := div_pos hz.1 hR; linarith, (div_le_one hR).2 hz.2.le⟩
  have := strictAntiOn_arccos.antitoneOn (hmem x hx) (hmem y hy)
    (div_le_div_of_nonneg_right hxy hR.le)
  linarith

theorem timeL_one_ne_top {R q : ℝ} (hq : q ∈ Ioo 0 R) : timeL (fun _ => (1 : ℝ)) R q ≠ ⊤ := by
  have hq0 := hq.1
  have hF : ∀ r ∈ Ioo q R, HasDerivAt (fun r => 2 * √(r ^ 2 - q ^ 2))
      (2 * r / √(r ^ 2 - q ^ 2)) r := by
    intro r hr
    have hpos : 0 < r ^ 2 - q ^ 2 := by nlinarith [hr.1]
    have := ((hasDerivAt_pow 2 r).sub_const (q ^ 2)).sqrt hpos.ne' |>.const_mul 2
    refine this.congr_deriv ?_
    have : 0 < √(r ^ 2 - q ^ 2) := sqrt_pos.2 hpos
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp
  have hI : IntegrableOn (fun r => 2 * r / √(r ^ 2 - q ^ 2)) (Ioc q R) :=
    intervalIntegral.integrableOn_deriv_of_nonneg (by fun_prop) (fun r hr => hF r hr)
      (fun r hr => by have := hq0.trans hr.1; positivity)
  rw [timeL, turn_one ⟨hq0.le, hq.2.le⟩]
  rw [setLIntegral_congr_fun measurableSet_Ioo
    (g := fun r => ENNReal.ofReal (2 * r / √(r ^ 2 - q ^ 2))) (fun r hr => by
      have hr0 : 0 < r := hq0.trans hr.1
      rw [rhoE_eq ⟨hr0.le, hr.2.le⟩, rho_one]
      congr 1; field_simp)]
  rw [← ofReal_integral_eq_lintegral_ofReal (hI.mono_set Ioo_subset_Ioc_self)
    ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun r hr => by
      have := hq0.trans hr.1; positivity))]
  exact ENNReal.ofReal_ne_top

theorem isAngleSlope_one {R : ℝ} (hR : 0 < R) :
    IsAngleSlope (fun _ => (1 : ℝ)) R (fun θ => R * cos (θ / 2)) := by
  intro q hq θ hθ
  rw [rho_one] at hq
  rw [rayAngle_one hq]
  have hx : q / R ∈ Icc (-1 : ℝ) 1 :=
    ⟨by have := div_pos hq.1 hR; linarith, (div_le_one hR).2 hq.2.le⟩
  have h1 : θ / 2 ∈ Icc 0 π := ⟨by linarith [hθ.1], by linarith [hθ.2, pi_pos]⟩
  have h2 : arccos (q / R) ∈ Icc 0 π := ⟨arccos_nonneg _, arccos_le_pi _⟩
  have key := strictAntiOn_cos.lt_iff_gt h2 h1
  rw [cos_arccos hx.1 hx.2] at key
  rw [show θ < 2 * arccos (q / R) ↔ θ / 2 < arccos (q / R) by constructor <;> intro h <;> linarith,
    ← key, div_lt_iff₀ hR, mul_comm]

end MathlibExt.Analysis.Scattering.HerglotzSlopeStability
