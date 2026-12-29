/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HerglotzOuterShellLayerStrippingStability3D

/-! # Shell rays are minimizing above a slow band: outer-shell stability without `hreal`

`HerglotzOuterShellLayerStrippingStability3D` (D17) proves stability of the outer shell from
boundary distances assuming that shell Clairaut rays realize the boundary distance (`hreal`).
Here that hypothesis is proved for an explicit class of cores, and the full-shell theorem is
restated without it (`abs_log_le_of_radialBdryDist_waveguide`).

The class (nothing wider is claimed). An outer-shell Herglotz medium on `[rs, R]` and a band
radius `0 < rw ≤ rs` with
* **slow band:** `ρ(rs) ≤ ρ(r)` for `r ∈ [rw, rs]` (a low-velocity layer under the shell);
* **deep crossing:** `rayTime(q) ≤ 2 ∫_{rw}^R n` for the shell rays used;
* no ray turning by `π` or more.
A slow core alone does not suffice: `n` continuous forces `ρ(0) = 0`, so the band cannot reach the
centre, and a curve dipping below `rw` is controlled only by the deep-crossing bound. With
`rw = rs` the band is empty and the class is D17's collar dominance condition.

Proof (`radialBdryDist_eq_rayTime_of_waveguide`), by the smallest radius `r₀` of a competing curve:
`r₀ ≥ rs`, D7's shell bound; `rw < r₀ < rs`, the calibration `radialLen_ge_of_rho_ge` at
`q = ρ(rs)` (valid on `[r₀, R]` by the band) plus D7's Legendre bound at `q = ρ(rs)`; `r₀ ≤ rw`,
D7's radial crossing bound at radius `rw`. The upper bound is the Clairaut curve, which stays above
its turning radius (`exists_clairaut_curve_ge_turn`, a copy of #1476's construction recording
that fact). No curve is projected (a projection is not `C¹`).

Witnesses. D7's Gerver–Markushevich family `wgN b` is in the class with `rw = 1`, `rs = e`
(`wgN_band`, `wgN_deep`), so its shell rays realize the distance by this route
(`wgN_realizes_of_waveguide`), independently of D7's closed-form distance; any two such cores
have the same shell, so the stability bound for them is trivially true. A pair with DIFFERENT
shells, `n ≡ 1` against `n(r) = r` in `B_1` (`ρ = r` against `ρ = r²`, ray angles `2 arccos p`
and `arccos p`, `rayAngle_rIndex`), is `different_shells_example`: there `log (r₂ / r₁) ≠ 0`, so its
conclusion is not trivially true. That its hypotheses (distances within `δ` and `16 δ < T²`) can
hold together for this pair is NOT proved here.
Neither medium of that pair has a slow band; its realization step uses D17's boundary collar
(`exists_collar_stability_outerShell_3D`), not the waveguide theorem. -/

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HerglotzOuterShellWaveguideRealization3D

open MeasureTheory Set Real Filter Topology InnerProductGeometry
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
open MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime
open MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
open MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.HerglotzWaveguideBoundaryNonUniqueness3D
open MathlibExt.Analysis.Scattering.HerglotzOuterShellLayerStripping3D
open MathlibExt.Analysis.Scattering.HerglotzOuterShellLayerStrippingStability3D
open MathlibExt.Analysis.Scattering.HerglotzBoundaryStability3D
open MathlibExt.Analysis.Scattering.HerglotzSlopeStability
open scoped ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-! ## The Clairaut curve stays above its turning radius -/

omit [CompleteSpace V] in
/-- **The Clairaut ray curve stays above its turning radius.** `exists_clairaut_curve` of
`HerglotzRadialBoundaryRigidity3D` with its proof copied unchanged, the conclusion also recording
`turn n R p ≤ ‖c.γ t‖` (already proved inside that proof, for `in_ball`). -/
theorem exists_clairaut_curve_ge_turn {n ρ' : ℝ → ℝ} {R p : ℝ} {x y : V} (hR : 0 < R)
    (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hp : p ∈ Ioo 0 (rho n R)) (hπ : rayAngle n R p < π)
    (hx : ‖x‖ = R) (hy : ‖y‖ = R) (hang : angle x y = rayAngle n R p) :
    ∃ c : AdmissibleRadialCurve R x y,
      (∀ t ∈ Icc (0 : ℝ) 1, turn n R p ≤ ‖c.γ t‖) ∧ radialLen n c.γ c.γ' = rayTime n R p := by
  obtain ⟨hm, -, -, -⟩ := rho_strictMono_and_linear_lower hR hρd hρ'c hρ'pos
  obtain ⟨hrp, hρrp, hAi, hTi, -, hApos⟩ :=
    smooth_herglotz_integrability hR hn hρd hρ'c hρ'pos hp
  set r_p := turn n R p with hrpdef
  set Φ := rayAngle n R p / 2 with hΦdef
  have hΦI : Φ ∈ Ioo 0 (π / 2) := ⟨by linarith, by linarith⟩
  obtain ⟨e₁, e₂, he₁, he₂, he₁₂, hx_eq, hy_eq⟩ :=
    exists_orthonormal_span_of_angle hR hx hy hΦI (by rw [hang, hΦdef]; ring)
  have hcE := rhoE_continuous hR.le hn
  set f_ψ : ℝ → ℝ := fun s => p / (s * √(rhoE n R s ^ 2 - p ^ 2)) with hfψdef
  set ψ : ℝ → ℝ := fun r => ∫ s in r_p..r, f_ψ s with hψdef
  have hψ_0 : ψ r_p = 0 := intervalIntegral.integral_same
  have hp0 : 0 < p := hp.1
  have hψ_R : ψ R = Φ := by
    dsimp only [ψ]
    rw [intervalIntegral.integral_of_le hrp.2.le, integral_Ioc_eq_integral_Ioo, hΦdef,
      rayAngle, setIntegral_rhoE hR.le hp.1.le (fun r x => 1 / (r * √(x ^ 2 - p ^ 2)))]
    have hmul : (2 * p * ∫ r in Ioo r_p R, 1 / (r * √(rhoE n R r ^ 2 - p ^ 2))) / 2 =
        ∫ r in Ioo r_p R, p / (r * √(rhoE n R r ^ 2 - p ^ 2)) := by
      rw [show 2 * p * (∫ r in Ioo r_p R, 1 / (r * √(rhoE n R r ^ 2 - p ^ 2))) / 2 =
        p * ∫ r in Ioo r_p R, 1 / (r * √(rhoE n R r ^ 2 - p ^ 2)) by ring,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun r _ => by ring
    rw [hmul]
  have hfψ_cont : ContinuousOn f_ψ (Ioi r_p) := by
    refine continuousOn_const.div (continuousOn_id.mul
      (((hcE.pow 2).sub continuous_const).sqrt.continuousOn)) fun s hs => ?_
    have hs0 : 0 < s := hrp.1.trans hs
    have hρgt : p < rhoE n R s := by
      rcases le_or_gt s R with hle | hgt
      · rw [rhoE_eq ⟨hs0.le, hle⟩, ← hρrp]
        exact hm ⟨hrp.1.le, hrp.2.le⟩ ⟨hs0.le, hle⟩ hs
      · rw [rhoE, min_eq_left hgt.le, max_eq_right hR.le]
        exact hp.2
    have hsq : 0 < √(rhoE n R s ^ 2 - p ^ 2) := sqrt_pos.2 (by nlinarith [hp.1])
    positivity
  have hψ_cont : ContinuousOn ψ (Icc r_p R) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := r_p) (b := R)
      (f := f_ψ) (by rw [uIcc_of_le hrp.2.le, integrableOn_Icc_iff_integrableOn_Ioc]; exact hAi)
    rwa [uIcc_of_le hrp.2.le] at h1
  have hψ_deriv : ∀ r ∈ Ioc r_p R, HasDerivAt ψ (f_ψ r) r := by
    intro r hr
    have hint_r : IntervalIntegrable f_ψ volume r_p r :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1.le).2
        (hAi.mono_set (Ioc_subset_Ioc_right hr.2))
    exact intervalIntegral.integral_hasDerivAt_right hint_r
      (hfψ_cont.stronglyMeasurableAtFilter isOpen_Ioi r hr.1)
      (hfψ_cont.continuousAt (Ioi_mem_nhds hr.1))
  have hfψ_pos : ∀ r ∈ Ioc r_p R, 0 < f_ψ r := by
    intro r hr
    have hr0 : 0 < r := hrp.1.trans hr.1
    have hrI : r ∈ Icc 0 R := ⟨hr0.le, hr.2⟩
    have hρgt : p < rho n r := by rw [← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ hrI hr.1
    have hsq : 0 < √(rhoE n R r ^ 2 - p ^ 2) := by
      rw [rhoE_eq hrI]; exact sqrt_pos.2 (by nlinarith [hp.1])
    simp only [hfψdef]; positivity
  have hψ_mono : StrictMonoOn ψ (Icc r_p R) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := f_ψ) (convex_Icc r_p R) hψ_cont ?_ ?_
    · intro r hr; rw [interior_Icc] at hr
      exact (hψ_deriv r ⟨hr.1, hr.2.le⟩).hasDerivWithinAt
    · intro r hr; rw [interior_Icc] at hr
      exact hfψ_pos r ⟨hr.1, hr.2.le⟩
  obtain ⟨r_rad, hr_mem, hrr_inv, hr_mono, hr_cont⟩ :=
    exists_strictMono_inv hrp.2.le hψ_cont hψ_mono
  rw [hψ_0, hψ_R] at hr_mem hr_mono hr_cont
  have hr_0 : r_rad 0 = r_p := by rw [← hψ_0]; exact hrr_inv r_p ⟨le_rfl, hrp.2.le⟩
  have hr_Φ : r_rad Φ = R := by rw [← hψ_R]; exact hrr_inv R ⟨hrp.2.le, le_rfl⟩
  set g_rad : ℝ → ℝ := fun r => r * √(rhoE n R r ^ 2 - p ^ 2) / p with hgraddef
  have hgrad_cont : Continuous g_rad := by
    unfold g_rad; fun_prop
  have hgrad_0 : g_rad r_p = 0 := by
    simp [hgraddef, rhoE_eq ⟨hrp.1.le, hrp.2.le⟩, hρrp]
  have hr_deriv : ∀ β ∈ Icc 0 Φ, HasDerivWithinAt r_rad (g_rad (r_rad β)) (Icc 0 Φ) β := by
    intro β hβ
    rcases eq_or_lt_of_le hβ.1 with rfl | hβ0
    · -- Derivative at `β = 0`: `(r_rad β' - r_p) / β' → 0` by squeeze
      rw [hr_0, hgrad_0, hasDerivWithinAt_iff_tendsto_slope]
      have hset : Icc (0 : ℝ) Φ \ {0} = Ioc 0 Φ := by
        ext x; simp only [Set.mem_sdiff, mem_Icc, mem_singleton_iff, mem_Ioc]
        exact ⟨fun ⟨⟨h1, h2⟩, hne⟩ => ⟨lt_of_le_of_ne h1 (Ne.symm hne), h2⟩,
          fun ⟨h1, h2⟩ => ⟨⟨h1.le, h2⟩, h1.ne'⟩⟩
      rw [hset]
      have hup_tendsto : Tendsto
          (fun b => R * √(rhoE n R (r_rad b) ^ 2 - p ^ 2) / p) (𝓝[Ioc 0 Φ] 0) (𝓝 0) := by
        have h1 : Tendsto (fun b => R * √(rhoE n R (r_rad b) ^ 2 - p ^ 2) / p)
            (𝓝[Icc 0 Φ] 0) (𝓝 (R * √(rhoE n R (r_rad 0) ^ 2 - p ^ 2) / p)) := by
          have h2 : Continuous fun r => R * √(rhoE n R r ^ 2 - p ^ 2) / p := by fun_prop
          exact h2.continuousAt.comp_continuousWithinAt (hr_cont 0 ⟨le_rfl, hΦI.1.le⟩)
        have hval : R * √(rhoE n R (r_rad 0) ^ 2 - p ^ 2) / p = 0 := by
          rw [hr_0, rhoE_eq ⟨hrp.1.le, hrp.2.le⟩, hρrp]; simp
        rw [hval] at h1
        exact h1.mono_left (nhdsWithin_mono 0 Ioc_subset_Icc_self)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_tendsto ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with b hb
        rw [slope_def_field, sub_zero, hr_0]
        exact div_nonneg (sub_nonneg.2 (hr_mem b (Ioc_subset_Icc_self hb)).1.1) hb.1.le
      · filter_upwards [self_mem_nhdsWithin] with b hb
        rw [slope_def_field, sub_zero, hr_0]
        set r := r_rad b with hrdef
        have hrI' : r ∈ Icc r_p R := (hr_mem b (Ioc_subset_Icc_self hb)).1
        have hrgt : r_p < r := by
          rw [← hr_0]; exact hr_mono ⟨le_rfl, hΦI.1.le⟩ (Ioc_subset_Icc_self hb) hb.1
        have hψb : ψ r = b := (hr_mem b (Ioc_subset_Icc_self hb)).2
        have hρgt : p < rho n r := by
          rw [← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ ⟨(hrp.1.trans hrgt).le, hrI'.2⟩ hrgt
        have hsq_pos : 0 < √(rhoE n R r ^ 2 - p ^ 2) := by
          rw [rhoE_eq ⟨(hrp.1.trans hrgt).le, hrI'.2⟩]; exact sqrt_pos.2 (by nlinarith [hp.1])
        have hlow : (r - r_p) * (p / (R * √(rhoE n R r ^ 2 - p ^ 2))) ≤ b := by
          rw [← hψb]
          dsimp only [ψ]
          rw [intervalIntegral.integral_of_le hrgt.le, integral_Ioc_eq_integral_Ioo]
          have hint_r : IntegrableOn f_ψ (Ioo r_p r) :=
            hAi.mono_set (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hrI'.2))
          calc (r - r_p) * (p / (R * √(rhoE n R r ^ 2 - p ^ 2)))
              = ∫ _ in Ioo r_p r, p / (R * √(rhoE n R r ^ 2 - p ^ 2)) := by
                  rw [setIntegral_const, Real.volume_real_Ioo_of_le hrgt.le, smul_eq_mul]
            _ ≤ ∫ s in Ioo r_p r, f_ψ s := by
                  refine setIntegral_mono_on (integrableOn_const (by simp)) hint_r
                    measurableSet_Ioo fun s hs => ?_
                  have hs0 : 0 < s := hrp.1.trans hs.1
                  have hsI : s ∈ Icc 0 R := ⟨hs0.le, hs.2.le.trans hrI'.2⟩
                  have hρsgt : p < rho n s := by
                    rw [← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ hsI hs.1
                  have hρsle : rho n s ≤ rho n r :=
                    hm.monotoneOn hsI ⟨(hrp.1.trans hrgt).le, hrI'.2⟩ hs.2.le
                  have hs_sq : 0 < √(rhoE n R s ^ 2 - p ^ 2) := by
                    rw [rhoE_eq hsI]; exact sqrt_pos.2 (by nlinarith [hp.1])
                  have hrt_le : √(rhoE n R s ^ 2 - p ^ 2) ≤ √(rhoE n R r ^ 2 - p ^ 2) := by
                    rw [rhoE_eq hsI, rhoE_eq ⟨(hrp.1.trans hrgt).le, hrI'.2⟩]
                    exact sqrt_le_sqrt (by nlinarith [hp.1])
                  simp only [hfψdef]
                  exact div_le_div_of_nonneg_left hp.1.le (by positivity)
                    (mul_le_mul (hs.2.le.trans hrI'.2) hrt_le hs_sq.le hR.le)
        rw [div_le_iff₀ hb.1]
        have hmul := mul_le_mul_of_nonneg_right hlow
          (show 0 ≤ R * √(rhoE n R r ^ 2 - p ^ 2) / p by positivity)
        calc r - r_p = (r - r_p) * (p / (R * √(rhoE n R r ^ 2 - p ^ 2))) *
              (R * √(rhoE n R r ^ 2 - p ^ 2) / p) := by field_simp [hR.ne', hp0.ne', hsq_pos.ne']
          _ ≤ b * (R * √(rhoE n R r ^ 2 - p ^ 2) / p) := hmul
          _ = R * √(rhoE n R r ^ 2 - p ^ 2) / p * b := mul_comm _ _
    · -- Derivative at `β ∈ (0, Φ]` by inverse slope
      set r := r_rad β with hrdef
      have hrI' : r ∈ Icc r_p R := (hr_mem β hβ).1
      have hrgt : r_p < r := by
        rw [← hr_0]; exact hr_mono ⟨le_rfl, hΦI.1.le⟩ hβ hβ0
      have hψd := hψ_deriv r ⟨hrgt, hrI'.2⟩
      have hfpos := hfψ_pos r ⟨hrgt, hrI'.2⟩
      have hinv_eq : (f_ψ r)⁻¹ = g_rad r := by
        simp only [hfψdef, hgraddef]; field_simp
      rw [← hinv_eq, hasDerivWithinAt_iff_tendsto_slope]
      have ht_r : Tendsto r_rad (𝓝[Icc 0 Φ \ {β}] β) (𝓝[≠] r) := by
        refine tendsto_nhdsWithin_iff.2 ⟨(hr_cont β hβ).mono_left
          (nhdsWithin_mono β sdiff_subset), ?_⟩
        filter_upwards [self_mem_nhdsWithin] with b hb
        exact fun h => hb.2 (hr_mono.injOn hb.1 hβ h)
      have hcomp := (hψd.tendsto_slope.comp ht_r).inv₀ hfpos.ne'
      refine hcomp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with b hb
      simp only [Function.comp_apply, slope_def_field, (hr_mem b hb.1).2, hrdef,
        (hr_mem β hβ).2, inv_div]
  -- Even extension `R_sym` on `[-Φ, Φ]`
  set R_sym : ℝ → ℝ := fun a => r_rad |a| with hRsymdef
  set R_sym' : ℝ → ℝ := fun a => if 0 ≤ a then g_rad (r_rad a) else -g_rad (r_rad (-a))
    with hRsym'def
  have hRsym'_cont : ContinuousOn R_sym' (Icc (-Φ) Φ) := by
    have hR_pos : ContinuousOn R_sym' (Icc 0 Φ) :=
      (hgrad_cont.comp_continuousOn hr_cont).congr fun a ha => by
        dsimp only [R_sym']; rw [ite_eq_left ha.1]; rfl
    have hR_neg : ContinuousOn R_sym' (Icc (-Φ) 0) := by
      have h1 : ContinuousOn (fun a => -g_rad (r_rad (-a))) (Icc (-Φ) 0) :=
        (hgrad_cont.comp_continuousOn (hr_cont.comp continuousOn_neg
          fun a (ha : a ∈ Icc (-Φ) 0) => ⟨neg_nonneg.2 ha.2, neg_le.2 ha.1⟩)).neg
      refine h1.congr fun a ha => ?_
      dsimp only [R_sym']
      rcases eq_or_lt_of_le ha.2 with rfl | hlt
      · simp [hr_0, hgrad_0]
      · rw [ite_eq_right (not_le.2 hlt)]
    intro a ha
    rw [← Icc_union_Icc_eq_Icc (neg_nonpos.2 hΦI.1.le) hΦI.1.le]
    rcases lt_trichotomy a 0 with hlt | rfl | hgt
    · have hnhds : Icc (-Φ) 0 ∈ 𝓝[Icc (-Φ) 0 ∪ Icc 0 Φ] a :=
        mem_nhdsWithin.2 ⟨Iio 0, isOpen_Iio, hlt, fun x hx =>
          ⟨by rw [Icc_union_Icc_eq_Icc (neg_nonpos.2 hΦI.1.le) hΦI.1.le] at hx; exact hx.2.1,
            hx.1.le⟩⟩
      exact (hR_neg a ⟨ha.1, hlt.le⟩).mono_of_mem_nhdsWithin hnhds
    · exact (hR_neg 0 ⟨neg_nonpos.2 hΦI.1.le, le_rfl⟩).union (hR_pos 0 ⟨le_rfl, hΦI.1.le⟩)
    · have hnhds : Icc 0 Φ ∈ 𝓝[Icc (-Φ) 0 ∪ Icc 0 Φ] a :=
        mem_nhdsWithin.2 ⟨Ioi 0, isOpen_Ioi, hgt, fun x hx =>
          ⟨hx.1.le, by
            rw [Icc_union_Icc_eq_Icc (neg_nonpos.2 hΦI.1.le) hΦI.1.le] at hx; exact hx.2.2⟩⟩
      exact (hR_pos a ⟨hgt.le, ha.2⟩).mono_of_mem_nhdsWithin hnhds
  have hRsym_deriv : ∀ a ∈ Icc (-Φ) Φ, HasDerivWithinAt R_sym (R_sym' a) (Icc (-Φ) Φ) a := by
    intro a ha
    rcases lt_trichotomy a 0 with hneg | rfl | hpos
    · have hnhds : Icc (-Φ) 0 ∈ 𝓝[Icc (-Φ) Φ] a :=
        mem_nhdsWithin.2 ⟨Iio 0, isOpen_Iio, hneg, fun x hx => ⟨hx.2.1, hx.1.le⟩⟩
      have heq : EqOn R_sym (fun x => r_rad (-x)) (Icc (-Φ) 0) := fun x hx => by
        simp [hRsymdef, abs_of_nonpos hx.2]
      have hd1 : HasDerivWithinAt (fun x => r_rad (-x)) (g_rad (r_rad (-a)) * (-1))
          (Icc (-Φ) 0) a :=
        (hr_deriv (-a) ⟨neg_nonneg.2 hneg.le, neg_le.2 ha.1⟩).comp a
          (hasDerivAt_neg a).hasDerivWithinAt
          (fun x hx => ⟨neg_nonneg.2 hx.2, neg_le.2 hx.1⟩)
      have hd2 : HasDerivWithinAt R_sym (-g_rad (r_rad (-a))) (Icc (-Φ) 0) a := by
        have := hd1.congr heq (heq ⟨ha.1, hneg.le⟩)
        simpa using this
      dsimp only [R_sym']
      rw [ite_eq_right (not_le.2 hneg)]
      exact hd2.mono_of_mem_nhdsWithin hnhds
    · have hdR : HasDerivWithinAt R_sym 0 (Icc 0 Φ) 0 := by
        have h1 := hr_deriv 0 ⟨le_rfl, hΦI.1.le⟩
        rw [hr_0, hgrad_0] at h1
        exact h1.congr (fun x hx => by simp [hRsymdef, abs_of_nonneg hx.1]) (by simp [hRsymdef])
      have hdL : HasDerivWithinAt R_sym 0 (Icc (-Φ) 0) 0 := by
        have hneg0 : HasDerivWithinAt (fun x : ℝ => -x) (-1) (Icc (-Φ) 0) 0 :=
          (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt
        have h1 : HasDerivWithinAt (fun x => r_rad (-x)) (g_rad (r_rad (-0)) * (-1))
            (Icc (-Φ) 0) 0 :=
          (hr_deriv (-0) (by rw [neg_zero]; exact ⟨le_rfl, hΦI.1.le⟩)).comp (0 : ℝ) hneg0
            (fun x hx => ⟨neg_nonneg.2 hx.2, neg_le.2 hx.1⟩)
        rw [neg_zero, hr_0, hgrad_0, zero_mul] at h1
        exact h1.congr (fun x hx => by dsimp only [R_sym]; rw [abs_of_nonpos hx.2])
          (by dsimp only [R_sym]; rw [abs_zero, neg_zero])
      have hunion := hdL.union hdR
      rw [Icc_union_Icc_eq_Icc (neg_nonpos.2 hΦI.1.le) hΦI.1.le] at hunion
      dsimp only [R_sym']
      rw [ite_eq_left le_rfl, hr_0, hgrad_0]
      exact hunion
    · have hnhds : Icc 0 Φ ∈ 𝓝[Icc (-Φ) Φ] a :=
        mem_nhdsWithin.2 ⟨Ioi 0, isOpen_Ioi, hpos, fun x hx => ⟨hx.1.le, hx.2.2⟩⟩
      have hd1 : HasDerivWithinAt R_sym (g_rad (r_rad a)) (Icc 0 Φ) a :=
        (hr_deriv a ⟨hpos.le, ha.2⟩).congr
          (fun x hx => by dsimp only [R_sym]; rw [abs_of_nonneg hx.1])
          (by dsimp only [R_sym]; rw [abs_of_nonneg hpos.le])
      dsimp only [R_sym']
      rw [ite_eq_left hpos.le]
      exact hd1.mono_of_mem_nhdsWithin hnhds
  -- Construct the `C¹` curve `γ` on `[0, 1]`
  set α : ℝ → ℝ := fun t => (2 * t - 1) * Φ with hαdef
  set u_dir : ℝ → V := fun a => Real.cos a • e₁ + Real.sin a • e₂ with hudirdef
  set w_dir : ℝ → V := fun a => (-Real.sin a) • e₁ + Real.cos a • e₂ with hwdirdef
  have hα_mem : ∀ t ∈ Icc (0 : ℝ) 1, α t ∈ Icc (-Φ) Φ := fun t ht => by
    simp only [hαdef]; exact ⟨by nlinarith [ht.1, hΦI.1], by nlinarith [ht.2, hΦI.1]⟩
  have hu_norm : ∀ a : ℝ, ‖u_dir a‖ = 1 := fun a => by
    have hsq : ‖u_dir a‖ ^ 2 = 1 := by
      rw [hudirdef, norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        he₁, he₂, he₁₂, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
      linarith [Real.sin_sq_add_cos_sq a]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
  have hw_norm : ∀ a : ℝ, ‖w_dir a‖ = 1 := fun a => by
    have hsq : ‖w_dir a‖ ^ 2 = 1 := by
      rw [hwdirdef, norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        he₁, he₂, he₁₂, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
      linarith [Real.sin_sq_add_cos_sq a]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
  have huw_orth : ∀ a : ℝ, inner ℝ (u_dir a) (w_dir a) = 0 := fun a => by
    have he₂₁ : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm, he₁₂]
    rw [hudirdef, hwdirdef, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      he₁, he₂, he₁₂, he₂₁]
    simp only [conj_trivial]; ring
  set γ : ℝ → V := fun t => R_sym (α t) • u_dir (α t)
  set γ' : ℝ → V := fun t => (2 * Φ) • (R_sym' (α t) • u_dir (α t) + R_sym (α t) • w_dir (α t))
  let hc_adm : AdmissibleRadialCurve R x y := {
    γ := γ
    γ' := γ'
    hasDeriv := fun t ht => by
      have hαd : HasDerivAt α (2 * Φ) t := by
        have := (((hasDerivAt_id' t).const_mul 2).sub_const 1).mul_const Φ
        convert this using 1; ring
      have hud : ∀ a : ℝ, HasDerivAt u_dir (w_dir a) a := fun a =>
        ((Real.hasDerivAt_cos a).smul_const e₁).add ((Real.hasDerivAt_sin a).smul_const e₂)
      have hprod : HasDerivWithinAt (fun a => R_sym a • u_dir a)
          (R_sym' (α t) • u_dir (α t) + R_sym (α t) • w_dir (α t)) (Icc (-Φ) Φ) (α t) := by
        rw [add_comm]
        exact (hRsym_deriv (α t) (hα_mem t ht)).smul (hud (α t)).hasDerivWithinAt
      exact hprod.scomp t hαd.hasDerivWithinAt (fun s hs => hα_mem s hs)
    cont_deriv := by
      have hαc : ContinuousOn α (Icc 0 1) := by unfold α; fun_prop
      have hRsym_c : ContinuousOn R_sym (Icc (-Φ) Φ) :=
        hr_cont.comp continuous_abs.continuousOn fun a ha => ⟨abs_nonneg a, abs_le.2 ha⟩
      have hu_c : Continuous u_dir := by unfold u_dir; fun_prop
      have hw_c : Continuous w_dir := by unfold w_dir; fun_prop
      exact continuousOn_const.smul
        (((hRsym'_cont.comp hαc hα_mem).smul (hu_c.continuousOn.comp hαc (mapsTo_univ _ _))).add
          ((hRsym_c.comp hαc hα_mem).smul (hw_c.continuousOn.comp hαc (mapsTo_univ _ _))))
    in_ball := fun t ht => by
      have hmem := (hr_mem |α t| ⟨abs_nonneg _, abs_le.2 (hα_mem t ht)⟩).1
      have hnormγ : ‖γ t‖ = R_sym (α t) := by
        change ‖R_sym (α t) • u_dir (α t)‖ = R_sym (α t)
        rw [norm_smul, hu_norm, mul_one, Real.norm_of_nonneg (hrp.1.le.trans hmem.1)]
      rw [hnormγ]
      exact hmem.2
    start_eq := by
      change R_sym (α 0) • u_dir (α 0) = x
      rw [show α 0 = -Φ by simp [hαdef]]
      dsimp only [R_sym, u_dir]
      rw [abs_neg, abs_of_pos hΦI.1, hr_Φ]
      exact hx_eq.symm
    end_eq := by
      change R_sym (α 1) • u_dir (α 1) = y
      rw [show α 1 = Φ by simp [hαdef]; ring]
      dsimp only [R_sym, u_dir]
      rw [abs_of_pos hΦI.1, hr_Φ]
      exact hy_eq.symm
  }
  refine ⟨hc_adm, fun t ht => ?_, ?_⟩
  · have hmem := (hr_mem |α t| ⟨abs_nonneg _, abs_le.2 (hα_mem t ht)⟩).1
    have hnormγ : ‖γ t‖ = R_sym (α t) := by
      change ‖R_sym (α t) • u_dir (α t)‖ = R_sym (α t)
      rw [norm_smul, hu_norm, mul_one, Real.norm_of_nonneg (hrp.1.le.trans hmem.1)]
    change turn n R p ≤ ‖γ t‖
    rw [hnormγ]; exact hmem.1
  -- Compute `radialLen n γ γ' = rayTime n R p`
  have hspeed : ∀ t ∈ Icc (0 : ℝ) 1,
      n ‖γ t‖ * ‖γ' t‖ = (rhoE n R (r_rad |α t|) ^ 2 / p) * (2 * Φ) := by
    intro t ht
    set a := α t
    have haI : a ∈ Icc (-Φ) Φ := hα_mem t ht
    have hmem := (hr_mem |a| ⟨abs_nonneg _, abs_le.2 haI⟩).1
    have hr0 : 0 < R_sym a := hrp.1.trans_le hmem.1
    have hrI : R_sym a ∈ Icc 0 R := ⟨hr0.le, hmem.2⟩
    have hnormγ : ‖γ t‖ = R_sym a := by
      change ‖R_sym a • u_dir a‖ = R_sym a
      rw [norm_smul, hu_norm, mul_one, Real.norm_of_nonneg hr0.le]
    have hR'sq : R_sym' a ^ 2 = (R_sym a) ^ 2 * (rhoE n R (R_sym a) ^ 2 - p ^ 2) / p ^ 2 := by
      have hρge : p ^ 2 ≤ rhoE n R (R_sym a) ^ 2 := by
        rw [rhoE_eq hrI]
        have h1 : p ≤ rho n (R_sym a) := by
          rw [← hρrp]; exact hm.monotoneOn ⟨hrp.1.le, hrp.2.le⟩ hrI hmem.1
        nlinarith [hp.1]
      have hgsq : g_rad (R_sym a) ^ 2 =
          (R_sym a) ^ 2 * (rhoE n R (R_sym a) ^ 2 - p ^ 2) / p ^ 2 := by
        dsimp only [g_rad]; rw [div_pow, mul_pow, sq_sqrt (sub_nonneg.2 hρge)]
      by_cases h0 : 0 ≤ a
      · dsimp only [R_sym']
        rw [ite_eq_left h0]
        simpa [hRsymdef, abs_of_nonneg h0] using hgsq
      · dsimp only [R_sym']
        rw [ite_eq_right h0, neg_sq]
        simpa [hRsymdef, abs_of_neg (lt_of_not_ge h0)] using hgsq
    have hsum_sq : R_sym' a ^ 2 + R_sym a ^ 2 = (R_sym a * rhoE n R (R_sym a) / p) ^ 2 := by
      rw [hR'sq]; field_simp [hp0.ne']; ring
    have hρpos : 0 < rhoE n R (R_sym a) := by
      rw [rhoE_eq hrI]
      have := hm ⟨le_rfl, hR.le⟩ hrI hr0; rwa [rho_zero] at this
    have hvec_norm : ‖R_sym' a • u_dir a + R_sym a • w_dir a‖ =
        R_sym a * rhoE n R (R_sym a) / p := by
      have hsq : ‖R_sym' a • u_dir a + R_sym a • w_dir a‖ ^ 2 =
          (R_sym a * rhoE n R (R_sym a) / p) ^ 2 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
          hu_norm, hw_norm, huw_orth, Real.norm_eq_abs, Real.norm_eq_abs]
        simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
        exact hsum_sq
      exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
    have hγ'_norm : ‖γ' t‖ = (2 * Φ) * (R_sym a * rhoE n R (R_sym a) / p) := by
      change ‖(2 * Φ) • (R_sym' a • u_dir a + R_sym a • w_dir a)‖ = _
      rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ 2 * Φ by linarith [hΦI.1]), hvec_norm]
    have hn_eq : n (R_sym a) = rhoE n R (R_sym a) / R_sym a := by
      rw [rhoE_eq hrI, rho, mul_div_cancel_left₀ _ hr0.ne']
    rw [hnormγ, hγ'_norm, hn_eq]
    dsimp only [R_sym] at hr0 ⊢
    field_simp [hr0.ne', hp0.ne']
  change radialLen n γ γ' = rayTime n R p
  rw [radialLen]
  have hlen1 : ∫ t in (0 : ℝ)..1, n ‖γ t‖ * ‖γ' t‖ =
      ∫ t in (0 : ℝ)..1, ((fun a => rhoE n R (r_rad |a|) ^ 2 / p) ∘ α) t * (2 * Φ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    exact hspeed t ht
  rw [hlen1]
  have hsub1 := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := α) (f' := fun _ => 2 * Φ) (g := fun a => rhoE n R (r_rad |a|) ^ 2 / p)
    (a := 0) (b := 1) (by unfold α; fun_prop)
    (fun t _ => by
      have := (((hasDerivAt_id' t).const_mul 2).sub_const 1).mul_const Φ
      convert this using 1; ring)
    (fun _ _ => by linarith [hΦI.1])
  rw [hsub1, show α 0 = -Φ by simp [hαdef], show α 1 = Φ by simp [hαdef]; ring]
  -- Split `[-Φ, Φ]` at `0` using even symmetry
  have hGcont : ContinuousOn (fun a => rhoE n R (r_rad |a|) ^ 2 / p) (Icc (-Φ) Φ) := by
    have h1 : ContinuousOn (fun a => r_rad |a|) (Icc (-Φ) Φ) :=
      hr_cont.comp continuous_abs.continuousOn fun a ha => ⟨abs_nonneg a, abs_le.2 ha⟩
    exact ((hcE.continuousOn.comp h1 (mapsTo_univ _ _)).pow 2).div_const p
  have hiL : IntervalIntegrable (fun a => rhoE n R (r_rad |a|) ^ 2 / p) volume (-Φ) 0 :=
    (hGcont.mono (Icc_subset_Icc_right hΦI.1.le)).intervalIntegrable_of_Icc (neg_nonpos.2 hΦI.1.le)
  have hiR : IntervalIntegrable (fun a => rhoE n R (r_rad |a|) ^ 2 / p) volume 0 Φ :=
    (hGcont.mono (Icc_subset_Icc_left (neg_nonpos.2 hΦI.1.le))).intervalIntegrable_of_Icc hΦI.1.le
  rw [← intervalIntegral.integral_add_adjacent_intervals hiL hiR]
  have heven : ∫ a in (-Φ)..0, rhoE n R (r_rad |a|) ^ 2 / p =
      ∫ a in (0 : ℝ)..Φ, rhoE n R (r_rad a) ^ 2 / p := by
    have h1 : ∫ a in (-Φ)..0, rhoE n R (r_rad |a|) ^ 2 / p =
        -(∫ a in (-Φ)..0, ((fun u => rhoE n R (r_rad u) ^ 2 / p) ∘ fun a => -a) a * (-1)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun a ha => ?_
      rw [uIcc_of_le (neg_nonpos.2 hΦI.1.le)] at ha
      simp [abs_of_nonpos ha.2]
    rw [h1]
    have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
      (f := fun a : ℝ => -a) (f' := fun _ => -1) (g := fun u => rhoE n R (r_rad u) ^ 2 / p)
      (a := -Φ) (b := 0) (by fun_prop) (fun x _ => hasDerivAt_neg x) (fun _ _ => by norm_num)
    rw [hsub, neg_neg, neg_zero, intervalIntegral.integral_symm, neg_neg]
  have hright_eq : ∫ a in (0 : ℝ)..Φ, rhoE n R (r_rad |a|) ^ 2 / p =
      ∫ a in (0 : ℝ)..Φ, rhoE n R (r_rad a) ^ 2 / p := by
    refine intervalIntegral.integral_congr fun a ha => ?_
    rw [uIcc_of_le hΦI.1.le] at ha; rw [abs_of_nonneg ha.1]
  rw [heven, hright_eq, ← two_mul]
  -- Substitute `a = ψ(r)` via `integral_comp_mul_deriv_of_deriv_nonneg` directly on `[r_p, R]`
  have hsub2 := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := ψ) (f' := f_ψ) (g := fun a => rhoE n R (r_rad a) ^ 2 / p)
    (a := r_p) (b := R) (by rw [uIcc_of_le hrp.2.le]; exact hψ_cont)
    (fun r hr => by
      rw [min_eq_left hrp.2.le, max_eq_right hrp.2.le] at hr
      exact hψ_deriv r ⟨hr.1, hr.2.le⟩)
    (fun r hr => by
      rw [min_eq_left hrp.2.le, max_eq_right hrp.2.le] at hr
      exact (hfψ_pos r ⟨hr.1, hr.2.le⟩).le)
  rw [hψ_0, hψ_R] at hsub2
  rw [← hsub2, intervalIntegral.integral_of_le hrp.2.le, integral_Ioc_eq_integral_Ioo,
    rayTime, setIntegral_rhoE hR.le hp.1.le (fun r x => x ^ 2 / (r * √(x ^ 2 - p ^ 2)))]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  simp only [Function.comp_apply, hrr_inv r ⟨hr.1.le, hr.2.le⟩, hfψdef]
  field_simp

/-! ## Realization above a slow band -/

/-- **Shell rays realize the boundary distance above a slow band.** For an outer-shell Herglotz
medium on `[rs, R]` with `ρ(rs) ≤ ρ(r)` on a band `[rw, rs]` (`0 < rw`), a shell ray parameter
`p ∈ (ρ(rs), ρ(R))` with `rayAngle p < π` and `rayTime p ≤ 2 ∫_{rw}^R n`, and boundary points at
angle `rayAngle p`: `radialBdryDist n R x y = rayTime n R p`. -/
theorem radialBdryDist_eq_rayTime_of_waveguide {n : ℝ → ℝ} {rw rs R p : ℝ} {x y : V}
    (hrw : 0 < rw) (hrws : rw ≤ rs) (hrR : rs < R) (h : IsOuterShellHerglotzRadial n rs R)
    (hband : ∀ r ∈ Icc rw rs, rho n rs ≤ rho n r)
    (hp : p ∈ Ioo (rho n rs) (rho n R)) (hπ : rayAngle n R p < π)
    (hdeep : rayTime n R p ≤ 2 * (∫ s in rw..R, n s))
    (hx : ‖x‖ = R) (hy : ‖y‖ = R) (hang : angle x y = rayAngle n R p) :
    radialBdryDist n R x y = rayTime n R p := by
  have hr0 : 0 < rs := hrw.trans_le hrws
  obtain ⟨ρ', hρd, hρ'c, hρ'pos⟩ := h.exists_rho_deriv
  set nExt := outerShellExt n ρ' rs
  have hR : 0 < R := hr0.trans hrR
  have hnExt_c := outerShellExt_continuousOn hr0 hrR h.cont h.n_rstar_pos
    (hρ'pos rs ⟨le_rfl, hrR.le⟩)
  have hρExt_d := outerShellExt_hasDerivWithinAt hr0 hrR h.n_rstar_pos hρd hρ'pos
  have hρExt'c := outerShellExtDeriv_continuousOn hr0 hrR hρ'c h.n_rstar_pos
    (hρ'pos rs ⟨le_rfl, hrR.le⟩)
  have hρExt'p := outerShellExtDeriv_pos hr0 h.n_rstar_pos hρ'pos hrR
  have hP_eq : rho nExt R = rho n R := rho_outerShellExt_eq_of_ge n ρ' hrR.le
  obtain ⟨hA_eq, hT_eq, -, -⟩ := outerShellExt_rayData_eq hr0 hrR h hρd hρ'c hρ'pos hp
  have hp' : p ∈ Ioo 0 (rho nExt R) := ⟨(h.rho_rstar_pos hr0).trans hp.1, hP_eq.symm ▸ hp.2⟩
  obtain ⟨c, hge, hlen_ext⟩ := exists_clairaut_curve_ge_turn hR hnExt_c hρExt_d hρExt'c hρExt'p
    hp' (hA_eq.symm ▸ hπ) hx hy (hA_eq.symm ▸ hang)
  rw [hT_eq] at hlen_ext
  obtain ⟨hturnI, -, hturn_eq⟩ := outerShell_turn_eq hr0 hrR h hρd hρ'c hρ'pos hp
  have hstay : ∀ t ∈ Icc (0 : ℝ) 1, rs ≤ ‖c.γ t‖ := fun t ht => by
    have := hge t ht; rw [hturn_eq] at this; exact hturnI.1.le.trans this
  have hlen_n : radialLen n c.γ c.γ' = rayTime n R p := by
    rw [← hlen_ext]
    dsimp only [radialLen]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    rw [outerShellExt_eq_of_ge n ρ' (hstay t ht)]
  refine le_antisymm ?_ ?_
  · rw [← hlen_n]; exact radialBdryDist_le h.nonneg c
  refine le_radialBdryDist hx.le hy.le fun c' => ?_
  have hγ_c : ContinuousOn c'.γ (Icc 0 1) := fun t ht => (c'.hasDeriv t ht).continuousWithinAt
  obtain ⟨t₀, ht₀, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hγ_c.norm
  set r₀ := ‖c'.γ t₀‖ with hr₀d
  by_cases hA : rs ≤ r₀
  · exact radialLen_ge_rayTime_of_outerShell_curve hr0 hrR h hp hx hy hang c'
      (fun t ht => hA.trans (hmin ht))
  by_cases hB : r₀ ≤ rw
  · exact hdeep.trans (radialLen_ge_twice_radial_integral hrw (hrws.trans_lt hrR) h.cont h.nonneg
      hx hy c' ht₀ hB)
  push Not at hA hB
  have hρs0 : 0 < rho n rs := h.rho_rstar_pos hr0
  have hpρ_on : ∀ r ∈ Icc r₀ R, rho n rs ≤ rho n r := by
    intro r hr
    rcases le_or_gt r rs with hle | hgt
    · exact hband r ⟨hB.le.trans hr.1, hle⟩
    · exact (h.strictMono_shell hr0 hrR).monotoneOn ⟨le_rfl, hrR.le⟩ ⟨hgt.le, hr.2⟩ hgt.le
  have hlb := radialLen_ge_of_rho_ge hR h.cont hρs0 c'.hasDeriv c'.cont_deriv
    (fun t ht => norm_pos_iff.1 ((hrw.trans hB).trans_le (hmin ht))) c'.in_ball
    (by rw [c'.start_eq, hx]) (by rw [c'.end_eq, hy]) ht₀ (fun t ht => hmin ht) hpρ_on
  rw [c'.start_eq, c'.end_eq, hang] at hlb
  have hr₀0 : 0 < r₀ := hrw.trans hB
  have hgc : ContinuousOn (radG n R (rho n rs)) (Icc r₀ R) := by
    have hcE := rhoE_continuous hR.le h.cont
    refine ContinuousOn.div (((hcE.pow 2).sub continuous_const).sqrt.continuousOn)
      continuousOn_id fun s hs => (hr₀0.trans_le hs.1).ne'
  have hi1 : IntervalIntegrable (radG n R (rho n rs)) volume r₀ rs :=
    (hgc.mono (Icc_subset_Icc_right hrR.le)).intervalIntegrable_of_Icc hA.le
  have hi2 : IntervalIntegrable (radG n R (rho n rs)) volume rs R :=
    (hgc.mono (Icc_subset_Icc_left hA.le)).intervalIntegrable_of_Icc hrR.le
  have hnn : 0 ≤ ∫ s in r₀..rs, radG n R (rho n rs) s :=
    intervalIntegral.integral_nonneg hA.le fun s hs =>
      div_nonneg (sqrt_nonneg _) (hr₀0.le.trans hs.1)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2] at hlb
  have hmExt := outerShellExt_strictMono hr0 hrR h.n_rstar_pos hρd hρ'c hρ'pos
  have hturn_q : turn nExt R (rho n rs) = rs := by
    rw [← rho_outerShellExt_eq_of_ge n ρ' le_rfl]
    exact turn_rho_eq hmExt ⟨hr0.le, hrR.le⟩
  have hdelay_eq : 2 * (∫ s in rs..R, radG n R (rho n rs) s) = delayTime nExt R (rho n rs) := by
    unfold delayTime
    rw [hturn_q, intervalIntegral.integral_of_le hrR.le, integral_Ioc_eq_integral_Ioo]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have hsI : s ∈ Icc 0 R := ⟨(hr0.trans hs.1).le, hs.2.le⟩
    rw [radG, rhoE_eq hsI, rho_outerShellExt_eq_of_ge n ρ' hs.1.le]
  have hleg := delayTime_add_mul_ge_rayTime_outerShell hr0 hrR h hρd hρ'c hρ'pos hp
    ⟨le_rfl, (h.rho_rstar_lt_rho_R hr0 hrR).le⟩
  linarith

/-- The realization hypothesis of D17 above a depth `p₀`, from the slow band and the deep-crossing
bound for the rays above `p₀`. -/
theorem realizes_of_waveguide {n : ℝ → ℝ} {rw rs R p₀ : ℝ} (hrw : 0 < rw) (hrws : rw ≤ rs)
    (hrR : rs < R) (h : IsOuterShellHerglotzRadial n rs R)
    (hband : ∀ r ∈ Icc rw rs, rho n rs ≤ rho n r)
    (hp₀ : p₀ ∈ Ioo (rho n rs) (rho n R)) (hπ : rayAngle n R p₀ ≤ π)
    (hdeep : ∀ q ∈ Ioo p₀ (rho n R), rayTime n R q ≤ 2 * (∫ s in rw..R, n s)) :
    ∀ q ∈ Ioo p₀ (rho n R), ∀ x : V, ‖x‖ = R → ∀ y : V, ‖y‖ = R →
      angle x y = rayAngle n R q → radialBdryDist n R x y = rayTime n R q := by
  intro q hq x hx y hy hang
  have hqI : q ∈ Ioo (rho n rs) (rho n R) := ⟨hp₀.1.trans hq.1, hq.2⟩
  exact radialBdryDist_eq_rayTime_of_waveguide hrw hrws hrR h hband hqI
    ((h.angle_strictAnti hp₀ hqI hq.1).trans_le hπ) (hdeep q hq) hx hy hang

/-! ## Outer-shell stability without the realization hypothesis -/

/-- **Outer-shell stability above a slow band, no realization hypothesis.** D17's
`abs_log_le_of_radialBdryDist_outerShell` with `hreal₁, hreal₂` discharged by
`realizes_of_waveguide`: both media have a slow band `[rwᵢ, rsᵢ]` under the shell and the shell
rays above `p₀` beat the crossing below the band. -/
theorem abs_log_le_of_radialBdryDist_waveguide {n₁ n₂ : ℝ → ℝ}
    {rw₁ rw₂ rs₁ rs₂ R r₁ r₂ p₀ M δ : ℝ}
    (e₁ e₂ : V) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : inner ℝ e₁ e₂ = 0)
    (hrw₁ : 0 < rw₁) (hrws₁ : rw₁ ≤ rs₁) (hrs₁R : rs₁ < R)
    (hrw₂ : 0 < rw₂) (hrws₂ : rw₂ ≤ rs₂) (hrs₂R : rs₂ < R)
    (h₁ : IsOuterShellHerglotzRadial n₁ rs₁ R) (h₂ : IsOuterShellHerglotzRadial n₂ rs₂ R)
    (hband₁ : ∀ r ∈ Icc rw₁ rs₁, rho n₁ rs₁ ≤ rho n₁ r)
    (hband₂ : ∀ r ∈ Icc rw₂ rs₂, rho n₂ rs₂ ≤ rho n₂ r)
    (hP : rho n₁ R = rho n₂ R)
    (hp₀₁ : p₀ ∈ Ioo (rho n₁ rs₁) (rho n₁ R)) (hp₀₂ : rho n₂ rs₂ < p₀)
    (hπ₁ : rayAngle n₁ R p₀ ≤ π) (hπ₂ : rayAngle n₂ R p₀ ≤ π)
    (hdeep₁ : ∀ q ∈ Ioo p₀ (rho n₁ R), rayTime n₁ R q ≤ 2 * (∫ s in rw₁..R, n₁ s))
    (hdeep₂ : ∀ q ∈ Ioo p₀ (rho n₂ R), rayTime n₂ R q ≤ 2 * (∫ s in rw₂..R, n₂ s))
    (hM : 0 < M) (hδ : 0 < δ)
    (hsmall : 16 * δ < M * min (rayAngle n₁ R p₀) (rayAngle n₂ R p₀) ^ 2)
    (hL₁ : ∀ q ∈ Ioo p₀ (rho n₁ R), ∀ q' ∈ Ioo p₀ (rho n₁ R),
      |q - q'| ≤ M * |rayAngle n₁ R q - rayAngle n₁ R q'|)
    (hL₂ : ∀ q ∈ Ioo p₀ (rho n₂ R), ∀ q' ∈ Ioo p₀ (rho n₂ R),
      |q - q'| ≤ M * |rayAngle n₂ R q - rayAngle n₂ R q'|)
    (hdist : ∀ x : V, ‖x‖ = R → ∀ y : V, ‖y‖ = R →
      angle x y < min (rayAngle n₁ R p₀) (rayAngle n₂ R p₀) →
      |radialBdryDist n₁ R x y - radialBdryDist n₂ R x y| ≤ δ)
    (hr₁ : r₁ ∈ Ioo rs₁ R) (hr₂ : r₂ ∈ Ioo rs₂ R) (hs : rho n₁ r₁ = rho n₂ r₂)
    (hpr : p₀ < rho n₁ r₁) :
    |Real.log (r₂ / r₁)| ≤ √(2 * (2 * √(M * δ)) / rho n₁ r₁) :=
  abs_log_le_of_radialBdryDist_outerShell e₁ e₂ he₁ he₂ he₁₂ (hrw₁.trans_le hrws₁) hrs₁R
    (hrw₂.trans_le hrws₂) hrs₂R h₁ h₂ hP hp₀₁ hp₀₂ hπ₁ hπ₂ hM hδ hsmall hL₁ hL₂
    (realizes_of_waveguide hrw₁ hrws₁ hrs₁R h₁ hband₁ hp₀₁ hπ₁ hdeep₁)
    (realizes_of_waveguide hrw₂ hrws₂ hrs₂R h₂ hband₂ ⟨hp₀₂, hP ▸ hp₀₁.2⟩ hπ₂ hdeep₂)
    hdist hr₁ hr₂ hs hpr

/-! ## Witness: the Gerver–Markushevich waveguide family -/

/-- D7's family `wgN b` has a slow band `[1, e]` under its shell `[e, 3]`:
`ρ = 1 + b(log r) ≥ 1`. -/
theorem wgN_band {b : ℝ → ℝ} (hb1 : b 1 = 0) (hb : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ b t) :
    ∀ r ∈ Icc 1 (exp 1), rho (wgN b) (exp 1) ≤ rho (wgN b) r := by
  intro r hr
  rw [rho_wgN_e hb1, rho_wgN_mid hr.1 hr.2]
  have hl0 : 0 ≤ Real.log r := Real.log_nonneg hr.1
  have hl1 : Real.log r ≤ 1 := (Real.log_le_log (by linarith [hr.1]) hr.2).trans (Real.log_exp 1).le
  linarith [hb _ ⟨hl0, hl1⟩]

/-- `wgN b ≥ e⁻¹` on `[1, 3]`. -/
theorem wgN_ge_inv_e {b : ℝ → ℝ} (hb : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ b t) {s : ℝ}
    (hs : s ∈ Icc (1 : ℝ) 3) : exp (-1) ≤ wgN b s := by
  unfold wgN
  split_ifs with he
  · rw [max_eq_left hs.1, Real.exp_neg]
    have hl0 : 0 ≤ Real.log s := Real.log_nonneg hs.1
    have hl1 : Real.log s ≤ 1 :=
      (Real.log_le_log (by linarith [hs.1]) he).trans (Real.log_exp 1).le
    have hbs := hb _ ⟨hl0, hl1⟩
    have hs0 : 0 < s := by linarith [hs.1]
    calc (exp 1)⁻¹ ≤ s⁻¹ := inv_anti₀ hs0 he
      _ = 1 / s := (one_div s).symm
      _ ≤ (1 + b (Real.log s)) / s := div_le_div_of_nonneg_right (by linarith) hs0.le
  · exact le_rfl

/-- The deep-crossing bound for `wgN b`: every shell ray beats twice the crossing of `[1, 3]`,
since `rayTime = 2 √(9 e⁻² - q²) ≤ 2 √(9 e⁻² - 1) ≤ 4 e⁻¹ ≤ 2 ∫_1^3 wgN b` (using `e² ≥ 5`). -/
theorem wgN_deep {b : ℝ → ℝ} (hbc : Continuous b) (hb1 : b 1 = 0)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ b t) :
    ∀ q ∈ Ioo (1 : ℝ) (3 * exp (-1)),
      rayTime (wgN b) 3 q ≤ 2 * (∫ s in (1 : ℝ)..3, wgN b s) := by
  intro q hq
  rw [wgN_outerShell_rayTime_eq hq]
  have hint : (3 - 1) * exp (-1) ≤ ∫ s in (1 : ℝ)..3, wgN b s := by
    have := intervalIntegral.integral_mono_on (by norm_num : (1 : ℝ) ≤ 3)
      intervalIntegrable_const ((wgN_continuous hbc hb1).intervalIntegrable (μ := volume) 1 3)
      fun s hs => wgN_ge_inv_e hb hs
    simpa [intervalIntegral.integral_const] using this
  have he : exp (-1) * exp 1 = 1 := by rw [← Real.exp_add]; simp
  have hu0 : 0 < exp (-1) := exp_pos _
  have hE : (2.7 : ℝ) < exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hu : exp (-1) < 1 / 2.7 := by
    rw [lt_div_iff₀ (by norm_num)]
    nlinarith
  have hsq : √((3 * exp (-1)) ^ 2 - q ^ 2) ≤ 2 * exp (-1) := by
    rw [sqrt_le_left (by positivity)]
    nlinarith [hq.1]
  linarith

/-- **The witness.** For any core `b` (continuous, `b(1) = 0`, `b ≥ 0` on `[0, 1]`), every shell
ray of `wgN b` realizes the boundary distance on `S²_3`, by the slow-band route
(`realizes_of_waveguide`), with `rw = 1`, `rs = e`, any `p₀` in the shell range. -/
theorem wgN_realizes_of_waveguide {b : ℝ → ℝ} (hbc : Continuous b) (hb1 : b 1 = 0)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ b t) {p₀ : ℝ} (hp₀ : p₀ ∈ Ioo (1 : ℝ) (3 * exp (-1))) :
    ∀ q ∈ Ioo p₀ (3 * exp (-1)), ∀ x : V, ‖x‖ = 3 → ∀ y : V, ‖y‖ = 3 →
      angle x y = rayAngle (wgN b) 3 q → radialBdryDist (wgN b) 3 x y = rayTime (wgN b) 3 q := by
  obtain ⟨hsh, hπ, -⟩ := wgN_isOuterShellHerglotzRadial hbc hb1 hb
  have hρe := rho_wgN_e (b := b) hb1
  have hρ3 : rho (wgN b) 3 = 3 * exp (-1) := rho_wgN_gt e_lt_three
  have hp₀' : p₀ ∈ Ioo (rho (wgN b) (exp 1)) (rho (wgN b) 3) := by rw [hρe, hρ3]; exact hp₀
  have h := realizes_of_waveguide (V := V) one_pos one_lt_e.le e_lt_three hsh (wgN_band hb1 hb) hp₀'
    (hπ p₀ hp₀').le (fun q hq => wgN_deep hbc hb1 hb q ⟨hp₀.1.trans hq.1, hρ3 ▸ hq.2⟩)
  intro q hq
  exact h q (hρ3 ▸ hq)


/-! ## Witness with different shells: `n ≡ 1` against `n(r) = r` in `B_1`

Here the shells differ (`ρ₁ = r`, `ρ₂ = r²`, same `ρ(1) = 1`), so the conclusion is not trivially
true: with `ρ₁(r₁) = ρ₂(r₂) = p` one has `r₂ = √p ≠ p = r₁` and `log (r₂ / r₁) ≠ 0`. That the
hypotheses can hold together for this pair is not proved here; the collar depth `p_c` is at least
`√3 / 2` (the collar of `n ≡ 1` on `[1/2, 1]` needs `2 √(1 - p²) < 1`). The
realization hypotheses are discharged in a boundary collar (D17's
`exists_collar_stability_outerShell_3D`); neither medium has a slow band. -/

/-- A simple Herglotz medium is an outer-shell Herglotz medium on every `[rs, R]`. -/
theorem isOuterShell_of_simple {n : ℝ → ℝ} {rs R : ℝ}
    (h : IsSimpleHerglotzRadial n R) (hr0 : 0 < rs) (hrR : rs < R) :
    IsOuterShellHerglotzRadial n rs R := by
  have hR : 0 < R := hr0.trans hrR
  have hm := h.strictMono hR
  obtain ⟨ρ', hρd, hρ'c, hρ'p⟩ := h.exists_rho_deriv
  have hρs : 0 < rho n rs := by
    have := hm ⟨le_rfl, hR.le⟩ ⟨hr0.le, hrR.le⟩ hr0; rwa [rho_zero] at this
  have hsub : Ioo (rho n rs) (rho n R) ⊆ Ioo 0 (rho n R) := Ioo_subset_Ioo_left hρs.le
  exact {
    cont := h.cont
    nonneg := index_nonneg_of_strictMono hR h.cont hm
    n_rstar_pos := (mul_pos_iff_of_pos_left hr0).1 hρs
    exists_rho_deriv := ⟨ρ', fun r hr =>
        (hρd r ⟨hr0.le.trans hr.1, hr.2⟩).mono (Icc_subset_Icc_left hr0.le),
      hρ'c.mono (Icc_subset_Icc_left hr0.le), fun r hr => hρ'p r ⟨hr0.le.trans hr.1, hr.2⟩⟩
    angle_strictAnti := h.angle_strictAnti.mono hsub
    angle_cont := h.angle_cont.mono hsub
    angle_tendsto_zero := h.angle_tendsto_zero }

theorem rho_rIndex (r : ℝ) : rho (fun r => r) r = r ^ 2 := by simp [rho, sq]

theorem turn_rIndex {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : turn (fun r => r) 1 p = √p := by
  have : {r | r ∈ Icc (0 : ℝ) 1 ∧ rho (fun r => r) r ≤ p} = Icc 0 √p := by
    ext r; simp only [rho_rIndex, mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨⟨h0, _⟩, h⟩; exact ⟨h0, (Real.le_sqrt h0 hp.1).2 h⟩
    · rintro ⟨h0, h⟩
      refine ⟨⟨h0, h.trans ((Real.sqrt_le_sqrt hp.2).trans_eq Real.sqrt_one)⟩, ?_⟩
      calc r ^ 2 ≤ (√p) ^ 2 := pow_le_pow_left₀ h0 h 2
        _ = p := sq_sqrt hp.1
  rw [turn, this, csSup_Icc (sqrt_nonneg p)]

/-- For `n(r) = r` in `B_1` (`ρ = r²`), `ΔΘ(p) = arccos p`: the integrand is the derivative of
`r ↦ arccos (p / r²)`. -/
theorem rayAngle_rIndex {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    rayAngle (fun r => r) 1 p = arccos p := by
  rw [rayAngle, turn_rIndex ⟨hp.1.le, hp.2.le⟩]
  simp only [rho_rIndex]
  have hs0 : 0 < √p := sqrt_pos.2 hp.1
  have hs1 : √p < 1 := by
    have := Real.sqrt_lt_sqrt hp.1.le hp.2; rwa [Real.sqrt_one] at this
  set F : ℝ → ℝ := fun r => arccos (p / r ^ 2) with hFd
  set g : ℝ → ℝ := fun r => 2 * p * (1 / (r * √((r ^ 2) ^ 2 - p ^ 2))) with hgd
  have hF : ∀ r ∈ Ioo √p 1, HasDerivAt F (g r) r := by
    intro r hr
    have hr0 : 0 < r := hs0.trans hr.1
    have hpr : p < r ^ 2 := by
      have := pow_lt_pow_left₀ hr.1 hs0.le two_ne_zero; rwa [sq_sqrt hp.1.le] at this
    have hr2 : 0 < r ^ 2 := by positivity
    have hx1 : p / r ^ 2 < 1 := (div_lt_one hr2).2 hpr
    have hxm : -1 < p / r ^ 2 := by have := div_pos hp.1 hr2; linarith
    have hdiv : HasDerivAt (fun r : ℝ => p / r ^ 2) (-(2 * p) / r ^ 3) r := by
      have := (hasDerivAt_pow 2 r).inv hr2.ne'
      have h2 := this.const_mul p
      refine h2.congr_deriv ?_ |>.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
      · field_simp; ring
      · simp [div_eq_mul_inv]
    have harc := (Real.hasDerivAt_arccos hxm.ne' hx1.ne).comp r hdiv
    refine harc.congr_deriv ?_
    have hD : 0 < (r ^ 2) ^ 2 - p ^ 2 := by
      have := mul_pos (sub_pos.2 hpr) (add_pos hr2 hp.1); nlinarith
    have hsq : √(1 - (p / r ^ 2) ^ 2) = √((r ^ 2) ^ 2 - p ^ 2) / r ^ 2 := by
      rw [show 1 - (p / r ^ 2) ^ 2 = ((r ^ 2) ^ 2 - p ^ 2) / (r ^ 2) ^ 2 by field_simp,
        Real.sqrt_div' _ (by positivity), Real.sqrt_sq hr2.le]
    rw [hsq, hgd]
    have hsD : 0 < √((r ^ 2) ^ 2 - p ^ 2) := sqrt_pos.2 hD
    field_simp
  have hFc : ContinuousOn F (Icc √p 1) := by
    refine continuous_arccos.comp_continuousOn (continuousOn_const.div (continuousOn_pow 2) ?_)
    intro r hr; exact pow_ne_zero 2 (hs0.trans_le hr.1).ne'
  have hgnn : ∀ r ∈ Ioo √p 1, 0 ≤ g r := fun r hr => by
    have hr0 : 0 < r := hs0.trans hr.1
    simp only [hgd]
    exact mul_nonneg (by linarith [hp.1]) (one_div_nonneg.2 (mul_nonneg hr0.le (sqrt_nonneg _)))
  have hI : IntegrableOn g (Ioc √p 1) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hFc hF hgnn
  have hII : IntervalIntegrable g volume √p 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs1.le).2 hI
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs1.le hFc hF hII
  rw [intervalIntegral.integral_of_le hs1.le, integral_Ioc_eq_integral_Ioo] at hval
  rw [← integral_const_mul]
  change ∫ r in Ioo √p 1, g r = arccos p
  rw [hval, hFd]
  simp only [div_one, one_pow, sq_sqrt hp.1.le, div_self hp.1.ne', arccos_one, sub_zero]

theorem isOuterShell_rIndex : IsOuterShellHerglotzRadial (fun r => r) (1 / 2) 1 := by
  have hA : ∀ q ∈ Ioo (rho (fun r => r) (1 / 2)) (rho (fun r => r) 1),
      rayAngle (fun r => r) 1 q = arccos q := fun q hq => by
    rw [rho_rIndex, rho_rIndex] at hq
    exact rayAngle_rIndex ⟨by linarith [hq.1], by simpa using hq.2⟩
  have hI : ∀ q ∈ Ioo (rho (fun r => r) (1 / 2)) (rho (fun r => r) 1), q ∈ Icc (-1 : ℝ) 1 :=
    fun q hq => by
      rw [rho_rIndex, rho_rIndex] at hq
      exact ⟨by linarith [hq.1], by have := hq.2; norm_num at this; linarith⟩
  exact {
    cont := continuousOn_id
    nonneg := fun r hr => hr.1
    n_rstar_pos := by norm_num
    exists_rho_deriv := ⟨fun r => 2 * r, fun r _ => by
        have := ((hasDerivAt_id r).mul (hasDerivAt_id r)).hasDerivWithinAt (s := Icc (1 / 2) 1)
        refine (this.congr_deriv (by simp; ring)).congr (fun x _ => by simp [rho]) (by simp [rho]),
      by fun_prop, fun r hr => by linarith [hr.1]⟩
    angle_strictAnti := fun x hx y hy hxy => by
      rw [hA x hx, hA y hy]; exact strictAntiOn_arccos (hI x hx) (hI y hy) hxy
    angle_cont := (continuous_arccos.continuousOn).congr fun q hq => hA q hq
    angle_tendsto_zero := by
      have hsub : Ioo (1 / 4 : ℝ) 1 ∈ 𝓝[<] (rho (fun r => r) 1) := by
        rw [rho_rIndex, one_pow]; exact Ioo_mem_nhdsLT (by norm_num)
      have hc : Tendsto arccos (𝓝[<] (rho (fun r => r) 1)) (𝓝 0) := by
        rw [rho_rIndex, one_pow, ← arccos_one]
        exact continuous_arccos.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine hc.congr' (Filter.eventually_of_mem hsub fun q hq => (hA q ?_).symm)
      rw [rho_rIndex, rho_rIndex]; norm_num; exact hq }

/-- **Witness with different shells.** `n₁ ≡ 1` and `n₂(r) = r` on `B_1 ⊂ ℝ³`, shells `[1/2, 1]`,
`M = 1`: there is a collar depth `p_c` such that for every `p₀ ∈ (p_c, 1)` boundary distances within
`δ` below the horizon angle force `|log (r₂ / r₁)| ≤ √(4 √δ / r₁)` where `r₁ = r₂²`. -/
theorem different_shells_example :
    ∃ p_c ∈ Ioo (max (rho (fun _ => (1 : ℝ)) (1 / 2)) (rho (fun r => r) (1 / 2)))
      (rho (fun _ => (1 : ℝ)) 1), ∀ p₀ ∈ Ioo p_c (rho (fun _ => (1 : ℝ)) 1),
      ∀ {r₁ r₂ δ : ℝ}, 0 < δ →
      16 * δ < 1 * min (rayAngle (fun _ => (1 : ℝ)) 1 p₀) (rayAngle (fun r => r) 1 p₀) ^ 2 →
      (∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = 1 → ∀ y : EuclideanSpace ℝ (Fin 3), ‖y‖ = 1 →
        angle x y < min (rayAngle (fun _ => (1 : ℝ)) 1 p₀) (rayAngle (fun r => r) 1 p₀) →
        |radialBdryDist (fun _ => (1 : ℝ)) 1 x y - radialBdryDist (fun r => r) 1 x y| ≤ δ) →
      r₁ ∈ Ioo (1 / 2) 1 → r₂ ∈ Ioo (1 / 2) 1 → r₁ = r₂ ^ 2 → p₀ < r₁ →
      |Real.log (r₂ / r₁)| ≤ √(2 * (2 * √(1 * δ)) / r₁) := by
  have h₁ := isOuterShell_of_simple (isSimpleHerglotzRadial_one (R := 1) one_pos)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  obtain ⟨p_c, hp_c, hall⟩ := exists_collar_stability_outerShell_3D (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) h₁ isOuterShell_rIndex (by rw [rho_one, rho_rIndex]; norm_num)
  refine ⟨p_c, hp_c, fun p₀ hp₀ => ?_⟩
  intro r₁ r₂ δ hδ hsmall hdist hr₁ hr₂ hs hpr
  have hp₀1 : p₀ < 1 := by have := hp₀.2; rwa [rho_one] at this
  have hp₀0 : 0 < p₀ := by
    have := hp_c.1; rw [rho_one, rho_rIndex] at this
    linarith [hp₀.1, le_max_left (1 / 2 : ℝ) ((1 / 2) ^ 2)]
  have hL₁ : ∀ q ∈ Ioo p₀ (rho (fun _ => (1 : ℝ)) 1), ∀ q' ∈ Ioo p₀ (rho (fun _ => (1 : ℝ)) 1),
      |q - q'| ≤ 1 * |rayAngle (fun _ => (1 : ℝ)) 1 q - rayAngle (fun _ => (1 : ℝ)) 1 q'| := by
    intro q hq q' hq'
    have := angle_lipschitz_one (R := 1) one_pos q ⟨hp₀0.trans hq.1, hq.2⟩ q'
      ⟨hp₀0.trans hq'.1, hq'.2⟩
    nlinarith [abs_nonneg (rayAngle (fun _ => (1 : ℝ)) 1 q - rayAngle (fun _ => (1 : ℝ)) 1 q')]
  have hL₂ : ∀ q ∈ Ioo p₀ (rho (fun r => r) 1), ∀ q' ∈ Ioo p₀ (rho (fun r => r) 1),
      |q - q'| ≤ 1 * |rayAngle (fun r => r) 1 q - rayAngle (fun r => r) 1 q'| := by
    intro q hq q' hq'
    rw [rho_rIndex, one_pow] at hq hq'
    rw [rayAngle_rIndex ⟨hp₀0.trans hq.1, hq.2⟩, rayAngle_rIndex ⟨hp₀0.trans hq'.1, hq'.2⟩, one_mul]
    exact abs_sub_le_abs_arccos_sub ⟨by linarith [hq.1], hq.2.le⟩ ⟨by linarith [hq'.1], hq'.2.le⟩
  have := hall p₀ hp₀ (r₁ := r₁) (r₂ := r₂) one_pos hδ hsmall hL₁ hL₂ hdist hr₁ hr₂
    (by rw [rho_one, rho_rIndex, hs]) (by rw [rho_one]; exact hpr)
  rwa [rho_one] at this

end MathlibExt.Analysis.Scattering.HerglotzOuterShellWaveguideRealization3D
