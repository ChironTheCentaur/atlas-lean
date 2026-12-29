/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D

/-! # Hölder stability of the curved geodesic X-ray transform for radial sources

The medium `n(‖x‖)² |dx|²` on the ball of radius `R` (simple Herglotz radial index with a
Lipschitz `ρ'`, `IsC2SimpleHerglotzRadial`), and the geodesic X-ray integrals
`geodesicXRayIntegral` along length-minimizing boundary-to-boundary curves, both from
`CurvedHerglotzGeodesicXRayRigidity3D`. This file proves a quantitative version of that file's
injectivity for RADIAL sources `f(x) = g(‖x‖)` only.

* `abel_fubini`: `∫_s^P (2p/√(p²-s²)) ∫_p^P H(u)/√(u²-p²) du dp = π ∫_s^P H`.
* `abs_integral_le_of_abel`, `abs_le_of_tails` (Landau squeeze), `abs_le_of_abel_data`:
  Abel data at most `δ` and an `L`-Lipschitz `H` give `|H| ≤ 4δP/(πh) + Lh`.
* `exists_minimizing_radial_xray`, `radial_xray_eq_abel`: the X-ray integral of a radial source
  along the minimizing Clairaut curve with parameter `p` is twice the Abel integral of
  `abelDensity` (change of variables `u = ρ(r)`).
* `curved_herglotz_xray_stability_radial`: X-ray data at most `δ` on all minimizing curves, with
  `|g| ≤ G` and `g` `L`-Lipschitz on `[r₀, R]`, give `|g| ≤ C₁ δ/h + C₂ (L + G) h` on `[r₀, R]`;
  `curved_herglotz_xray_holder_radial`: hence `|g| ≤ C √(δ (L + G))`;
  `quadIndex_xray_holder_radial_example`: for `n = 1 + 10 r²` in `ℝ³`.

Known on paper in stronger forms: for all sources (not only radial) and with sharp linear
Sobolev-norm estimates on simple manifolds (Stefanov–Uhlmann 2004; Stefanov 2008;
Assylbekov–Stefanov 2020), and Hölder sup-norm estimates for Abel equations are classical
(Gorenflo–Vessella 1991). The estimate here is weaker than those in scope and in form; the
constants are explicit but not optimized. Not covered: non-radial sources, the behaviour near the
centre `r₀ → 0`. -/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayStability3D

open MeasureTheory Set Real Filter Topology InnerProductGeometry
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime
  MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D

/-! ## The Abel–Fubini identity -/

/-- **Abel–Fubini.** For `H` continuous on `[s, P]`, `0 < s < P`:
`∫_s^P (2p / √(p² - s²)) ∫_p^P H(u) / √(u² - p²) du dp = π ∫_s^P H`. -/
theorem abel_fubini {H : ℝ → ℝ} {s P : ℝ} (hs0 : 0 < s)
    (hH_cont : ContinuousOn H (Icc s P)) :
    ∫ p in Ioo s P, (2 * p / √(p ^ 2 - s ^ 2)) * ∫ u in Ioo p P, H u / √(u ^ 2 - p ^ 2) =
      π * ∫ u in Ioo s P, H u := by
  obtain ⟨Hmax, hHmax⟩ := isCompact_Icc.exists_bound_of_continuousOn hH_cont
  let μ := volume.restrict (Ioo s P)
  let K : ℝ → ℝ → ℝ := fun p u =>
    if p < u then (2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2))) * H u else 0
  have hK_aesm : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ) := by
    let T : Set (ℝ × ℝ) := {z : ℝ × ℝ | s < z.1 ∧ z.1 < z.2 ∧ z.2 < P}
    have hT_open : IsOpen T :=
      (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_fst continuous_snd).inter
          (isOpen_lt continuous_snd continuous_const))
    let gT : ℝ × ℝ → ℝ := fun z =>
      (2 * z.1 / (√(z.1 ^ 2 - s ^ 2) * √(z.2 ^ 2 - z.1 ^ 2))) * H z.2
    have hgT_cont : ContinuousOn gT T := by
      unfold gT
      have hden : ∀ z ∈ T, √(z.1 ^ 2 - s ^ 2) * √(z.2 ^ 2 - z.1 ^ 2) ≠ 0 := fun z hz => by
        have h1 : 0 < z.1 ^ 2 - s ^ 2 := by nlinarith [hz.1]
        have h2 : 0 < z.2 ^ 2 - z.1 ^ 2 := by nlinarith [hz.1, hz.2.1]
        exact (mul_pos (sqrt_pos.2 h1) (sqrt_pos.2 h2)).ne'
      have hnum_c : ContinuousOn (fun z : ℝ × ℝ => 2 * z.1) T :=
        continuousOn_const.mul continuous_fst.continuousOn
      have hden_c : ContinuousOn
          (fun z : ℝ × ℝ => √(z.1 ^ 2 - s ^ 2) * √(z.2 ^ 2 - z.1 ^ 2)) T :=
        (((continuous_fst.pow 2).sub continuous_const).sqrt.mul
          (((continuous_snd.pow 2).sub (continuous_fst.pow 2)).sqrt)).continuousOn
      have hH_c : ContinuousOn (fun z : ℝ × ℝ => H z.2) T :=
        hH_cont.comp continuous_snd.continuousOn fun z hz =>
          ⟨(hz.1.trans hz.2.1).le, hz.2.2.le⟩
      exact (hnum_c.div hden_c hden).mul hH_c
    have hEq_ae : Function.uncurry K =ᵐ[μ.prod μ] T.indicator gT := by
      have hmem : ∀ᵐ z ∂(μ.prod μ), z ∈ Ioo s P ×ˢ Ioo s P := by
        rw [Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
      filter_upwards [hmem] with z hz
      simp only [Function.uncurry, K, Set.indicator, T, Set.mem_ofPred_eq, gT]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd ⟨hz.1.1, h1, hz.2.2⟩ h2
      · exact absurd h2.2.1 h1
      · rfl
    have hmeas : AEStronglyMeasurable (T.indicator gT) (μ.prod μ) :=
      (aestronglyMeasurable_indicator_iff hT_open.measurableSet).2
        (hgT_cont.aestronglyMeasurable hT_open.measurableSet)
    exact hmeas.congr hEq_ae.symm
  have hK_int : Integrable (Function.uncurry K) (μ.prod μ) := by
    rw [MeasureTheory.integrable_prod_iff' hK_aesm]
    have hcol : ∀ u ∈ Ioo s P, Integrable (fun p => K p u) μ ∧
        ∫ p, ‖K p u‖ ∂μ ≤ π * Hmax := by
      intro u hu
      have hab := abel_weight_integrable_and_integral hs0 hu.1
      let dom : ℝ → ℝ := fun p =>
        (Ioo s u).indicator (fun p => (2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2))) * Hmax) p
      have hdom_int : Integrable dom μ := by
        change IntegrableOn (fun p => (Ioo s u).indicator
          (fun p => (2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2))) * Hmax) p) (Ioo s P)
        rw [integrableOn_indicator_iff measurableSet_Ioo.nullMeasurableSet,
          inter_eq_left.2 (Ioo_subset_Ioo_right hu.2.le)]
        exact hab.1.mul_const Hmax
      have hK_meas_p : AEStronglyMeasurable (fun p => K p u) μ := by
        let gP : ℝ → ℝ := fun p => (2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2))) * H u
        have hgP_c : ContinuousOn gP (Ioo s u) := by
          unfold gP
          have hden : ∀ p ∈ Ioo s u, √(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2) ≠ 0 := fun p hp =>
            (mul_pos (sqrt_pos.2 (by nlinarith [hp.1]))
              (sqrt_pos.2 (by nlinarith [hp.1, hp.2]))).ne'
          exact ((continuousOn_const.mul continuousOn_id).div
            ((((continuousOn_id.pow 2).sub continuousOn_const).sqrt).mul
              (((continuousOn_const.sub (continuousOn_id.pow 2)).sqrt))) hden).mul
            continuousOn_const
        have hEq : (fun p => K p u) =ᵐ[μ] (Ioo s u).indicator gP := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
          simp only [K, Set.indicator, mem_Ioo, gP]
          split_ifs with h1 h2 h2
          · rfl
          · exact absurd ⟨hp.1, h1⟩ h2
          · exact absurd h2.2 h1
          · rfl
        have hmP : AEStronglyMeasurable ((Ioo s u).indicator gP) μ :=
          ((aestronglyMeasurable_indicator_iff measurableSet_Ioo).2
            (hgP_c.aestronglyMeasurable measurableSet_Ioo)).mono_measure
            Measure.restrict_le_self
        exact hmP.congr hEq.symm
      have hbd : ∀ᵐ p ∂μ, ‖K p u‖ ≤ dom p := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
        simp only [K, dom, Set.indicator, mem_Ioo]
        split_ifs with h1 h2 h2
        · rw [Real.norm_eq_abs, abs_mul]
          have hw_nn : 0 ≤ 2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2)) :=
            div_nonneg (by linarith [hp.1]) (by positivity)
          rw [abs_of_nonneg hw_nn]
          have hHu : |H u| ≤ Hmax := by
            simpa [Real.norm_eq_abs] using hHmax u ⟨hu.1.le, hu.2.le⟩
          exact mul_le_mul_of_nonneg_left hHu hw_nn
        · exact absurd ⟨hp.1, h1⟩ h2
        · exact absurd h2.2 h1
        · simp
      have hint_p : Integrable (fun p => K p u) μ := hdom_int.mono' hK_meas_p hbd
      refine ⟨hint_p, ?_⟩
      have hle := MeasureTheory.integral_mono_ae hint_p.norm hdom_int hbd
      refine hle.trans ?_
      have hdom_eq : ∫ p, dom p ∂μ = π * Hmax := by
        dsimp only [dom, μ]
        rw [MeasureTheory.integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_self_of_subset_left (Ioo_subset_Ioo_right hu.2.le),
          MeasureTheory.integral_mul_const, hab.2]
      exact hdom_eq.le
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact (hcol u hu).1
    · refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := π * Hmax)).mono'
        (hK_aesm.prod_swap.norm.integral_prod_right') ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [Real.norm_of_nonneg (MeasureTheory.integral_nonneg fun _ => norm_nonneg _)]
      exact (hcol u hu).2
  have hswap := MeasureTheory.integral_integral_swap hK_int
  have hLHS : ∫ p, ∫ u, K p u ∂μ ∂μ =
      ∫ p in Ioo s P, (2 * p / √(p ^ 2 - s ^ 2)) * ∫ u in Ioo p P, H u / √(u ^ 2 - p ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun p hp => ?_
    rw [← MeasureTheory.integral_const_mul]
    dsimp only [μ]
    have hsub_eq : ∫ u in Ioo s P, K p u =
        ∫ u in Ioo s P, (Ioo p P).indicator
          (fun u => (2 * p / √(p ^ 2 - s ^ 2)) * (H u / √(u ^ 2 - p ^ 2))) u := by
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      simp only [K, Set.indicator, mem_Ioo]
      split_ifs with h1 h2 h2
      · rw [div_mul_div_comm, div_mul_eq_mul_div]
      · exact absurd ⟨h1, hu.2⟩ h2
      · exact absurd h2.1 h1
      · rfl
    rw [hsub_eq, MeasureTheory.setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.2 (Ioo_subset_Ioo_left hp.1.le)]
  have hRHS : ∫ u, ∫ p, K p u ∂μ ∂μ = π * ∫ u in Ioo s P, H u := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have hab := abel_weight_integrable_and_integral hs0 hu.1
    dsimp only [μ]
    have hsub_eq : ∫ p in Ioo s P, K p u =
        ∫ p in Ioo s P, (Ioo s u).indicator
          (fun p => (2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2))) * H u) p := by
      refine setIntegral_congr_fun measurableSet_Ioo fun p hp => ?_
      simp only [K, Set.indicator, mem_Ioo]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd ⟨hp.1, h1⟩ h2
      · exact absurd h2.2 h1
      · rfl
    rw [hsub_eq, MeasureTheory.setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.2 (Ioo_subset_Ioo_right hu.2.le), MeasureTheory.integral_mul_const, hab.2]
  rw [← hLHS, hswap, hRHS]

/-- The Abel weight: `∫_s^P 2p / √(p² - s²) dp = 2 √(P² - s²)`, and it is integrable. -/
theorem abel_weight {s P : ℝ} (hs0 : 0 < s) (hsP : s ≤ P) :
    IntegrableOn (fun p => 2 * p / √(p ^ 2 - s ^ 2)) (Ioo s P) ∧
      ∫ p in Ioo s P, 2 * p / √(p ^ 2 - s ^ 2) = 2 * √(P ^ 2 - s ^ 2) := by
  have hcont : ContinuousOn (fun p => 2 * √(p ^ 2 - s ^ 2)) (Icc s P) := by fun_prop
  have hderiv : ∀ p ∈ Ioo s P,
      HasDerivAt (fun p => 2 * √(p ^ 2 - s ^ 2)) (2 * p / √(p ^ 2 - s ^ 2)) p := by
    intro p hp
    have hpos : 0 < p ^ 2 - s ^ 2 := by nlinarith [hp.1]
    have h1 : HasDerivAt (fun p => p ^ 2 - s ^ 2) (2 * p) p := by
      simpa using (hasDerivAt_pow 2 p).sub_const (s ^ 2)
    have h2 := (h1.sqrt hpos.ne').const_mul 2
    convert h2 using 1
    field_simp
  have hnn : ∀ p ∈ Ioo s P, 0 ≤ 2 * p / √(p ^ 2 - s ^ 2) := fun p hp =>
    div_nonneg (by linarith [hp.1]) (sqrt_nonneg _)
  have hint := intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv hnn
  refine ⟨hint.mono_set Ioo_subset_Ioc_self, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hsP,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsP hcont hderiv
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hsP).2 hint)]
  simp

/-- **Abel stability, integrated form.** If the Abel data `∫_p^P H(u) / √(u² - p²) du` are at most
`η` in absolute value for `p ∈ (s, P)`, then `π |∫_s^P H| ≤ 2 η √(P² - s²)`. -/
theorem abs_integral_le_of_abel {H : ℝ → ℝ} {s P η : ℝ} (hs0 : 0 < s) (hsP : s ≤ P)
    (hH_cont : ContinuousOn H (Icc s P))
    (hdata : ∀ p ∈ Ioo s P, |∫ u in Ioo p P, H u / √(u ^ 2 - p ^ 2)| ≤ η) :
    π * |∫ u in Ioo s P, H u| ≤ 2 * η * √(P ^ 2 - s ^ 2) := by
  obtain ⟨hwi, hw⟩ := abel_weight hs0 hsP
  rw [← abs_of_pos pi_pos, ← abs_mul, ← abel_fubini hs0 hH_cont]
  have hle := norm_integral_le_of_norm_le (hwi.mul_const η) (μ := volume.restrict (Ioo s P))
    (f := fun p => (2 * p / √(p ^ 2 - s ^ 2)) * ∫ u in Ioo p P, H u / √(u ^ 2 - p ^ 2))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (by linarith [hp.1])
        (sqrt_nonneg _))]
      exact mul_le_mul_of_nonneg_left (hdata p hp) (div_nonneg (by linarith [hp.1])
        (sqrt_nonneg _)))
  rw [Real.norm_eq_abs, MeasureTheory.integral_mul_const, hw] at hle
  linarith

/-! ## The Landau step -/

/-- **Landau's squeeze.** If all tails `∫_t^P H` are at most `ε` and `H` is `L`-Lipschitz on
`[a, P]`, then `|H s| ≤ 2ε/h + L h` for every `h > 0` with `2h ≤ P - a`. -/
theorem abs_le_of_tails {H : ℝ → ℝ} {a P ε L h : ℝ} (hH_cont : ContinuousOn H (Icc a P))
    (hlip : ∀ u ∈ Icc a P, ∀ v ∈ Icc a P, |H u - H v| ≤ L * |u - v|)
    (htail : ∀ t ∈ Icc a P, |∫ u in t..P, H u| ≤ ε) (hh : 0 < h) (h2h : 2 * h ≤ P - a) :
    ∀ s ∈ Icc a P, |H s| ≤ 2 * ε / h + L * h := by
  have key : ∀ x y s, a ≤ x → x ≤ y → y ≤ P → y - x = h → (s = x ∨ s = y) →
      |H s| ≤ 2 * ε / h + L * h := by
    intro x y s hax hxy hyP hyx hs
    have hsI : s ∈ Icc a P := by rcases hs with rfl | rfl <;> constructor <;> linarith
    have hint : ∀ c d, a ≤ c → c ≤ d → d ≤ P → IntervalIntegrable H volume c d :=
      fun c d hc hcd hd => (hH_cont.mono (Icc_subset_Icc hc hd)).intervalIntegrable_of_Icc hcd
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint x y hax hxy hyP) (hint y P (hax.trans hxy) hyP le_rfl)
    have h1 : |∫ u in x..y, H u| ≤ 2 * ε := by
      have ex := htail x ⟨hax, hxy.trans hyP⟩
      have ey := htail y ⟨hax.trans hxy, hyP⟩
      rw [show (∫ u in x..y, H u) = (∫ u in x..P, H u) - ∫ u in y..P, H u by linarith]
      calc _ ≤ |∫ u in x..P, H u| + |∫ u in y..P, H u| := abs_sub _ _
        _ ≤ 2 * ε := by linarith
    have hL : 0 ≤ L := by
      have := hlip a ⟨le_rfl, by linarith⟩ P ⟨by linarith, le_rfl⟩
      by_contra hneg; push Not at hneg
      have hpos : 0 < |a - P| := abs_pos.2 (by linarith)
      nlinarith [abs_nonneg (H a - H P)]
    have h2 : |∫ u in x..y, (H u - H s)| ≤ L * h * |y - x| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const (f := fun u => H u - H s)
        (a := x) (b := y) (C := L * h) fun u hu => ?_
      rw [uIoc_of_le hxy] at hu
      have huI : u ∈ Icc a P := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rw [Real.norm_eq_abs]
      refine (hlip u huI s hsI).trans (mul_le_mul_of_nonneg_left ?_ hL)
      rw [abs_le]; rcases hs with rfl | rfl <;> constructor <;> linarith [hu.1, hu.2]
    have h3 : ∫ u in x..y, (H u - H s) = (∫ u in x..y, H u) - h * H s := by
      rw [intervalIntegral.integral_sub (hint x y hax hxy hyP) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, hyx]
    rw [h3, show |y - x| = h by rw [hyx, abs_of_pos hh]] at h2
    have h4 : h * |H s| ≤ 2 * ε + L * h * h := by
      have : |h * H s| ≤ |∫ u in x..y, H u| + |(∫ u in x..y, H u) - h * H s| := by
        have := abs_sub (∫ u in x..y, H u) ((∫ u in x..y, H u) - h * H s)
        simpa using this
      rw [abs_mul, abs_of_pos hh] at this
      linarith
    rw [div_add' _ _ _ hh.ne', le_div_iff₀ hh]
    nlinarith
  intro s hs
  by_cases hsh : s + h ≤ P
  · exact key s (s + h) s hs.1 (by linarith) hsh (by ring) (Or.inl rfl)
  · push Not at hsh
    exact key (s - h) s s (by linarith) (by linarith) hs.2 (by ring) (Or.inr rfl)

/-- **Abel stability with a Lipschitz a priori bound.** If the Abel data of `H` are at most `δ` on
`(a, P)` and `H` is `L`-Lipschitz on `[a, P]`, then `|H s| ≤ 4 δ P / (π h) + L h` on `[a, P]` for
every `h > 0` with `2h ≤ P - a`. -/
theorem abs_le_of_abel_data {H : ℝ → ℝ} {a P δ L h : ℝ} (ha : 0 < a)
    (hH_cont : ContinuousOn H (Icc a P))
    (hlip : ∀ u ∈ Icc a P, ∀ v ∈ Icc a P, |H u - H v| ≤ L * |u - v|)
    (hdata : ∀ p ∈ Ioo a P, |∫ u in Ioo p P, H u / √(u ^ 2 - p ^ 2)| ≤ δ)
    (hh : 0 < h) (h2h : 2 * h ≤ P - a) :
    ∀ s ∈ Icc a P, |H s| ≤ 4 * δ * P / (π * h) + L * h := by
  have hδ : 0 ≤ δ := by
    have := hdata ((a + P) / 2) ⟨by linarith, by linarith⟩
    exact (abs_nonneg _).trans this
  have htail : ∀ t ∈ Icc a P, |∫ u in t..P, H u| ≤ 2 * δ * P / π := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with htP | htP
    · have hP : 0 < P := by linarith
      rw [htP, intervalIntegral.integral_same, abs_zero]; positivity
    have ht0 : 0 < t := ha.trans_le ht.1
    have hb := abs_integral_le_of_abel ht0 htP.le (hH_cont.mono (Icc_subset_Icc_left ht.1))
      (fun p hp => hdata p ⟨ht.1.trans_lt hp.1, hp.2⟩)
    rw [intervalIntegral.integral_of_le htP.le, integral_Ioc_eq_integral_Ioo]
    have hsq : √(P ^ 2 - t ^ 2) ≤ P := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    rw [le_div_iff₀ pi_pos]
    nlinarith
  intro s hs
  have := abs_le_of_tails hH_cont hlip htail hh h2h s hs
  have e : 2 * (2 * δ * P / π) / h = 4 * δ * P / (π * h) := by
    field_simp; ring
  linarith

/-- The Abel density of a radial source: `H(u) = u² / q(u) · g(ρ⁻¹ u)` with
`q(u) = ρ⁻¹(u) ρ'(ρ⁻¹(u))`. -/
def abelDensity (ρinv ρ' g : ℝ → ℝ) (u : ℝ) : ℝ :=
  u ^ 2 / (ρinv u * ρ' (ρinv u)) * g (ρinv u)

/-- Lipschitz bound for the Abel density `u² / q(u) · g(ρ⁻¹ u)`. -/
theorem abelDensity_lipschitz {q ρinv ρ' g : ℝ → ℝ} {a P r₀ R qmin Qmax Lq Li L G : ℝ}
    (ha : 0 ≤ a) (hq : ∀ u, q u = ρinv u * ρ' (ρinv u))
    (hqmin : 0 < qmin) (hq_lo : ∀ u ∈ Icc a P, qmin ≤ q u) (hq_hi : ∀ u ∈ Icc a P, q u ≤ Qmax)
    (hq_lip : ∀ u ∈ Icc a P, ∀ v ∈ Icc a P, |q u - q v| ≤ Lq * |u - v|) (hLq : 0 ≤ Lq)
    (hmaps : ∀ u ∈ Icc a P, ρinv u ∈ Icc r₀ R)
    (hLi : ∀ u ∈ Icc a P, ∀ v ∈ Icc a P, |ρinv u - ρinv v| ≤ Li * |u - v|)
    (hG : ∀ r ∈ Icc r₀ R, |g r| ≤ G)
    (hL : ∀ r₁ ∈ Icc r₀ R, ∀ r₂ ∈ Icc r₀ R, |g r₁ - g r₂| ≤ L * |r₁ - r₂|) (hL0 : 0 ≤ L) :
    ∀ u ∈ Icc a P, ∀ v ∈ Icc a P, |abelDensity ρinv ρ' g u - abelDensity ρinv ρ' g v| ≤
      (P ^ 2 / qmin * Li * L + G * ((2 * P * Qmax + P ^ 2 * Lq) / qmin ^ 2)) * |u - v| := by
  intro u hu v hv
  have hqu := hq_lo u hu; have hqv := hq_lo v hv
  have hqu0 : 0 < q u := hqmin.trans_le hqu
  have hqv0 : 0 < q v := hqmin.trans_le hqv
  set w : ℝ → ℝ := fun x => x ^ 2 / q x with hw
  have hdens : ∀ x, abelDensity ρinv ρ' g x = w x * g (ρinv x) := fun x => by
    simp only [abelDensity, hw, hq]
  have hu0 : 0 ≤ u := ha.trans hu.1
  have hv0 : 0 ≤ v := ha.trans hv.1
  have hP0 : 0 ≤ P := hu0.trans hu.2
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG _ (hmaps v hv))
  have hwu : |w u| ≤ P ^ 2 / qmin := by
    rw [hw, abs_div, abs_of_pos hqu0, abs_of_nonneg (sq_nonneg u)]
    exact div_le_div₀ (sq_nonneg P) (pow_le_pow_left₀ hu0 hu.2 2) hqmin hqu
  have hwlip : |w u - w v| ≤ (2 * P * Qmax + P ^ 2 * Lq) / qmin ^ 2 * |u - v| := by
    have hnum : |u ^ 2 * q v - v ^ 2 * q u| ≤ (2 * P * Qmax + P ^ 2 * Lq) * |u - v| := by
      have e : u ^ 2 * q v - v ^ 2 * q u = (u + v) * (u - v) * q v + v ^ 2 * (q v - q u) := by
        ring
      rw [e]
      have h1 : |(u + v) * (u - v) * q v| ≤ 2 * P * Qmax * |u - v| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ u + v), abs_of_pos hqv0]
        have := hq_hi v hv
        have huv : u + v ≤ 2 * P := by linarith [hu.2, hv.2]
        calc (u + v) * |u - v| * q v ≤ 2 * P * |u - v| * Qmax := by
              apply mul_le_mul (mul_le_mul_of_nonneg_right huv (abs_nonneg _)) this hqv0.le
              positivity
          _ = _ := by ring
      have h2 : |v ^ 2 * (q v - q u)| ≤ P ^ 2 * Lq * |u - v| := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg v), mul_assoc]
        refine mul_le_mul (pow_le_pow_left₀ hv0 hv.2 2) ?_ (abs_nonneg _) (sq_nonneg P)
        have := hq_lip v hv u hu
        rwa [abs_sub_comm v u] at this
      calc _ ≤ |(u + v) * (u - v) * q v| + |v ^ 2 * (q v - q u)| := abs_add_le _ _
        _ ≤ _ := by nlinarith
    have hwd : w u - w v = (u ^ 2 * q v - v ^ 2 * q u) / (q u * q v) := by
      rw [hw]; field_simp
    rw [hwd, abs_div, abs_of_pos (mul_pos hqu0 hqv0), div_le_iff₀ (mul_pos hqu0 hqv0)]
    have hqq : qmin ^ 2 ≤ q u * q v := by nlinarith
    calc _ ≤ (2 * P * Qmax + P ^ 2 * Lq) * |u - v| := hnum
      _ = (2 * P * Qmax + P ^ 2 * Lq) / qmin ^ 2 * |u - v| * qmin ^ 2 := by
          field_simp
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left hqq
          have : 0 ≤ 2 * P * Qmax + P ^ 2 * Lq := by
            have := (hq_hi u hu); nlinarith [abs_nonneg (u - v)]
          positivity
  have hgu := hL _ (hmaps u hu) _ (hmaps v hv)
  have hgv := hG _ (hmaps v hv)
  have hLi' := hLi u hu v hv
  rw [hdens, hdens]
  have e : w u * g (ρinv u) - w v * g (ρinv v) =
      w u * (g (ρinv u) - g (ρinv v)) + g (ρinv v) * (w u - w v) := by ring
  rw [e]
  calc _ ≤ |w u * (g (ρinv u) - g (ρinv v))| + |g (ρinv v) * (w u - w v)| := abs_add_le _ _
    _ = |w u| * |g (ρinv u) - g (ρinv v)| + |g (ρinv v)| * |w u - w v| := by
        rw [abs_mul, abs_mul]
    _ ≤ P ^ 2 / qmin * (L * (Li * |u - v|)) +
        G * ((2 * P * Qmax + P ^ 2 * Lq) / qmin ^ 2 * |u - v|) := by
        apply add_le_add
        · exact mul_le_mul hwu (hgu.trans (mul_le_mul_of_nonneg_left hLi' hL0))
            (abs_nonneg _) (by positivity)
        · exact mul_le_mul hgv hwlip (abs_nonneg _) hG0
    _ = _ := by ring

/-! ## From the curved X-ray data to Abel data -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
theorem norm_smul_circle {u₁ u₂ : V} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (hu₁₂ : inner ℝ u₁ u₂ = 0) (r t : ℝ) :
    ‖r • (Real.cos t • u₁ + Real.sin t • u₂)‖ = |r| := by
  have hu : ‖Real.cos t • u₁ + Real.sin t • u₂‖ = 1 := by
    have hsq : ‖Real.cos t • u₁ + Real.sin t • u₂‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        hu₁, hu₂, hu₁₂, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
      linarith [Real.sin_sq_add_cos_sq t]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
  rw [norm_smul, hu, mul_one, Real.norm_eq_abs]

/-- For a radial source `f(x) = g(‖x‖)`, the X-ray integral along the minimizing Clairaut curve
with parameter `p` is the radial integral `2 ∫_{r_p}^R g(r) n(r)² r / √(ρ(r)² - p²) dr`. -/
theorem exists_minimizing_radial_xray {n ρ' : ℝ → ℝ} {R p : ℝ} {u₁ u₂ : V} {g : ℝ → ℝ}
    (hR : 0 < R) (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hanti : AntitoneOn (rayAngle n R) (Ioo 0 (rho n R)))
    (hp : p ∈ Ioo 0 (rho n R)) (hπ : rayAngle n R p < π)
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hu₁₂ : inner ℝ u₁ u₂ = 0)
    (hg : ContinuousOn g (Icc 0 R)) :
    ∃ (x y : V) (c : AdmissibleRadialCurve R x y),
      x ∈ Metric.sphere (0 : V) R ∧ y ∈ Metric.sphere (0 : V) R ∧
      radialLen n c.γ c.γ' = radialBdryDist n R x y ∧
      geodesicXRayIntegral n (fun z => g ‖z‖) c.γ c.γ' =
        2 * ∫ r in Ioo (turn n R p) R, (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2)) * g r := by
  have hf : ContinuousOn (fun z : V => g ‖z‖) (Metric.closedBall 0 R) :=
    hg.comp continuous_norm.continuousOn fun z hz =>
      ⟨norm_nonneg z, by simpa [Metric.mem_closedBall, dist_zero_right] using hz⟩
  obtain ⟨x, y, c, hx, hy, hmin, hI⟩ :=
    exists_minimizing_clairaut_xray hR hn hρd hρ'c hρ'pos hanti hp hπ hu₁ hu₂ hu₁₂ hf
  refine ⟨x, y, c, hx, hy, hmin, ?_⟩
  rw [hI, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have hr0 : 0 ≤ r := (turn_nonneg hR.le hp.1.le).trans hr.1.le
  simp only [norm_smul_circle hu₁ hu₂ hu₁₂, abs_of_nonneg hr0]
  ring

/-- Change of variables `u = ρ(r)` in the radial X-ray integral. -/
theorem radial_xray_eq_abel {n ρ' ρinv g : ℝ → ℝ} {R p : ℝ}
    (hR : 0 < R) (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hρinv_left : ∀ r ∈ Icc 0 R, ρinv (rho n r) = r)
    (hp : p ∈ Ioo 0 (rho n R)) :
    ∫ r in Ioo (turn n R p) R, (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2)) * g r =
      ∫ u in Ioo p (rho n R), abelDensity ρinv ρ' g u / √(u ^ 2 - p ^ 2) := by
  obtain ⟨hrp, hρrp, -, -, -, -⟩ := smooth_herglotz_integrability hR hn hρd hρ'c hρ'pos hp
  set r_p := turn n R p
  have hρ_cont : ContinuousOn (rho n) (Icc 0 R) := continuousOn_id.mul hn
  have hsub_vol := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := rho n) (f' := ρ')
    (g := fun u => abelDensity ρinv ρ' g u / √(u ^ 2 - p ^ 2))
    (a := r_p) (b := R)
    (by rw [uIcc_of_le hrp.2.le]; exact hρ_cont.mono (Icc_subset_Icc_left hrp.1.le))
    (fun r hr => by
      rw [min_eq_left hrp.2.le, max_eq_right hrp.2.le] at hr
      exact (hρd r ⟨(hrp.1.trans hr.1).le, hr.2.le⟩).hasDerivAt
        (Icc_mem_nhds (hrp.1.trans hr.1) hr.2))
    (fun r hr => by
      rw [min_eq_left hrp.2.le, max_eq_right hrp.2.le] at hr
      exact (hρ'pos r ⟨(hrp.1.trans hr.1).le, hr.2.le⟩).le)
  rw [hρrp] at hsub_vol
  rw [← integral_Ioc_eq_integral_Ioo (f := fun u => abelDensity ρinv ρ' g u / √(u ^ 2 - p ^ 2)),
    ← intervalIntegral.integral_of_le hp.2.le, ← hsub_vol,
    intervalIntegral.integral_of_le hrp.2.le, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have hrI : r ∈ Icc 0 R := ⟨(hrp.1.trans hr.1).le, hr.2.le⟩
  have hr0 : 0 < r := hrp.1.trans hr.1
  simp only [Function.comp_apply, abelDensity, hρinv_left r hrI]
  simp only [rho]
  field_simp [(hρ'pos r hrI).ne', hr0.ne']

/-! ## Stability for radial sources -/

/-- **Stability of the curved geodesic X-ray transform for radial sources.** Let `n` be a simple
Herglotz radial index on `[0, R]` with `ρ = r n` having a Lipschitz derivative
(`IsC2SimpleHerglotzRadial`), in a real inner product space of dimension at least `2`, and let
`0 < r₀ < R`. There are constants `C₁, C₂ ≥ 0` and `h₀ > 0`, depending only on `n`, `R`, `r₀`, such
that every radial source `f(x) = g(‖x‖)` with `g` continuous, `|g| ≤ G` and `L`-Lipschitz on
`[r₀, R]`, whose X-ray integrals along all length-minimizing boundary-to-boundary curves are at
most `δ` in absolute value, satisfies `|g r| ≤ C₁ δ / h + C₂ (L + G) h` on `[r₀, R]` for every
`h ∈ (0, h₀]`. Radial sources only. -/
theorem curved_herglotz_xray_stability_radial {n : ℝ → ℝ} {R r₀ : ℝ} (hR : 0 < R)
    (h : IsC2SimpleHerglotzRadial n R) (e₁ e₂ : V) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (he₁₂ : inner ℝ e₁ e₂ = 0) (hr₀ : r₀ ∈ Ioo 0 R) :
    ∃ C₁ C₂ h₀ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < h₀ ∧
      ∀ (g : ℝ → ℝ) (G L δ : ℝ), ContinuousOn g (Icc 0 R) →
        (∀ r ∈ Icc r₀ R, |g r| ≤ G) →
        (∀ r₁ ∈ Icc r₀ R, ∀ r₂ ∈ Icc r₀ R, |g r₁ - g r₂| ≤ L * |r₁ - r₂|) →
        (∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
          ∀ c : AdmissibleRadialCurve R x y, radialLen n c.γ c.γ' = radialBdryDist n R x y →
            |geodesicXRayIntegral n (fun z => g ‖z‖) c.γ c.γ'| ≤ δ) →
        ∀ η ∈ Ioc 0 h₀, ∀ r ∈ Icc r₀ R, |g r| ≤ C₁ * δ / η + C₂ * (L + G) * η := by
  have hsimple := h.simple
  obtain ⟨ρ', hρd, hρ'c, hρ'pos, Lρ', hLρ', hρ'lip⟩ := h.exists_rho_deriv_lip
  obtain ⟨hm, m, hm0, hlin⟩ := rho_strictMono_and_linear_lower hR hρd hρ'c hρ'pos
  obtain ⟨ρinv, Lq, hmem, hleft, hinv_mono, hinv_cont, hLq, hq_cont, hq_lip⟩ :=
    exists_rho_inv_q_lipschitz hR hsimple.cont hρd hρ'c hρ'pos hLρ' hρ'lip
  set P := rho n R with hPdef
  set a := rho n r₀ with hadef
  set q : ℝ → ℝ := fun u => ρinv u * ρ' (ρinv u) with hqdef
  have hr₀I : r₀ ∈ Icc 0 R := ⟨hr₀.1.le, hr₀.2.le⟩
  have hRI : R ∈ Icc 0 R := ⟨hR.le, le_rfl⟩
  have ha0 : 0 < a := by
    have := hm ⟨le_rfl, hR.le⟩ hr₀I hr₀.1; rwa [rho_zero] at this
  have haP : a < P := hm hr₀I hRI hr₀.2
  have hIcc : Icc a P ⊆ Icc 0 P := Icc_subset_Icc_left ha0.le
  have hmaps : ∀ u ∈ Icc a P, ρinv u ∈ Icc r₀ R := by
    intro u hu
    refine ⟨?_, (hmem u (hIcc hu)).1.2⟩
    rw [← hleft r₀ hr₀I]
    exact hinv_mono.monotoneOn ⟨ha0.le, haP.le⟩ (hIcc hu) hu.1
  have hq_pos : ∀ u ∈ Icc a P, 0 < q u := by
    intro u hu
    have hx := hmem u (hIcc hu)
    have hne : ρinv u ≠ 0 := by
      intro h0; have := hx.2; rw [h0, rho_zero] at this; linarith [hu.1]
    exact mul_pos (lt_of_le_of_ne hx.1.1 (Ne.symm hne)) (hρ'pos _ hx.1)
  have hqc : ContinuousOn q (Icc a P) := hq_cont.mono hIcc
  obtain ⟨umin, humin, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, ⟨le_rfl, haP.le⟩⟩ hqc
  obtain ⟨umax, humax, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, ⟨le_rfl, haP.le⟩⟩ hqc
  set qmin := q umin
  set Qmax := q umax
  have hqmin : 0 < qmin := hq_pos umin humin
  have hq_lo : ∀ u ∈ Icc a P, qmin ≤ q u := fun u hu => hmin hu
  have hq_hi : ∀ u ∈ Icc a P, q u ≤ Qmax := fun u hu => hmax hu
  have hLi : ∀ u ∈ Icc a P, ∀ v ∈ Icc a P, |ρinv u - ρinv v| ≤ m⁻¹ * |u - v| := by
    have key : ∀ u ∈ Icc a P, ∀ v ∈ Icc a P, u ≤ v → |ρinv u - ρinv v| ≤ m⁻¹ * |u - v| := by
      intro u hu v hv huv
      have hxu := hmem u (hIcc hu); have hxv := hmem v (hIcc hv)
      have hmono := hinv_mono.monotoneOn (hIcc hu) (hIcc hv) huv
      have hl := hlin _ hxu.1 _ hxv.1 hmono
      rw [hxu.2, hxv.2] at hl
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hmono), abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 huv), le_inv_mul_iff₀ hm0]
      exact hl
    intro u hu v hv
    rcases le_total u v with huv | hvu
    · exact key u hu v hv huv
    · rw [abs_sub_comm, abs_sub_comm u]; exact key v hv u hu hvu
  have hq_lip' : ∀ u ∈ Icc a P, ∀ v ∈ Icc a P, |q u - q v| ≤ Lq * |u - v| :=
    fun u hu v hv => hq_lip u (hIcc hu) v (hIcc hv)
  set Lw := (2 * P * Qmax + P ^ 2 * Lq) / qmin ^ 2
  set M := max (P ^ 2 / qmin * m⁻¹) Lw
  set K := Qmax / a ^ 2
  have hQmax0 : 0 < Qmax := hqmin.trans_le (hq_lo umax humax)
  have hK0 : 0 ≤ K := by positivity
  have hM0 : 0 ≤ M := le_max_of_le_left
    (mul_nonneg (div_nonneg (sq_nonneg _) hqmin.le) (inv_nonneg.2 hm0.le))
  refine ⟨K * (2 * P / π), K * M, (P - a) / 2,
    mul_nonneg hK0 (div_nonneg (by linarith) pi_pos.le), mul_nonneg hK0 hM0, by linarith, ?_⟩
  intro g G L δ hg hG hL hdata η hη r hr
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG r hr)
  have hL0 : 0 ≤ L := by
    have h1 := hL r₀ ⟨le_rfl, hr₀.2.le⟩ R ⟨hr₀.2.le, le_rfl⟩
    have hpos : 0 < |r₀ - R| := abs_pos.2 (by linarith [hr₀.2])
    by_contra hneg; push Not at hneg
    nlinarith [abs_nonneg (g r₀ - g R)]
  set Hd := abelDensity ρinv ρ' g
  have hHd_cont : ContinuousOn Hd (Icc a P) := by
    have hgc : ContinuousOn (fun u => g (ρinv u)) (Icc a P) :=
      hg.comp (hinv_cont.mono hIcc) fun u hu => (hmem u (hIcc hu)).1
    exact (((continuousOn_id.pow 2).div hqc fun u hu => (hq_pos u hu).ne')).mul hgc
  have hHd_lip := abelDensity_lipschitz (q := q) (ρinv := ρinv) (ρ' := ρ') (g := g)
    ha0.le (fun _ => rfl) hqmin hq_lo hq_hi hq_lip' hLq hmaps hLi hG hL hL0
  have hAbel : ∀ p ∈ Ioo a P, |∫ u in Ioo p P, Hd u / √(u ^ 2 - p ^ 2)| ≤ δ / 2 := by
    intro p hp
    have hp' : p ∈ Ioo 0 P := ⟨ha0.trans hp.1, hp.2⟩
    have hπ := ((hsimple.exists_angle_inv hR).1 p hp').2
    obtain ⟨x, y, c, hx, hy, hmin', hI⟩ := exists_minimizing_radial_xray hR hsimple.cont hρd
      hρ'c hρ'pos hsimple.angle_strictAnti.antitoneOn hp' hπ he₁ he₂ he₁₂ hg
    have hd := hdata x hx y hy c hmin'
    rw [hI, radial_xray_eq_abel hR hsimple.cont hρd hρ'c hρ'pos hleft hp', abs_mul,
      abs_two] at hd
    linarith
  have hbound := abs_le_of_abel_data ha0 hHd_cont hHd_lip hAbel hη.1
    (by linarith [hη.2]) (rho n r) ⟨hm.monotoneOn hr₀I ⟨hr₀.1.le.trans hr.1, hr.2⟩ hr.1,
      hm.monotoneOn ⟨hr₀.1.le.trans hr.1, hr.2⟩ hRI hr.2⟩
  set u := rho n r with hudef
  have huI : u ∈ Icc a P := ⟨hm.monotoneOn hr₀I ⟨hr₀.1.le.trans hr.1, hr.2⟩ hr.1,
    hm.monotoneOn ⟨hr₀.1.le.trans hr.1, hr.2⟩ hRI hr.2⟩
  have hu0 : 0 < u := ha0.trans_le huI.1
  have hrI : r ∈ Icc 0 R := ⟨hr₀.1.le.trans hr.1, hr.2⟩
  have hgr : g r = Hd u * q u / u ^ 2 := by
    simp only [Hd, abelDensity, hudef, hleft r hrI, hqdef]
    have h1 : rho n r ≠ 0 := hu0.ne'
    have h2 : r ≠ 0 := (hr₀.1.trans_le hr.1).ne'
    have h3 := (hρ'pos r hrI).ne'
    field_simp
  have hfac : |q u / u ^ 2| ≤ K := by
    rw [abs_div, abs_of_pos (hq_pos u huI), abs_of_pos (pow_pos hu0 2)]
    exact div_le_div₀ hQmax0.le (hq_hi u huI) (pow_pos ha0 2) (pow_le_pow_left₀ ha0.le huI.1 2)
  have hLH : P ^ 2 / qmin * m⁻¹ * L + G * Lw ≤ M * (L + G) := by
    have h1 : P ^ 2 / qmin * m⁻¹ ≤ M := le_max_left _ _
    have h2 : Lw ≤ M := le_max_right _ _
    nlinarith
  rw [hgr, mul_div_assoc, abs_mul]
  have hP0 : 0 < P := ha0.trans haP
  calc |Hd u| * |q u / u ^ 2| ≤ (4 * (δ / 2) * P / (π * η) +
        (P ^ 2 / qmin * m⁻¹ * L + G * Lw) * η) * K :=
        mul_le_mul hbound hfac (abs_nonneg _) ((abs_nonneg _).trans hbound)
    _ ≤ (4 * (δ / 2) * P / (π * η) + M * (L + G) * η) * K :=
        mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_right hLH hη.1.le]) hK0
    _ = K * (2 * P / π) * δ / η + K * M * (L + G) * η := by
        field_simp
        ring

/-- **Hölder-`1/2` form.** Under the hypotheses of `curved_herglotz_xray_stability_radial`, with
`S = L + G > 0` and `0 ≤ δ ≤ h₀² S`: `|g r| ≤ C √(δ S)` on `[r₀, R]`, with `C` depending only on
`n`, `R`, `r₀`. Radial sources only. -/
theorem curved_herglotz_xray_holder_radial {n : ℝ → ℝ} {R r₀ : ℝ} (hR : 0 < R)
    (h : IsC2SimpleHerglotzRadial n R) (e₁ e₂ : V) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (he₁₂ : inner ℝ e₁ e₂ = 0) (hr₀ : r₀ ∈ Ioo 0 R) :
    ∃ C h₀ : ℝ, 0 ≤ C ∧ 0 < h₀ ∧
      ∀ (g : ℝ → ℝ) (G L δ : ℝ), ContinuousOn g (Icc 0 R) →
        (∀ r ∈ Icc r₀ R, |g r| ≤ G) →
        (∀ r₁ ∈ Icc r₀ R, ∀ r₂ ∈ Icc r₀ R, |g r₁ - g r₂| ≤ L * |r₁ - r₂|) →
        (∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
          ∀ c : AdmissibleRadialCurve R x y, radialLen n c.γ c.γ' = radialBdryDist n R x y →
            |geodesicXRayIntegral n (fun z => g ‖z‖) c.γ c.γ'| ≤ δ) →
        0 < L + G → 0 ≤ δ → δ ≤ h₀ ^ 2 * (L + G) →
        ∀ r ∈ Icc r₀ R, |g r| ≤ C * √(δ * (L + G)) := by
  obtain ⟨C₁, C₂, h₀, hC₁, hC₂, hh₀, hmain⟩ :=
    curved_herglotz_xray_stability_radial hR h e₁ e₂ he₁ he₂ he₁₂ hr₀
  refine ⟨C₁ + C₂, h₀, by linarith, hh₀, ?_⟩
  intro g G L δ hg hG hL hdata hS hδ hδh r hr
  set S := L + G with hSdef
  have hmain' := hmain g G L δ hg hG hL hdata
  rcases eq_or_lt_of_le hδ with hδ0 | hδ0
  · -- `δ = 0`: let `η → 0`
    subst hδ0
    rw [zero_mul, Real.sqrt_zero, mul_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set η := min h₀ (ε / (C₂ * S + 1)) with hηdef
    have hη0 : 0 < η := lt_min hh₀ (div_pos hε (by positivity))
    have hb := hmain' η ⟨hη0, min_le_left _ _⟩ r hr
    rw [mul_zero, zero_div, zero_add] at hb
    have hηle : η ≤ ε / (C₂ * S + 1) := min_le_right _ _
    have h1 : C₂ * S * η ≤ ε := by
      calc C₂ * S * η ≤ (C₂ * S + 1) * (ε / (C₂ * S + 1)) := by
            apply mul_le_mul (by linarith) hηle hη0.le (by positivity)
        _ = ε := by field_simp
    linarith
  · set η := √(δ / S) with hηdef
    have hη0 : 0 < η := Real.sqrt_pos.2 (div_pos hδ0 hS)
    have hηh : η ≤ h₀ := by
      rw [hηdef, Real.sqrt_le_left hh₀.le, div_le_iff₀ hS]; linarith
    have hb := hmain' η ⟨hη0, hηh⟩ r hr
    have hsq : η ^ 2 = δ / S := Real.sq_sqrt (div_nonneg hδ hS.le)
    have hSη : S * η = √(δ * S) := by
      rw [← Real.sqrt_sq (mul_nonneg hS.le hη0.le), mul_pow, hsq]
      congr 1; field_simp
    have hδη : δ / η = S * η := by
      rw [div_eq_iff hη0.ne', mul_assoc, ← sq, hsq]; field_simp
    have e : C₁ * δ / η + C₂ * S * η = (C₁ + C₂) * √(δ * S) := by
      rw [mul_div_assoc, hδη, mul_assoc C₂, hSη, ← hSη]; ring
    linarith

/-- **Concrete strongly curved instance**: the Hölder estimate holds for the medium
`n(r) = 1 + 10 r²` on the ball of radius `R` in `ℝ³`, for radial sources. -/
theorem quadIndex_xray_holder_radial_example {R r₀ : ℝ} (hR : 0 < R) (hr₀ : r₀ ∈ Ioo 0 R) :
    ∃ C h₀ : ℝ, 0 ≤ C ∧ 0 < h₀ ∧
      ∀ (g : ℝ → ℝ) (G L δ : ℝ), ContinuousOn g (Icc 0 R) →
        (∀ r ∈ Icc r₀ R, |g r| ≤ G) →
        (∀ r₁ ∈ Icc r₀ R, ∀ r₂ ∈ Icc r₀ R, |g r₁ - g r₂| ≤ L * |r₁ - r₂|) →
        (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
          ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
          ∀ c : AdmissibleRadialCurve R x y,
            radialLen (quadIndex 1 10) c.γ c.γ' = radialBdryDist (quadIndex 1 10) R x y →
            |geodesicXRayIntegral (quadIndex 1 10) (fun z => g ‖z‖) c.γ c.γ'| ≤ δ) →
        0 < L + G → 0 ≤ δ → δ ≤ h₀ ^ 2 * (L + G) →
        ∀ r ∈ Icc r₀ R, |g r| ≤ C * √(δ * (L + G)) :=
  curved_herglotz_xray_holder_radial hR
    (quadIndex_isC2SimpleHerglotzRadial hR one_pos (by norm_num))
    (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
    (by simp) (by simp) (by simp [EuclideanSpace.inner_single_left]) hr₀

end MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayStability3D
