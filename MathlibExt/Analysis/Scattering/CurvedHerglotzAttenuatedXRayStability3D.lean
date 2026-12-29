/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedHerglotzInfiniteModeXRayStability3D
public import MathlibExt.Analysis.Scattering.CurvedHerglotzAttenuatedXRayRigidity3D

/-! # Stability of the attenuated curved geodesic X-ray transform

The medium `n(‖x‖)² |dx|²` on the ball of radius `R` (`IsC2SimpleHerglotzRadial`) and the
attenuated ray integrals `attXRayIntegral n a f γ γ'` (attenuation `a(‖x‖)` per unit Riemannian
length) along length-minimizing boundary-to-boundary curves come from
`CurvedHerglotzAttenuatedXRayRigidity3D` (D10), which proves injectivity. This file proves the
quantitative counterpart, on the model of the unattenuated stability files D16, D16b and D16c
(`CurvedHerglotzInfiniteModeXRayStability3D`): for a Lipschitz radial attenuation of any sign,
attenuated data at most `δ` bound each angular mode with constants `≤ B e^{D k²}`, and sources of
angular approximation order `σ > 1` (`HasAngularJacksonBound`, the class of D16c) are uniformly
stable.

* `abel_gen_fubini`, `abs_abelKern_integral_le`: Abel–Fubini with data for a general bounded
  continuous kernel (the quantitative form of step 1 of `volterra_abel_gen_eq_zero`).
* `volterra_attKern_stability`, `volterra_medium_stability`: quantitative Abel–Volterra stability
  for the attenuated kernel `cos(k √(u² - p²) B) cosh(√(u² - p²) C)`; the Lipschitz constant of its
  Abel transform is `k² A₀ + A₁` with `A₀, A₁` independent of `k` (the attenuation contributes
  only to `A₁` and to the `k`-independent factor `cosh(P C_C)`).
* `exists_minimizing_clairaut_att_xray_le`: the reversal identity of D10,
  `I(c) + I(rev c) = K · X(f cosh L)`, with the weight bounded below,
  `K = 2 e^{-ℓ(Φ)} ≥ 2 e^{-A_a ρ(R)² π / (2p)}` when `|a| ≤ A_a`.
* `plane_mode_att_radial_abs_le`, `plane_mode_att_volterra_eq`: attenuated data at most `δ` give
  each mode's `cosh`-weighted radial integral at most `π δ e^{A_a ρ(R)² π / (2p)}`, and that
  integral is the attenuated Abel integral of `abelDensity` in `u = ρ(r)`.
* `curved_herglotz_att_xray_mode_stability_uniform`, `..._mode_holder_uniform`: per-mode
  estimates with `B`, `D`, `h₀` chosen before the mode, the plane and the source.
* `curved_herglotz_att_xray_angular_approx_bound`, `..._angular_approx_stability` (planes),
  `..._stability_shell` (whole shell, dimension `≥ 2`), and
  `quadIndex_att_xray_angular_approx_stability_example` (`n = 1 + 10 r²`, `a = 3 + 5 r²` in `ℝ³`):
  for `σ > 1`, `|f| ≤ ε` once the attenuated data are at most some `δ₀(ε) > 0`, uniformly over the
  class with fixed `G`, `L`, `A`, `σ`. The class contains sources of infinite angular degree
  (`hasAngularJacksonBound_exp_inner`, `not_hasAngularDegreeLE_exp_inner` in D16c).

As in D16c the modulus is only logarithmic, an artifact of the Gronwall step; the attenuation
costs a further constant factor `e^{A_a ρ(R)² π / (2 ρ(r₀))} e^{A₁ (ρ(R) - ρ(r₀))}`. Known on paper
in far stronger forms: the attenuated geodesic ray transform is injective on simple surfaces
(Salo–Uhlmann 2011) and, in dimension `≥ 3`, under a strictly convex foliation
(Paternain–Salo–Uhlmann–Zhou, arXiv 1605.07894); weighted ray transforms on simple manifolds that
are injective satisfy Sobolev stability estimates (Frigyik–Stefanov–Uhlmann, J. Geom. Anal. 18
(2008)). The Euclidean case `n ≡ 1` (which `IsC2SimpleHerglotzRadial` includes) has an explicit
inversion formula for the attenuated transform (Novikov, Ark. Mat. 40 (2002); injectivity also
Arbuzov–Bukhgeim–Kazantsev, Siberian Adv. Math. 8 (1998)). This file is a formalization of a
weaker, radial special case. Not covered: non-radial attenuation, sources without angular
approximation order, an explicit rate, the behaviour near the centre `r₀ → 0`. -/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.CurvedHerglotzAttenuatedXRayStability3D

open MeasureTheory Set Real Filter Topology InnerProductGeometry
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime
  MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayStability3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzNonRadialXRayStability3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzFiniteHarmonicXRayStability3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzInfiniteModeXRayStability3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzAttenuatedXRayRigidity3D

/-! ## Abel–Fubini with data for a general kernel -/

/-- **Abel–Fubini with data.** For a continuous bounded kernel `G` on the triangle, the Abel
transform of the data `d(p) = ∫_p^P G(p, u) H(u) / √(u² - p²) du` equals
`π ∫_s^P abelKern G s u · H(u) du`. -/
theorem abel_gen_fubini {G : ℝ → ℝ → ℝ} {H : ℝ → ℝ} {ε P Kmax s : ℝ}
    (hε : 0 < ε) (hKmax : 0 ≤ Kmax)
    (hG_cont : ContinuousOn (fun z : ℝ × ℝ => G z.1 z.2)
      {z : ℝ × ℝ | ε ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ P})
    (hG_bd : ∀ p u, ε ≤ p → p ≤ u → u ≤ P → |G p u| ≤ Kmax)
    (hH_cont : ContinuousOn H (Icc ε P)) (hεs : ε ≤ s) (hsP : s < P) :
    π * ∫ u in s..P, abelKern G s u * H u =
      ∫ p in Ioo s P, (2 * p / √(p ^ 2 - s ^ 2)) *
        ∫ u in Ioo p P, (G p u / √(u ^ 2 - p ^ 2)) * H u := by
  have hεP : ε < P := hεs.trans_lt hsP
  have hs : s ∈ Icc ε P := ⟨hεs, hsP.le⟩
  obtain ⟨Hmax, hHmax⟩ := isCompact_Icc.exists_bound_of_continuousOn hH_cont
  have hHmax_nn : 0 ≤ Hmax := (norm_nonneg (H ε)).trans (hHmax ε (left_mem_Icc.2 hεP.le))
  let μ := volume.restrict (Ioo s P)
  let K : ℝ → ℝ → ℝ := fun p u =>
    if p < u then
      (2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2))) *
        G p u * H u
    else 0
  have hG_tri : ContinuousOn (fun z : ℝ × ℝ => G z.1 z.2)
      {z : ℝ × ℝ | s < z.1 ∧ z.1 < z.2 ∧ z.2 < P} :=
    hG_cont.mono fun z hz => ⟨hs.1.trans hz.1.le, hz.2.1.le, hz.2.2.le⟩
  have hK_aesm : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ) := by
    let T : Set (ℝ × ℝ) := {z : ℝ × ℝ | s < z.1 ∧ z.1 < z.2 ∧ z.2 < P}
    have hT_open : IsOpen T :=
      (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_fst continuous_snd).inter
          (isOpen_lt continuous_snd continuous_const))
    let gT : ℝ × ℝ → ℝ := fun z =>
      (2 * z.1 / (√(z.1 ^ 2 - s ^ 2) * √(z.2 ^ 2 - z.1 ^ 2))) *
        G z.1 z.2 * H z.2
    have hgT_cont : ContinuousOn gT T := by
      unfold gT
      have hden : ∀ z ∈ T, √(z.1 ^ 2 - s ^ 2) * √(z.2 ^ 2 - z.1 ^ 2) ≠ 0 := fun z hz => by
        have hs0 : 0 < s := hε.trans_le hs.1
        have h1 : 0 < z.1 ^ 2 - s ^ 2 := by nlinarith [hz.1]
        have h2 : 0 < z.2 ^ 2 - z.1 ^ 2 := by nlinarith [hz.1, hz.2.1]
        exact (mul_pos (sqrt_pos.2 h1) (sqrt_pos.2 h2)).ne'
      have hnum_c : ContinuousOn (fun z : ℝ × ℝ => 2 * z.1) T :=
        continuousOn_const.mul continuous_fst.continuousOn
      have hden_c : ContinuousOn
          (fun z : ℝ × ℝ => √(z.1 ^ 2 - s ^ 2) * √(z.2 ^ 2 - z.1 ^ 2)) T :=
        (((continuous_fst.pow 2).sub continuous_const).sqrt.mul
          (((continuous_snd.pow 2).sub (continuous_fst.pow 2)).sqrt)).continuousOn
      have hcos_c : ContinuousOn (fun z : ℝ × ℝ => G z.1 z.2) T := hG_tri
      have hH_c : ContinuousOn (fun z : ℝ × ℝ => H z.2) T :=
        hH_cont.comp continuous_snd.continuousOn fun z hz =>
          ⟨hs.1.trans (hz.1.trans hz.2.1).le, hz.2.2.le⟩
      exact ((hnum_c.div hden_c hden).mul hcos_c).mul hH_c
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
        ∫ p, ‖K p u‖ ∂μ ≤ π * (Kmax * Hmax) := by
      intro u hu
      have hab := abel_weight_integrable_and_integral (hε.trans_le hs.1) hu.1
      let dom : ℝ → ℝ := fun p =>
        (Ioo s u).indicator
          (fun p => (2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2))) * (Kmax * Hmax)) p
      have hdom_int : Integrable dom μ := by
        change IntegrableOn (fun p => (Ioo s u).indicator
          (fun p => (2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2))) * (Kmax * Hmax)) p)
          (Ioo s P)
        rw [integrableOn_indicator_iff measurableSet_Ioo.nullMeasurableSet,
          inter_eq_left.2 (Ioo_subset_Ioo_right hu.2.le)]
        exact hab.1.mul_const (Kmax * Hmax)
      have hK_meas_p : AEStronglyMeasurable (fun p => K p u) μ := by
        let gP : ℝ → ℝ := fun p =>
          (2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2))) *
            G p u * H u
        have hgP_c : ContinuousOn gP (Ioo s u) := by
          unfold gP
          have hden : ∀ p ∈ Ioo s u, √(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2) ≠ 0 := fun p hp =>
            (mul_pos (sqrt_pos.2 (by nlinarith [hε.trans_le hs.1, hp.1]))
              (sqrt_pos.2 (by nlinarith [hε.trans_le hs.1, hp.1, hp.2]))).ne'
          have h1 : ContinuousOn (fun p => 2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2)))
              (Ioo s u) :=
            (continuousOn_const.mul continuousOn_id).div
              ((((continuousOn_id.pow 2).sub continuousOn_const).sqrt).mul
                (((continuousOn_const.sub (continuousOn_id.pow 2)).sqrt))) hden
          have h2 : ContinuousOn (fun p => G p u) (Ioo s u) :=
            (hG_cont.comp (continuousOn_id.prodMk continuousOn_const) fun p hp =>
              ⟨hs.1.trans hp.1.le, hp.2.le, hu.2.le⟩)
          exact (h1.mul h2).mul continuousOn_const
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
        · rw [Real.norm_eq_abs, abs_mul, abs_mul]
          have hw_nn : 0 ≤ 2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2)) :=
            div_nonneg (by linarith [hε.trans_le hs.1, hp.1]) (by positivity)
          rw [abs_of_nonneg hw_nn]
          have hHu : |H u| ≤ Hmax := by
            simpa [Real.norm_eq_abs] using hHmax u ⟨hs.1.trans hu.1.le, hu.2.le⟩
          have hc : |G p u| ≤ Kmax :=
            hG_bd p u (hs.1.trans hp.1.le) h1.le hu.2.le
          have hm1 : 2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2)) *
              |G p u| ≤
              2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2)) * Kmax :=
            mul_le_mul_of_nonneg_left hc hw_nn
          rw [← mul_assoc]
          exact mul_le_mul hm1 hHu (abs_nonneg _) (mul_nonneg hw_nn hKmax)
        · exact absurd ⟨hp.1, h1⟩ h2
        · exact absurd h2.2 h1
        · simp
      have hint_p : Integrable (fun p => K p u) μ := hdom_int.mono' hK_meas_p hbd
      refine ⟨hint_p, ?_⟩
      have hle := MeasureTheory.integral_mono_ae hint_p.norm hdom_int hbd
      refine hle.trans ?_
      have hdom_eq : ∫ p, dom p ∂μ = π * (Kmax * Hmax) := by
        dsimp only [dom, μ]
        rw [MeasureTheory.integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_self_of_subset_left (Ioo_subset_Ioo_right hu.2.le),
          MeasureTheory.integral_mul_const, hab.2]
      exact hdom_eq.le
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact (hcol u hu).1
    · refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := π * (Kmax * Hmax))).mono'
        (hK_aesm.prod_swap.norm.integral_prod_right') ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [Real.norm_of_nonneg (MeasureTheory.integral_nonneg fun _ => norm_nonneg _)]
      exact (hcol u hu).2
  have hswap := MeasureTheory.integral_integral_swap hK_int
  have hLHS : ∫ p, ∫ u, K p u ∂μ ∂μ = ∫ p in Ioo s P, (2 * p / √(p ^ 2 - s ^ 2)) *
      ∫ u in Ioo p P, (G p u / √(u ^ 2 - p ^ 2)) * H u := by
    refine setIntegral_congr_fun measurableSet_Ioo fun p hp => ?_
    have hinner : ∫ u, K p u ∂μ =
        (2 * p / √(p ^ 2 - s ^ 2)) *
          ∫ u in Ioo p P,
            (G p u / √(u ^ 2 - p ^ 2)) * H u := by
      rw [← MeasureTheory.integral_const_mul]
      dsimp only [μ]
      have hind : ∫ u in Ioo s P, K p u = ∫ u in Ioo p P,
          (2 * p / √(p ^ 2 - s ^ 2)) *
            ((G p u / √(u ^ 2 - p ^ 2)) * H u) := by
        have hsub_eq : ∫ u in Ioo s P, K p u =
            ∫ u in Ioo s P, (Ioo p P).indicator
              (fun u => (2 * p / √(p ^ 2 - s ^ 2)) *
                ((G p u / √(u ^ 2 - p ^ 2)) * H u)) u := by
          refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
          simp only [K, Set.indicator, mem_Ioo]
          split_ifs with h1 h2 h2
          · ring
          · exact absurd ⟨h1, hu.2⟩ h2
          · exact absurd h2.1 h1
          · rfl
        rw [hsub_eq, MeasureTheory.setIntegral_indicator measurableSet_Ioo,
          inter_eq_right.2 (Ioo_subset_Ioo_left hp.1.le)]
      exact hind
    exact hinner
  -- RHS (`∫ u, ∫ p, K p u`) equals `π * ∫ u in s..P, abelKern G s u * H u`
  have hRHS : ∫ u, ∫ p, K p u ∂μ ∂μ = π * ∫ u in s..P, abelKern G s u * H u := by
    rw [intervalIntegral.integral_of_le hsP.le, integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have hinner : ∫ p in Ioo s P, K p u =
        (∫ p in Ioo s u,
          (2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2))) *
            G p u) * H u := by
      rw [← MeasureTheory.integral_mul_const]
      have hsub_eq : ∫ p in Ioo s P, K p u =
          ∫ p in Ioo s P, (Ioo s u).indicator
            (fun p => (2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2))) *
              G p u * H u) p := by
        refine setIntegral_congr_fun measurableSet_Ioo fun p hp => ?_
        simp only [K, Set.indicator, mem_Ioo]
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd ⟨hp.1, h1⟩ h2
        · exact absurd h2.2 h1
        · rfl
      rw [hsub_eq, MeasureTheory.setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.2 (Ioo_subset_Ioo_right hu.2.le)]
    dsimp only [μ]
    rw [hinner, abel_inner_integral_gen G (hε.trans_le hs.1) hu.1]
    ring
  rw [← hRHS, ← hswap]; exact hLHS

/-- Data at most `η` give `|∫_s^P abelKern G s u · H(u) du| ≤ 2ηP/π`. -/
theorem abs_abelKern_integral_le {G : ℝ → ℝ → ℝ} {H : ℝ → ℝ} {ε P Kmax s η : ℝ}
    (hε : 0 < ε) (hKmax : 0 ≤ Kmax)
    (hG_cont : ContinuousOn (fun z : ℝ × ℝ => G z.1 z.2)
      {z : ℝ × ℝ | ε ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ P})
    (hG_bd : ∀ p u, ε ≤ p → p ≤ u → u ≤ P → |G p u| ≤ Kmax)
    (hH_cont : ContinuousOn H (Icc ε P)) (hεs : ε ≤ s) (hsP : s < P)
    (hdata : ∀ p ∈ Ioo s P, |∫ u in Ioo p P, (G p u / √(u ^ 2 - p ^ 2)) * H u| ≤ η) :
    |∫ u in s..P, abelKern G s u * H u| ≤ 2 * η * P / π := by
  have hs0 : 0 < s := hε.trans_le hεs
  obtain ⟨hwi, hw⟩ := abel_weight hs0 hsP.le
  have hle := norm_integral_le_of_norm_le (hwi.mul_const η) (μ := volume.restrict (Ioo s P))
    (f := fun p => (2 * p / √(p ^ 2 - s ^ 2)) *
      ∫ u in Ioo p P, (G p u / √(u ^ 2 - p ^ 2)) * H u)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (by linarith [hp.1])
        (sqrt_nonneg _))]
      exact mul_le_mul_of_nonneg_left (hdata p hp) (div_nonneg (by linarith [hp.1])
        (sqrt_nonneg _)))
  rw [Real.norm_eq_abs, MeasureTheory.integral_mul_const, hw,
    ← abel_gen_fubini hε hKmax hG_cont hG_bd hH_cont hεs hsP, abs_mul,
    abs_of_pos pi_pos] at hle
  have hsq : √(P ^ 2 - s ^ 2) ≤ P := by
    rw [Real.sqrt_le_left (hs0.trans hsP).le]; nlinarith
  have hη : 0 ≤ η := (abs_nonneg _).trans (hdata ((s + P) / 2) ⟨by linarith, by linarith⟩)
  rw [le_div_iff₀ pi_pos]
  nlinarith [mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ 2 * η)]

/-! ## Quantitative Abel–Volterra stability for the attenuated kernel -/

/-- The Abel transform of the attenuated kernel is `1` on the whole diagonal. -/
theorem abelKern_attKern_diag (k : ℕ) (B C : ℝ → ℝ → ℝ) (s : ℝ) :
    abelKern (attKern k B C) s s = 1 := by
  unfold abelKern
  have h1 : ∀ α : ℝ, attKern k B C (sqrtMix s s α) s = 1 := fun α => by
    unfold attKern
    have h : s ^ 2 - sqrtMix s s α ^ 2 = 0 := by
      rw [sqrtMix_sq]; nlinarith [Real.sin_sq_add_cos_sq α]
    simp [h]
  simp only [h1, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
  field_simp

/-- **Quantitative Abel–Volterra stability for the attenuated kernel.** With
`Mk = cosh(P C_C) (k² (2P C_B² + 2P² C_B L_B) + (2P C_C² + 2P² C_C L_C))`, data
`|∫_p^P attKern(p, u) H(u) / √(u² - p²) du| ≤ η` on `(ε, P)`, `|H| ≤ G` and `H` `L`-Lipschitz
give `|H| ≤ (4ηP/(πh) + (Mk G + L) h) exp((Mk + 1)(P - ε))` for `0 < h ≤ P - ε`. -/
theorem volterra_attKern_stability {k : ℕ} {B C : ℝ → ℝ → ℝ} {ε P CB LB CC LC : ℝ}
    (hε : 0 < ε) (hεP : ε < P)
    (hCB : 0 ≤ CB) (hLB : 0 ≤ LB) (hCC : 0 ≤ CC) (hLC : 0 ≤ LC)
    (hB_cont : ContinuousOn (fun z : ℝ × ℝ => B z.1 z.2)
      {z : ℝ × ℝ | ε ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ P})
    (hC_cont : ContinuousOn (fun z : ℝ × ℝ => C z.1 z.2)
      {z : ℝ × ℝ | ε ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ P})
    (hB_bd : ∀ p u, ε ≤ p → p ≤ u → u ≤ P → |B p u| ≤ CB)
    (hC_bd : ∀ p u, ε ≤ p → p ≤ u → u ≤ P → |C p u| ≤ CC)
    (hB_lip : ∀ p₁ p₂ u, ε ≤ p₁ → ε ≤ p₂ → p₁ ≤ u → p₂ ≤ u → u ≤ P →
      |B p₁ u - B p₂ u| ≤ LB * |p₁ - p₂|)
    (hC_lip : ∀ p₁ p₂ u, ε ≤ p₁ → ε ≤ p₂ → p₁ ≤ u → p₂ ≤ u → u ≤ P →
      |C p₁ u - C p₂ u| ≤ LC * |p₁ - p₂|) :
    ∀ (H : ℝ → ℝ) (G L η h : ℝ), ContinuousOn H (Icc ε P) →
      (∀ u ∈ Icc ε P, |H u| ≤ G) →
      (∀ u ∈ Icc ε P, ∀ v ∈ Icc ε P, |H u - H v| ≤ L * |u - v|) →
      (∀ p ∈ Ioo ε P, |∫ u in Ioo p P, (attKern k B C p u / √(u ^ 2 - p ^ 2)) * H u| ≤ η) →
      0 < h → h ≤ P - ε →
      ∀ s ∈ Icc ε P, |H s| ≤
        (4 * η * P / (π * h) +
          (Real.cosh (P * CC) * ((k : ℝ) ^ 2 * (2 * P * CB ^ 2 + 2 * P ^ 2 * CB * LB) +
            (2 * P * CC ^ 2 + 2 * P ^ 2 * CC * LC)) * G + L) * h) *
        Real.exp ((Real.cosh (P * CC) * ((k : ℝ) ^ 2 * (2 * P * CB ^ 2 + 2 * P ^ 2 * CB * LB) +
            (2 * P * CC ^ 2 + 2 * P ^ 2 * CC * LC)) + 1) * (P - ε)) := by
  intro H G L η h hH hG hL hdata hh hhP
  have hGk := attKern_continuousOn (k := k) hB_cont hC_cont
  have hP : 0 ≤ P := (hε.trans hεP).le
  set Mk := Real.cosh (P * CC) * ((k : ℝ) ^ 2 * (2 * P * CB ^ 2 + 2 * P ^ 2 * CB * LB) +
    (2 * P * CC ^ 2 + 2 * P ^ 2 * CC * LC)) with hMk
  have hMk_nn : 0 ≤ Mk := mul_nonneg (Real.cosh_pos _).le (by positivity)
  have hA_lip : ∀ s₁ s₂ u : ℝ, ε ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ u → u ≤ P →
      |abelKern (attKern k B C) s₁ u - abelKern (attKern k B C) s₂ u| ≤ Mk * (s₂ - s₁) := by
    refine abelKern_lipschitz_of hε hGk fun s₁ s₂ u h1 h12 h2u huP α => ?_
    have hs₁ : 0 < s₁ := hε.trans_le h1
    have hs₂ : 0 < s₂ := hs₁.trans_le h12
    have hm₁ := sqrtMix_mem_tri (α := α) hε h1 (h12.trans h2u) huP
    have hm₂ := sqrtMix_mem_tri (α := α) hε (h1.trans h12) h2u huP
    refine (attKern_lipschitz hε hB_bd hC_bd hB_lip hC_lip hm₁.1 hm₂.1 hm₁.2.1 hm₂.2.1
      huP).trans ?_
    refine (mul_le_mul_of_nonneg_left (abs_sqrtMix_sub_le hs₁ hs₂ (h12.trans h2u) h2u)
      hMk_nn).trans ?_
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h12)]
  have hη : 0 ≤ η := (abs_nonneg _).trans (hdata ((ε + P) / 2) ⟨by linarith, by linarith⟩)
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG ε ⟨le_rfl, hεP.le⟩)
  have hL0 : 0 ≤ L := by
    by_contra hneg; push Not at hneg
    have := hL ε ⟨le_rfl, hεP.le⟩ P ⟨hεP.le, le_rfl⟩
    have hpos : 0 < |ε - P| := abs_pos.2 (by linarith)
    nlinarith [abs_nonneg (H ε - H P)]
  have hP0 : 0 < P := hε.trans hεP
  have hD : ∀ t ∈ Icc ε P,
      |∫ u in t..P, abelKern (attKern k B C) t u * H u| ≤ 2 * η * P / π := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | htP
    · rw [intervalIntegral.integral_same, abs_zero]; positivity
    · exact abs_abelKern_integral_le hε (Real.cosh_pos _).le hGk
        (fun p u hp hpu huP => abs_attKern_le hε hC_bd hp hpu huP) hH ht.1 htP
        fun p hp => hdata p ⟨ht.1.trans_lt hp.1, hp.2⟩
  have hstep := abs_le_of_volterra_data (A := abelKern (attKern k B C))
    (abelKern_attKern_diag k B C) hA_lip
    (fun t ht => abelKern_continuousOn_snd_of hε hGk ht) hH hG hL hMk_nn hD hh hhP
  have hE : 0 ≤ 2 * (2 * η * P / π) / h + (Mk * G + L) * h := by positivity
  have hgr := abs_le_of_integral_gronwall hεP.le hH hMk_nn hE hstep
  intro s hs
  have e : 2 * (2 * η * P / π) / h = 4 * η * P / (π * h) := by
    field_simp; ring
  rw [← e]
  exact hgr s hs

/-- **Quantitative Volterra stability for the medium's kernels**, with the `k`-dependence of the
constant explicit: there are `A₀, A₁ ≥ 0`, independent of `k`, such that the stability bound of
`volterra_attKern_stability` holds with `Mk = k² A₀ + A₁` for the phase factor `betaKern q` and the
optical-depth factor `depthKern (g w² / q)`. -/
theorem volterra_medium_stability {q g : ℝ → ℝ} {ε P Lq Lg : ℝ} (hε : 0 < ε) (hεP : ε < P)
    (hLq : 0 ≤ Lq) (hq_cont : ContinuousOn q (Icc ε P)) (hq_pos : ∀ w ∈ Icc ε P, 0 < q w)
    (hq_lip : ∀ w₁ ∈ Icc ε P, ∀ w₂ ∈ Icc ε P, |q w₁ - q w₂| ≤ Lq * |w₁ - w₂|)
    (hLg : 0 ≤ Lg) (hg_cont : ContinuousOn g (Icc ε P))
    (hg_lip : ∀ w₁ ∈ Icc ε P, ∀ w₂ ∈ Icc ε P, |g w₁ - g w₂| ≤ Lg * |w₁ - w₂|) :
    ∃ A₀ A₁ : ℝ, 0 ≤ A₀ ∧ 0 ≤ A₁ ∧ ∀ (k : ℕ) (H : ℝ → ℝ) (G L η h : ℝ),
      ContinuousOn H (Icc ε P) → (∀ u ∈ Icc ε P, |H u| ≤ G) →
      (∀ u ∈ Icc ε P, ∀ v ∈ Icc ε P, |H u - H v| ≤ L * |u - v|) →
      (∀ p ∈ Ioo ε P, |∫ u in Ioo p P,
        (attKern k (betaKern q) (depthKern fun w => g w * w ^ 2 / q w) p u /
          √(u ^ 2 - p ^ 2)) * H u| ≤ η) →
      0 < h → h ≤ P - ε →
      ∀ s ∈ Icc ε P, |H s| ≤
        (4 * η * P / (π * h) + (((k : ℝ) ^ 2 * A₀ + A₁) * G + L) * h) *
          Real.exp (((k : ℝ) ^ 2 * A₀ + A₁ + 1) * (P - ε)) := by
  have hP0 : 0 < P := hε.trans hεP
  -- phase factor, from D6
  obtain ⟨CB, LB, hCB, hLB, hB_bd, hB_lip⟩ :=
    betaKern_bound_and_lipschitz hε hεP.le hLq hq_cont hq_pos hq_lip
  obtain ⟨LB2, hLB2, hB_jlip⟩ := betaKern_joint_lipschitz hε hεP.le hLq hq_cont hq_pos hq_lip
  have hB_cont : ContinuousOn (fun z : ℝ × ℝ => betaKern q z.1 z.2)
      {z : ℝ × ℝ | ε ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ P} := by
    refine Metric.continuousOn_iff.2 fun z hz δ hδ => ?_
    refine ⟨δ / (2 * (LB2 + 1)), div_pos hδ (by linarith), fun z' hz' hzz' => ?_⟩
    rw [Real.dist_eq]
    have h1 := hB_jlip z'.1 z'.2 z.1 z.2 hz'.1 hz'.2.1 hz'.2.2 hz.1 hz.2.1 hz.2.2
    have hd1 : |z'.1 - z.1| < δ / (2 * (LB2 + 1)) := by
      rw [← Real.dist_eq]; exact (le_max_left _ _).trans_lt (by rwa [← Prod.dist_eq])
    have hd2 : |z'.2 - z.2| < δ / (2 * (LB2 + 1)) := by
      rw [← Real.dist_eq]; exact (le_max_right _ _).trans_lt (by rwa [← Prod.dist_eq])
    have hsum : δ / (2 * (LB2 + 1)) + δ / (2 * (LB2 + 1)) = δ / (LB2 + 1) := by
      field_simp [(by linarith : LB2 + 1 ≠ 0)]; ring
    calc |betaKern q z'.1 z'.2 - betaKern q z.1 z.2|
        ≤ LB2 * (|z'.1 - z.1| + |z'.2 - z.2|) := h1
      _ ≤ LB2 * (δ / (LB2 + 1)) := by
          rw [← hsum]; exact mul_le_mul_of_nonneg_left (by linarith) hLB2
      _ < (LB2 + 1) * (δ / (LB2 + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) (div_pos hδ (by linarith))
      _ = δ := mul_div_cancel₀ δ (by linarith)
  -- optical-depth factor
  obtain ⟨qmin, hqmin_pos, hqmin⟩ : ∃ c > 0, ∀ w ∈ Icc ε P, c ≤ q w := by
    obtain ⟨w₀, hw₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨ε, left_mem_Icc.2 hεP.le⟩ hq_cont
    exact ⟨q w₀, hq_pos w₀ hw₀, fun w hw => hmin hw⟩
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  have hMg' : ∀ w ∈ Icc ε P, |g w| ≤ Mg := fun w hw => by
    simpa [Real.norm_eq_abs] using hMg w hw
  have hMg_nn : 0 ≤ Mg := (abs_nonneg _).trans (hMg' ε ⟨le_rfl, hεP.le⟩)
  let φ : ℝ → ℝ := fun w => (g w * w ^ 2 / q w) / w
  have hφ_eq : ∀ w ∈ Icc ε P, φ w = g w * w * (1 / q w) := fun w hw => by
    have hw0 : w ≠ 0 := (hε.trans_le hw.1).ne'
    have hq0 : q w ≠ 0 := (hq_pos w hw).ne'
    simp only [φ]; field_simp
  have hφ_cont : ContinuousOn φ (Icc ε P) := by
    refine ContinuousOn.congr ?_ hφ_eq
    exact (hg_cont.mul continuousOn_id).mul
      (continuousOn_const.div hq_cont fun w hw => (hq_pos w hw).ne')
  -- bounds and Lipschitz constants of the three factors
  have hinv_bd : ∀ w ∈ Icc ε P, |1 / q w| ≤ 1 / qmin := fun w hw => by
    rw [abs_of_pos (one_div_pos.2 (hq_pos w hw))]
    exact one_div_le_one_div_of_le hqmin_pos (hqmin w hw)
  have hinv_lip : ∀ w₁ ∈ Icc ε P, ∀ w₂ ∈ Icc ε P,
      |1 / q w₁ - 1 / q w₂| ≤ (Lq / qmin ^ 2) * |w₁ - w₂| := fun w₁ h₁ w₂ h₂ => by
    have hq₁ := hq_pos w₁ h₁
    have hq₂ := hq_pos w₂ h₂
    rw [div_sub_div _ _ hq₁.ne' hq₂.ne', one_mul, mul_one, abs_div, abs_of_pos (mul_pos hq₁ hq₂),
      abs_sub_comm]
    have hden : qmin ^ 2 ≤ q w₁ * q w₂ := by
      rw [sq]; exact mul_le_mul (hqmin w₁ h₁) (hqmin w₂ h₂) hqmin_pos.le hq₁.le
    rw [div_le_iff₀ (mul_pos hq₁ hq₂)]
    calc |q w₁ - q w₂| ≤ Lq * |w₁ - w₂| := hq_lip w₁ h₁ w₂ h₂
      _ = (Lq / qmin ^ 2) * |w₁ - w₂| * qmin ^ 2 := by field_simp
      _ ≤ (Lq / qmin ^ 2) * |w₁ - w₂| * (q w₁ * q w₂) :=
          mul_le_mul_of_nonneg_left hden (by positivity)
  have hgw_bd : ∀ w ∈ Icc ε P, |g w * w| ≤ Mg * P := fun w hw => by
    rw [abs_mul, abs_of_pos (hε.trans_le hw.1)]
    exact mul_le_mul (hMg' w hw) hw.2 (hε.trans_le hw.1).le hMg_nn
  have hgw_lip : ∀ w₁ ∈ Icc ε P, ∀ w₂ ∈ Icc ε P,
      |g w₁ * w₁ - g w₂ * w₂| ≤ (Mg + P * Lg) * |w₁ - w₂| := fun w₁ h₁ w₂ h₂ => by
    have := abs_mul_sub_mul_le (f₁ := g w₁) (f₂ := g w₂) (g₁ := w₁) (g₂ := w₂) (hMg' w₁ h₁)
      (by rw [abs_of_pos (hε.trans_le h₂.1)]; exact h₂.2 : |w₂| ≤ P)
    have h2 := mul_le_mul_of_nonneg_left (hg_lip w₁ h₁ w₂ h₂) hP0.le
    nlinarith [abs_nonneg (w₁ - w₂)]
  set Lφ := (Mg * P) * (Lq / qmin ^ 2) + (1 / qmin) * (Mg + P * Lg)
  have hLφ : 0 ≤ Lφ := by positivity
  have hφ_lip : ∀ w₁ ∈ Icc ε P, ∀ w₂ ∈ Icc ε P, |φ w₁ - φ w₂| ≤ Lφ * |w₁ - w₂| :=
    fun w₁ h₁ w₂ h₂ => by
      rw [hφ_eq w₁ h₁, hφ_eq w₂ h₂]
      have := abs_mul_sub_mul_le (f₁ := g w₁ * w₁) (f₂ := g w₂ * w₂) (g₁ := 1 / q w₁)
        (g₂ := 1 / q w₂) (hgw_bd w₁ h₁) (hinv_bd w₂ h₂)
      have e1 := mul_le_mul_of_nonneg_left (hinv_lip w₁ h₁ w₂ h₂) (by positivity : 0 ≤ Mg * P)
      have e2 := mul_le_mul_of_nonneg_left (hgw_lip w₁ h₁ w₂ h₂) (by positivity : 0 ≤ 1 / qmin)
      nlinarith [abs_nonneg (w₁ - w₂)]
  have hφ_bd : ∀ w ∈ Icc ε P, |φ w| ≤ Mg * P * (1 / qmin) := fun w hw => by
    rw [hφ_eq w hw, abs_mul]
    exact mul_le_mul (hgw_bd w hw) (hinv_bd w hw) (abs_nonneg _) (by positivity)
  set CC := π / 2 * (Mg * P * (1 / qmin)) with hCCdef
  set LC := π / 2 * Lφ with hLCdef
  have hCC : 0 ≤ CC := by positivity
  have hLC : 0 ≤ LC := by positivity
  refine ⟨Real.cosh (P * CC) * (2 * P * CB ^ 2 + 2 * P ^ 2 * CB * LB),
    Real.cosh (P * CC) * (2 * P * CC ^ 2 + 2 * P ^ 2 * CC * LC),
    mul_nonneg (Real.cosh_pos _).le (by positivity),
    mul_nonneg (Real.cosh_pos _).le (by positivity), ?_⟩
  intro k H G L η h hH hG hL hdata hh hhP s hs
  have hst := volterra_attKern_stability (k := k) (CB := CB) (LB := LB) (CC := CC) (LC := LC)
    hε hεP hCB hLB hCC hLC hB_cont (cosAvg_continuousOn hε hφ_cont)
    (fun p u hp hpu huP => hB_bd p ⟨hp, hpu.trans huP⟩ u ⟨hp.trans hpu, huP⟩ hpu)
    (fun p u hp hpu huP => abs_cosAvg_le hε hφ_bd hp hpu huP)
    (fun p₁ p₂ u h1 h2 h1u h2u huP => hB_lip p₁ ⟨h1, h1u.trans huP⟩ p₂ ⟨h2, h2u.trans huP⟩ u
      ⟨h1.trans h1u, huP⟩ h1u h2u)
    (fun p₁ p₂ u h1 h2 h1u h2u huP => abs_cosAvg_sub_le hε hφ_cont hφ_lip hLφ h1 h2 h1u h2u huP)
    H G L η h hH hG hL hdata hh hhP s hs
  have e : Real.cosh (P * CC) * ((k : ℝ) ^ 2 * (2 * P * CB ^ 2 + 2 * P ^ 2 * CB * LB) +
      (2 * P * CC ^ 2 + 2 * P ^ 2 * CC * LC)) =
      (k : ℝ) ^ 2 * (Real.cosh (P * CC) * (2 * P * CB ^ 2 + 2 * P ^ 2 * CB * LB)) +
        Real.cosh (P * CC) * (2 * P * CC ^ 2 + 2 * P ^ 2 * CC * LC) := by ring
  rw [e] at hst
  exact hst

/-! ## The attenuated sum identity with a lower bound on the weight -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- `exists_minimizing_clairaut_att_xray` with the weight `K = 2 e^{-ℓ(Φ)}` bounded below: if
`|a| ≤ A_a` on `[0, R]`, then `K ≥ 2 e^{-A_a ρ(R)² π / (2p)}` (the optical depth `ℓ(Φ)` is an
integral over `Φ < π/2` of `a ρ²/p`). -/
theorem exists_minimizing_clairaut_att_xray_le {n ρ' att : ℝ → ℝ} {R p Aa : ℝ} {u₁ u₂ : V}
    {f : V → ℝ}
    (hR : 0 < R) (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hanti : AntitoneOn (rayAngle n R) (Ioo 0 (rho n R)))
    (hp : p ∈ Ioo 0 (rho n R)) (hπ : rayAngle n R p < π)
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hu₁₂ : inner ℝ u₁ u₂ = 0)
    (hatt : ContinuousOn att (Icc 0 R)) (hAa : ∀ r ∈ Icc 0 R, |att r| ≤ Aa)
    (hf : ContinuousOn f (Metric.closedBall 0 R)) :
    ∃ (x y : V) (c : AdmissibleRadialCurve R x y) (K : ℝ),
      x ∈ Metric.sphere (0 : V) R ∧ y ∈ Metric.sphere (0 : V) R ∧
      radialLen n c.γ c.γ' = radialBdryDist n R x y ∧ 0 < K ∧
      2 * Real.exp (-(Aa * rho n R ^ 2 * π / (2 * p))) ≤ K ∧
      attXRayIntegral n att f c.γ c.γ' + attXRayIntegral n att f (revCurve c).γ (revCurve c).γ' =
        K * ∫ r in Ioo (turn n R p) R,
          (f (r • (Real.cos (∫ s in (turn n R p)..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))) • u₁ +
              Real.sin (∫ s in (turn n R p)..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))) • u₂)) +
           f (r • (Real.cos (-(∫ s in (turn n R p)..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2)))) • u₁ +
              Real.sin (-(∫ s in (turn n R p)..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2)))) • u₂))) *
          Real.cosh (∫ s in (turn n R p)..r,
            att s * rhoE n R s ^ 2 / (s * √(rhoE n R s ^ 2 - p ^ 2))) *
          (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2)) := by
  obtain ⟨hm, -, -, -⟩ := rho_strictMono_and_linear_lower hR hρd hρ'c hρ'pos
  obtain ⟨hrp, hρrp, hAi, -, -, hApos⟩ :=
    smooth_herglotz_integrability hR hn hρd hρ'c hρ'pos hp
  set r_p := turn n R p
  set Φ := rayAngle n R p / 2 with hΦdef
  have hΦ0 : 0 < Φ := by rw [hΦdef]; linarith
  have hp0 : 0 < p := hp.1
  have hcE := rhoE_continuous hR.le hn
  let u_dir : ℝ → V := fun a => Real.cos a • u₁ + Real.sin a • u₂
  have hu_norm : ∀ a : ℝ, ‖u_dir a‖ = 1 := fun a => by
    have hsq : ‖u_dir a‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        hu₁, hu₂, hu₁₂, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
      linarith [Real.sin_sq_add_cos_sq a]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
  set f_ψ : ℝ → ℝ := fun s => p / (s * √(rhoE n R s ^ 2 - p ^ 2)) with hfψdef
  set ψ : ℝ → ℝ := fun r => ∫ s in r_p..r, f_ψ s with hψdef
  have hψ_0 : ψ r_p = 0 := intervalIntegral.integral_same
  have hψ_R : ψ R = Φ := by
    dsimp only [ψ]
    rw [intervalIntegral.integral_of_le hrp.2.le, integral_Ioc_eq_integral_Ioo, hΦdef,
      rayAngle, setIntegral_rhoE hR.le hp.1.le (fun r z => 1 / (r * √(z ^ 2 - p ^ 2)))]
    have hmul : (2 * p * ∫ r in Ioo r_p R, 1 / (r * √(rhoE n R r ^ 2 - p ^ 2))) / 2 =
        ∫ r in Ioo r_p R, p / (r * √(rhoE n R r ^ 2 - p ^ 2)) := by
      rw [show 2 * p * (∫ r in Ioo r_p R, 1 / (r * √(rhoE n R r ^ 2 - p ^ 2))) / 2 =
        p * ∫ r in Ioo r_p R, 1 / (r * √(rhoE n R r ^ 2 - p ^ 2)) by ring,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun r _ => by ring
    exact hmul.symm
  have hfψ_cont : ContinuousOn f_ψ (Ioi r_p) := by
    refine continuousOn_const.div (continuousOn_id.mul
      (((hcE.pow 2).sub continuous_const).sqrt.continuousOn)) fun s hs => ?_
    have hs0 : 0 < s := hrp.1.trans hs
    have hρgt : p < rhoE n R s := by
      rcases le_or_gt s R with hle | hgt
      · rw [rhoE_eq ⟨hs0.le, hle⟩, ← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ ⟨hs0.le, hle⟩ hs
      · rw [rhoE, min_eq_left hgt.le, max_eq_right hR.le]; exact hp.2
    exact (mul_pos hs0 (sqrt_pos.2 (by nlinarith [hp.1]))).ne'
  have hψ_cont : ContinuousOn ψ (Icc r_p R) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := r_p) (b := R)
      (f := f_ψ) (by rw [uIcc_of_le hrp.2.le, integrableOn_Icc_iff_integrableOn_Ioc]; exact hAi)
    rwa [uIcc_of_le hrp.2.le] at h1
  have hψ_deriv : ∀ r ∈ Ioc r_p R, HasDerivAt ψ (f_ψ r) r := fun r hr =>
    intervalIntegral.integral_hasDerivAt_right
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1.le).2
        (hAi.mono_set (Ioc_subset_Ioc_right hr.2)))
      (hfψ_cont.stronglyMeasurableAtFilter isOpen_Ioi r hr.1)
      (hfψ_cont.continuousAt (Ioi_mem_nhds hr.1))
  have hfψ_pos : ∀ r ∈ Ioc r_p R, 0 < f_ψ r := fun r hr => by
    have hr0 : 0 < r := hrp.1.trans hr.1
    have hrI : r ∈ Icc 0 R := ⟨hr0.le, hr.2⟩
    have hρgt : p < rho n r := by rw [← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ hrI hr.1
    have hsq : 0 < √(rhoE n R r ^ 2 - p ^ 2) := by
      rw [rhoE_eq hrI]; exact sqrt_pos.2 (by nlinarith [hp.1])
    simp only [hfψdef]; positivity
  have hψ_mono : StrictMonoOn ψ (Icc r_p R) :=
    strictMonoOn_of_hasDerivWithinAt_pos (f' := f_ψ) (convex_Icc r_p R) hψ_cont
      (fun r hr => by rw [interior_Icc] at hr; exact (hψ_deriv r ⟨hr.1, hr.2.le⟩).hasDerivWithinAt)
      (fun r hr => by rw [interior_Icc] at hr; exact hfψ_pos r ⟨hr.1, hr.2.le⟩)
  obtain ⟨x, y, c, r_rad, hx, hy, hang, hrr_inv, hr_cont, hRsym_mem, hγ_eq, hspeed⟩ :=
    exists_clairaut_admissible_curve hR hn hρd hρ'c hρ'pos hp hπ hu₁ hu₂ hu₁₂
  let α : ℝ → ℝ := fun t => (2 * t - 1) * Φ
  have eval_weighted : ∀ F : V → ℝ, ContinuousOn F (Metric.closedBall 0 R) →
      geodesicXRayIntegral n F c.γ c.γ' =
        ∫ r in Ioo r_p R,
          (F (r • u_dir (ψ r)) + F (r • u_dir (-(ψ r)))) *
            (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2)) := by
    intro F hF
    let G : ℝ → ℝ := fun a => F (r_rad |a| • u_dir a) * (rhoE n R (r_rad |a|) ^ 2 / p)
    have hGcont : ContinuousOn G (Icc (-Φ) Φ) := by
      have h1 : ContinuousOn (fun a => r_rad |a|) (Icc (-Φ) Φ) :=
        hr_cont.comp continuous_abs.continuousOn fun a ha => ⟨abs_nonneg a, abs_le.2 ha⟩
      have hu_c0 : ContinuousOn u_dir (Icc (-Φ) Φ) :=
        (Real.continuous_cos.continuousOn.smul continuousOn_const).add
          (Real.continuous_sin.continuousOn.smul continuousOn_const)
      have h2 : ContinuousOn (fun a => r_rad |a| • u_dir a) (Icc (-Φ) Φ) := h1.smul hu_c0
      have hmaps : MapsTo (fun a => r_rad |a| • u_dir a) (Icc (-Φ) Φ) (Metric.closedBall 0 R) := by
        intro a ha
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hu_norm, mul_one,
          Real.norm_of_nonneg (hrp.1.trans_le (hRsym_mem a ha).1).le]
        exact (hRsym_mem a ha).2
      exact (hF.comp h2 hmaps).mul
        (((hcE.continuousOn.comp h1 (mapsTo_univ _ _)).pow 2).div_const p)
    unfold geodesicXRayIntegral
    have h1 : ∫ t in (0 : ℝ)..1, F (c.γ t) * n ‖c.γ t‖ * ‖c.γ' t‖ =
        ∫ t in (0 : ℝ)..1, (G ∘ α) t * (2 * Φ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le zero_le_one] at ht
      rw [mul_assoc, hspeed t ht, hγ_eq t ht]
      simp only [Function.comp_apply, G, α]; ring
    rw [h1]
    have hsub1 := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (f := α) (f' := fun _ => 2 * Φ) (g := G) (a := 0) (b := 1)
      (((continuousOn_const.mul continuousOn_id).sub continuousOn_const).mul continuousOn_const)
      (fun t _ => by
        have := (((hasDerivAt_id' t).const_mul 2).sub_const 1).mul_const Φ
        convert this using 1; ring)
      (fun _ _ => by linarith)
    rw [hsub1, show α 0 = -Φ by simp [α], show α 1 = Φ by simp [α]; ring]
    have hiL : IntervalIntegrable G volume (-Φ) 0 :=
      (hGcont.mono (Icc_subset_Icc_right hΦ0.le)).intervalIntegrable_of_Icc (neg_nonpos.2 hΦ0.le)
    have hiR : IntervalIntegrable G volume 0 Φ :=
      (hGcont.mono (Icc_subset_Icc_left (neg_nonpos.2 hΦ0.le))).intervalIntegrable_of_Icc hΦ0.le
    rw [← intervalIntegral.integral_add_adjacent_intervals hiL hiR]
    have hflip : ∫ a in (-Φ)..0, G a = ∫ a in (0 : ℝ)..Φ, G (-a) := by
      have h1' : ∫ a in (-Φ)..0, G a =
          -(∫ a in (-Φ)..0, ((fun u => G (-u)) ∘ fun a => -a) a * (-1)) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun a _ => by simp
      rw [h1']
      have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
        (f := fun a : ℝ => -a) (f' := fun _ => -1) (g := fun u => G (-u))
        (a := -Φ) (b := 0) continuousOn_neg (fun z _ => hasDerivAt_neg z)
        (fun _ _ => by norm_num)
      rw [hsub, neg_neg, neg_zero, intervalIntegral.integral_symm, neg_neg]
    rw [hflip]
    have hiL' : IntervalIntegrable (fun a => G (-a)) volume 0 Φ :=
      ((hGcont.comp continuousOn_neg fun a ha => ⟨by linarith [ha.2], by linarith [ha.1]⟩).mono
        (Icc_subset_Icc_left le_rfl)).intervalIntegrable_of_Icc hΦ0.le
    rw [← intervalIntegral.integral_add hiL' hiR]
    have hsub2 := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (f := ψ) (f' := f_ψ) (g := fun a => G (-a) + G a) (a := r_p) (b := R)
      (by rw [uIcc_of_le hrp.2.le]; exact hψ_cont)
      (fun r hr => by rw [min_eq_left hrp.2.le, max_eq_right hrp.2.le] at hr
                      exact hψ_deriv r ⟨hr.1, hr.2.le⟩)
      (fun r hr => by rw [min_eq_left hrp.2.le, max_eq_right hrp.2.le] at hr
                      exact (hfψ_pos r ⟨hr.1, hr.2.le⟩).le)
    rw [hψ_0, hψ_R] at hsub2
    rw [← hsub2, intervalIntegral.integral_of_le hrp.2.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    have hr0 : 0 < r := hrp.1.trans hr.1
    have hrI : r ∈ Icc 0 R := ⟨hr0.le, hr.2.le⟩
    have hψ_nn : 0 ≤ ψ r := by
      rw [← hψ_0]; exact (hψ_mono ⟨le_rfl, hrp.2.le⟩ ⟨hr.1.le, hr.2.le⟩ hr.1).le
    have hrr : r_rad (ψ r) = r := hrr_inv r ⟨hr.1.le, hr.2.le⟩
    simp only [Function.comp_apply, G, abs_neg, abs_of_nonneg hψ_nn, hrr, hfψdef, rhoE_eq hrI, rho]
    have hrt_pos : 0 < √((r * n r) ^ 2 - p ^ 2) := by
      have hρgt : p < r * n r := by rw [← rho, ← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ hrI hr.1
      exact sqrt_pos.2 (by nlinarith [hp.1])
    field_simp [hp0.ne', hr0.ne', hrt_pos.ne']
    ring
  have hlen : radialLen n c.γ c.γ' = radialBdryDist n R x y := by
    rw [radialBdryDist_eq_rayTime hR hn hρd hρ'c hρ'pos hanti hp hπ hx hy hang,
      ← geodesicXRayIntegral_one, eval_weighted (fun _ => 1) continuousOn_const,
      rayTime, setIntegral_rhoE hR.le hp.1.le (fun r z => z ^ 2 / (r * √(z ^ 2 - p ^ 2)))]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    have hr0 : 0 < r := hrp.1.trans hr.1
    have hrI : r ∈ Icc 0 R := ⟨hr0.le, hr.2.le⟩
    rw [rhoE_eq hrI, rho]
    field_simp [hr0.ne']; ring
  -- the attenuation density along the curve, in the angle variable
  have hrp0 : 0 < r_p := hrp.1
  have h1c : ContinuousOn (fun b => r_rad |b|) (Icc (-Φ) Φ) :=
    hr_cont.comp continuous_abs.continuousOn fun b hb => ⟨abs_nonneg b, abs_le.2 hb⟩
  let A : ℝ → ℝ := fun b => att (r_rad |b|) * (rhoE n R (r_rad |b|) ^ 2 / p)
  have hA_cont : ContinuousOn A (Icc (-Φ) Φ) :=
    (hatt.comp h1c fun b hb => ⟨(hrp0.trans_le (hRsym_mem b hb).1).le, (hRsym_mem b hb).2⟩).mul
      (((hcE.continuousOn.comp h1c (mapsTo_univ _ _)).pow 2).div_const p)
  have hA_even : ∀ b, A (-b) = A b := fun b => by simp only [A, abs_neg]
  let ℓ : ℝ → ℝ := fun b => ∫ x in (0 : ℝ)..b, A x
  have hAi : ∀ b₁ ∈ Icc (-Φ) Φ, ∀ b₂ ∈ Icc (-Φ) Φ, IntervalIntegrable A volume b₁ b₂ :=
    fun b₁ h₁ b₂ h₂ => (hA_cont.mono (uIcc_subset_Icc h₁ h₂)).intervalIntegrable
  have h0mem : (0 : ℝ) ∈ Icc (-Φ) Φ := ⟨by linarith, hΦ0.le⟩
  have hΦmem : Φ ∈ Icc (-Φ) Φ := ⟨by linarith, le_rfl⟩
  have hnΦmem : -Φ ∈ Icc (-Φ) Φ := ⟨le_rfl, by linarith⟩
  have hℓ_odd : ∀ b, ℓ (-b) = -ℓ b := fun b => by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := b) A
    simp only [hA_even, neg_zero] at h
    simp only [ℓ]
    rw [h, intervalIntegral.integral_symm]
  have hℓ_cont : ContinuousOn ℓ (Icc (-Φ) Φ) := by
    have := intervalIntegral.continuousOn_primitive_interval' (hAi (-Φ) hnΦmem Φ hΦmem)
      (by rw [uIcc_of_le (by linarith)]; exact h0mem)
    rwa [uIcc_of_le (by linarith)] at this
  have hαmem : ∀ t ∈ Icc (0 : ℝ) 1, 2 * Φ * t + -Φ ∈ Icc (-Φ) Φ := fun t ht =>
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hW : ∀ t ∈ Icc (0 : ℝ) 1,
      att ‖c.γ t‖ * n ‖c.γ t‖ * ‖c.γ' t‖ = 2 * Φ * A (2 * Φ * t + -Φ) := by
    intro t ht
    have harg : 2 * Φ * t + -Φ = (2 * t - 1) * Φ := by ring
    have hmem : (2 * t - 1) * Φ ∈ Icc (-Φ) Φ := harg ▸ hαmem t ht
    have hnorm : ‖c.γ t‖ = r_rad |(2 * t - 1) * Φ| := by
      rw [hγ_eq t ht, norm_smul, hu_norm, mul_one,
        Real.norm_of_nonneg (hrp0.trans_le (hRsym_mem _ hmem).1).le]
    rw [mul_assoc, hspeed t ht, hnorm, harg]
    simp only [A]; ring
  have hdepth_end : ∀ t ∈ Icc (0 : ℝ) 1,
      ∫ s in t..1, att ‖c.γ s‖ * n ‖c.γ s‖ * ‖c.γ' s‖ = ℓ Φ - ℓ (2 * Φ * t + -Φ) := by
    intro t ht
    rw [intervalIntegral.integral_congr (g := fun s => 2 * Φ * A (2 * Φ * s + -Φ)) fun s hs => by
      rw [uIcc_of_le ht.2] at hs; exact hW s ⟨ht.1.trans hs.1, hs.2⟩]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_add A (mul_ne_zero two_ne_zero hΦ0.ne') (-Φ),
      smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero two_ne_zero hΦ0.ne'), one_mul,
      show 2 * Φ * 1 + -Φ = Φ by ring]
    exact (intervalIntegral.integral_interval_sub_left (hAi 0 h0mem Φ hΦmem)
      (hAi 0 h0mem _ (hαmem t ht))).symm
  have hdepth_start : ∀ t ∈ Icc (0 : ℝ) 1,
      ∫ s in (0 : ℝ)..t, att ‖c.γ s‖ * n ‖c.γ s‖ * ‖c.γ' s‖ = ℓ (2 * Φ * t + -Φ) + ℓ Φ := by
    intro t ht
    rw [intervalIntegral.integral_congr (g := fun s => 2 * Φ * A (2 * Φ * s + -Φ)) fun s hs => by
      rw [uIcc_of_le ht.1] at hs; exact hW s ⟨hs.1, hs.2.trans ht.2⟩]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_add A (mul_ne_zero two_ne_zero hΦ0.ne') (-Φ),
      smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero two_ne_zero hΦ0.ne'), one_mul,
      show 2 * Φ * 0 + -Φ = -Φ by ring]
    rw [← intervalIntegral.integral_interval_sub_left (hAi 0 h0mem _ (hαmem t ht))
      (hAi 0 h0mem (-Φ) hnΦmem)]
    change ℓ (2 * Φ * t + -Φ) - ℓ (-Φ) = _
    rw [hℓ_odd]; ring
  -- `ψ` inverts `r_rad` on `[0, Φ]`
  have hψr : ∀ β ∈ Icc 0 Φ, ψ (r_rad β) = β := by
    intro β hβ
    have hivt := intermediate_value_Icc hrp.2.le hψ_cont
    rw [hψ_0, hψ_R] at hivt
    obtain ⟨r, hr, hψr⟩ := hivt hβ
    rw [← hψr, hrr_inv r hr]
  have hψ_maps : MapsTo ψ (Icc r_p R) (Icc 0 Φ) := fun r hr =>
    ⟨hψ_0 ▸ hψ_mono.monotoneOn ⟨le_rfl, hrp.2.le⟩ hr hr.1,
      hψ_R ▸ hψ_mono.monotoneOn hr ⟨hrp.2.le, le_rfl⟩ hr.2⟩
  let cl : ℝ → ℝ := fun r => max r_p (min R r)
  have hcl : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  have hcl_mem : ∀ r, cl r ∈ Icc r_p R := fun r =>
    ⟨le_max_left _ _, max_le hrp.2.le (min_le_left _ _)⟩
  let Λ : ℝ → ℝ := fun r => Real.cosh (ℓ (ψ (cl r)))
  have hΛ : Continuous Λ := by
    have h1 : Continuous (ψ ∘ cl) := hψ_cont.comp_continuous hcl hcl_mem
    have h2 : Continuous (ℓ ∘ ψ ∘ cl) := (hℓ_cont.mono (by
      intro b hb; exact ⟨by linarith [hb.1], hb.2⟩)).comp_continuous h1
      fun r => hψ_maps (hcl_mem r)
    exact Real.continuous_cosh.comp h2
  let F : V → ℝ := fun x => f x * Λ ‖x‖
  have hF : ContinuousOn F (Metric.closedBall 0 R) :=
    hf.mul (hΛ.comp continuous_norm).continuousOn
  have hcosh_even : ∀ b, Real.cosh (ℓ |b|) = Real.cosh (ℓ b) := fun b => by
    rcases abs_choice b with h | h <;> rw [h]
    rw [hℓ_odd, Real.cosh_neg]
  have hΛγ : ∀ t ∈ Icc (0 : ℝ) 1, Λ ‖c.γ t‖ = Real.cosh (ℓ (2 * Φ * t + -Φ)) := by
    intro t ht
    have harg : 2 * Φ * t + -Φ = (2 * t - 1) * Φ := by ring
    have hmem : (2 * t - 1) * Φ ∈ Icc (-Φ) Φ := harg ▸ hαmem t ht
    have hnorm : ‖c.γ t‖ = r_rad |(2 * t - 1) * Φ| := by
      rw [hγ_eq t ht, norm_smul, hu_norm, mul_one,
        Real.norm_of_nonneg (hrp0.trans_le (hRsym_mem _ hmem).1).le]
    have hclr : cl (r_rad |(2 * t - 1) * Φ|) = r_rad |(2 * t - 1) * Φ| := by
      simp only [cl]; rw [min_eq_right (hRsym_mem _ hmem).2, max_eq_right (hRsym_mem _ hmem).1]
    simp only [Λ]
    rw [hnorm, hclr, hψr _ ⟨abs_nonneg _, abs_le.2 hmem⟩, hcosh_even, harg]
  -- continuity of the pieces on `[0, 1]`
  have hγc : ContinuousOn c.γ (Icc 0 1) := fun t ht => (c.hasDeriv t ht).continuousWithinAt
  have hfγ : ContinuousOn (fun t => f (c.γ t)) (Icc 0 1) :=
    hf.comp hγc fun t ht => by
      rw [Metric.mem_closedBall, dist_zero_right]; exact c.in_ball t ht
  have hw : ContinuousOn (fun t => n ‖c.γ t‖ * ‖c.γ' t‖) (Icc 0 1) :=
    (hn.comp hγc.norm fun t ht => ⟨norm_nonneg _, c.in_ball t ht⟩).mul c.cont_deriv.norm
  have hℓα : ContinuousOn (fun t => ℓ (2 * Φ * t + -Φ)) (Icc 0 1) :=
    hℓ_cont.comp ((continuousOn_const.mul continuousOn_id).add continuousOn_const) hαmem
  have hI1 : attXRayIntegral n att f c.γ c.γ' = ∫ t in (0 : ℝ)..1,
      f (c.γ t) * Real.exp (ℓ (2 * Φ * t + -Φ) - ℓ Φ) * (n ‖c.γ t‖ * ‖c.γ' t‖) := by
    unfold attXRayIntegral
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    rw [hdepth_end t ht, neg_sub]; ring
  have hI2 : attXRayIntegral n att f (revCurve c).γ (revCurve c).γ' = ∫ t in (0 : ℝ)..1,
      f (c.γ t) * Real.exp (-ℓ (2 * Φ * t + -Φ) - ℓ Φ) * (n ‖c.γ t‖ * ‖c.γ' t‖) := by
    rw [attXRayIntegral_revCurve]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    rw [hdepth_start t ht, neg_add, ← sub_eq_add_neg]; ring
  have hi1 : IntervalIntegrable (fun t => f (c.γ t) * Real.exp (ℓ (2 * Φ * t + -Φ) - ℓ Φ) *
      (n ‖c.γ t‖ * ‖c.γ' t‖)) volume 0 1 :=
    ((hfγ.mul (Real.continuous_exp.comp_continuousOn (hℓα.sub continuousOn_const))).mul
      hw).intervalIntegrable_of_Icc zero_le_one
  have hi2 : IntervalIntegrable (fun t => f (c.γ t) * Real.exp (-ℓ (2 * Φ * t + -Φ) - ℓ Φ) *
      (n ‖c.γ t‖ * ‖c.γ' t‖)) volume 0 1 :=
    ((hfγ.mul (Real.continuous_exp.comp_continuousOn (hℓα.neg.sub continuousOn_const))).mul
      hw).intervalIntegrable_of_Icc zero_le_one
  have hsum : attXRayIntegral n att f c.γ c.γ' +
      attXRayIntegral n att f (revCurve c).γ (revCurve c).γ' =
      2 * Real.exp (-ℓ Φ) * geodesicXRayIntegral n F c.γ c.γ' := by
    rw [hI1, hI2, ← intervalIntegral.integral_add hi1 hi2, geodesicXRayIntegral,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    simp only [F]
    rw [hΛγ t ht, Real.cosh_eq, sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add]
    ring
  -- the radial form of the optical depth
  have hℓψ : ∀ r ∈ Icc r_p R, ℓ (ψ r) =
      ∫ s in r_p..r, att s * rhoE n R s ^ 2 / (s * √(rhoE n R s ^ 2 - p ^ 2)) := by
    intro r hr
    have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (f := ψ) (f' := f_ψ) (g := A) (a := r_p) (b := r)
      (by rw [uIcc_of_le hr.1]; exact hψ_cont.mono (Icc_subset_Icc_right hr.2))
      (fun s hs => by rw [min_eq_left hr.1, max_eq_right hr.1] at hs
                      exact hψ_deriv s ⟨hs.1, (hs.2.trans_le hr.2).le⟩)
      (fun s hs => by rw [min_eq_left hr.1, max_eq_right hr.1] at hs
                      exact (hfψ_pos s ⟨hs.1, (hs.2.trans_le hr.2).le⟩).le)
    rw [hψ_0] at hsub
    simp only [ℓ]
    rw [← hsub, intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hr.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have hsI : s ∈ Icc r_p R := ⟨hs.1.le, (hs.2.trans_le hr.2).le⟩
    have hψ_nn : 0 ≤ ψ s := (hψ_maps hsI).1
    have hs0 : 0 < s := hrp0.trans hs.1
    have hsq : 0 < √(rhoE n R s ^ 2 - p ^ 2) := by
      have hsR : s ∈ Icc 0 R := ⟨hs0.le, hsI.2⟩
      have hρgt : p < rho n s := by rw [← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ hsR hs.1
      rw [rhoE_eq hsR]; exact sqrt_pos.2 (by nlinarith [hp.1])
    simp only [Function.comp_apply, A, abs_of_nonneg hψ_nn, hfψdef]
    field_simp [hp0.ne', hs0.ne', hsq.ne']
    rw [hrr_inv s hsI]; ring
  have hℓΦ_le : |ℓ Φ| ≤ Aa * rho n R ^ 2 * π / (2 * p) := by
    have hAa0 : 0 ≤ Aa := (abs_nonneg _).trans (hAa 0 ⟨le_rfl, hR.le⟩)
    have hbd : ∀ b ∈ Set.uIoc (0 : ℝ) Φ, ‖A b‖ ≤ Aa * rho n R ^ 2 / p := by
      intro b hb
      rw [Set.uIoc_of_le hΦ0.le] at hb
      have hbm : b ∈ Icc (-Φ) Φ := ⟨by linarith [hb.1], hb.2⟩
      have hrm := hRsym_mem b hbm
      have hr0 : 0 < r_rad |b| := hrp0.trans_le hrm.1
      have hrI : r_rad |b| ∈ Icc 0 R := ⟨hr0.le, hrm.2⟩
      have hρ0 : 0 ≤ rhoE n R (r_rad |b|) := by
        rw [rhoE_eq hrI]
        have := hm.monotoneOn ⟨le_rfl, hR.le⟩ hrI hr0.le
        rwa [rho_zero] at this
      have hρle : rhoE n R (r_rad |b|) ≤ rho n R := by
        rw [rhoE_eq hrI]; exact hm.monotoneOn hrI ⟨hR.le, le_rfl⟩ hrm.2
      simp only [A, Real.norm_eq_abs, abs_mul]
      rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hp0.le), mul_div_assoc]
      exact mul_le_mul (hAa _ hrI)
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ hρ0 hρle 2) hp0.le) (by positivity) hAa0
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hΦ0] at h1
    have hΦπ : Φ ≤ π / 2 := by rw [hΦdef]; linarith
    calc |ℓ Φ| ≤ Aa * rho n R ^ 2 / p * Φ := h1
      _ ≤ Aa * rho n R ^ 2 / p * (π / 2) := mul_le_mul_of_nonneg_left hΦπ (by positivity)
      _ = _ := by ring
  have hK_lo : 2 * Real.exp (-(Aa * rho n R ^ 2 * π / (2 * p))) ≤ 2 * Real.exp (-ℓ Φ) := by
    have := (abs_le.1 hℓΦ_le).2
    gcongr
  refine ⟨x, y, c, 2 * Real.exp (-ℓ Φ), by simpa [Metric.mem_sphere, dist_zero_right] using hx,
    by simpa [Metric.mem_sphere, dist_zero_right] using hy, hlen, by positivity, hK_lo, ?_⟩
  rw [hsum, eval_weighted F hF]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have hrI : r ∈ Icc r_p R := ⟨hr.1.le, hr.2.le⟩
  have hr0 : 0 < r := hrp0.trans hr.1
  have hnr : ∀ b, ‖r • u_dir b‖ = r := fun b => by
    rw [norm_smul, hu_norm, mul_one, Real.norm_of_nonneg hr0.le]
  have hclr : cl r = r := by simp only [cl]; rw [min_eq_right hrI.2, max_eq_right hrI.1]
  simp only [F, Λ, hnr, hclr, hℓψ r hrI, u_dir]
  ring

/-- **Quantitative plane modes.** Attenuated data at most `δ` on every minimizer give, for each
mode `k`, the radial integral with weight `cosh L(r)` bounded by `π δ e^{A_a ρ(R)² π / (2p)}`, where
`|a| ≤ A_a`: the reversed curve doubles the data and the weight `K` costs the exponential. -/
theorem plane_mode_att_radial_abs_le {n ρ' att : ℝ → ℝ} {R p Aa δ : ℝ} {e₁ e₂ : V} {f : V → ℝ}
    (hR : 0 < R) (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hanti : AntitoneOn (rayAngle n R) (Ioo 0 (rho n R)))
    (hp : p ∈ Ioo 0 (rho n R)) (hπ : rayAngle n R p < π)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : inner ℝ e₁ e₂ = 0)
    (hatt : ContinuousOn att (Icc 0 R)) (hAa : ∀ r ∈ Icc 0 R, |att r| ≤ Aa)
    (hf : ContinuousOn f (Metric.closedBall 0 R))
    (hxray : ∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        |attXRayIntegral n att f c.γ c.γ'| ≤ δ)
    (k : ℕ) (isSin : Bool) :
    let r_p := turn n R p
    let ψ : ℝ → ℝ := fun r => ∫ s in r_p..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))
    let trig : ℝ → ℝ := fun φ => if isSin then Real.sin ((k : ℝ) * φ) else Real.cos ((k : ℝ) * φ)
    let mode : ℝ → ℝ := fun r =>
      ∫ φ in (0 : ℝ)..2 * π, f (r • (Real.cos φ • e₁ + Real.sin φ • e₂)) * trig φ
    |∫ r in Ioo r_p R,
      (Real.cos ((k : ℝ) * ψ r) *
        Real.cosh (∫ s in r_p..r, att s * rhoE n R s ^ 2 / (s * √(rhoE n R s ^ 2 - p ^ 2))) *
        (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2))) * mode r| ≤
      π * (δ * Real.exp (Aa * rho n R ^ 2 * π / (2 * p))) := by
  obtain ⟨hm, -, -, -⟩ := rho_strictMono_and_linear_lower hR hρd hρ'c hρ'pos
  obtain ⟨hrp, hρrp, hAi, hTi, -, -⟩ :=
    smooth_herglotz_integrability hR hn hρd hρ'c hρ'pos hp
  set r_p := turn n R p
  set ψ : ℝ → ℝ := fun r => ∫ s in r_p..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))
  let Fpol : ℝ → ℝ → ℝ := fun r φ => f (r • (Real.cos φ • e₁ + Real.sin φ • e₂))
  let trig : ℝ → ℝ := fun φ => if isSin then Real.sin ((k : ℝ) * φ) else Real.cos ((k : ℝ) * φ)
  let mode : ℝ → ℝ := fun r => ∫ φ in (0 : ℝ)..2 * π, Fpol r φ * trig φ
  have htrig_cont : Continuous trig := by
    unfold trig; split_ifs
    · exact Real.continuous_sin.comp (continuous_const.mul continuous_id)
    · exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hFpol_per : ∀ r : ℝ, Function.Periodic (Fpol r) (2 * π) := fun r φ => by
    simp only [Fpol, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hdir_norm : ∀ φ : ℝ, ‖Real.cos φ • e₁ + Real.sin φ • e₂‖ = 1 := fun φ => by
    have hsq : ‖Real.cos φ • e₁ + Real.sin φ • e₂‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        he₁, he₂, he₁₂, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
      linarith [Real.sin_sq_add_cos_sq φ]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
  have hFpol_joint_cont : ContinuousOn (fun z : ℝ × ℝ => Fpol z.1 z.2)
      (Icc 0 R ×ˢ Icc 0 (2 * π)) := by
    have hmap_c : Continuous (fun z : ℝ × ℝ => z.1 • (Real.cos z.2 • e₁ + Real.sin z.2 • e₂)) :=
      continuous_fst.smul (((Real.continuous_cos.comp continuous_snd).smul continuous_const).add
        ((Real.continuous_sin.comp continuous_snd).smul continuous_const))
    refine hf.comp hmap_c.continuousOn fun z hz => ?_
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hz.1.1, hdir_norm,
      mul_one]
    exact hz.1.2
  have hρ_cont : ContinuousOn (rho n) (Icc 0 R) := continuousOn_id.mul hn
  let Lr : ℝ → ℝ := fun r =>
    (∫ s in r_p..r, att s * rhoE n R s ^ 2 / (s * √(rhoE n R s ^ 2 - p ^ 2)))
  set E := δ * Real.exp (Aa * rho n R ^ 2 * π / (2 * p)) with hEdef
  have hray_zero : ∀ φ₀ : ℝ,
      |∫ r in Ioo r_p R,
        (Fpol r (φ₀ + ψ r) + Fpol r (φ₀ - ψ r)) *
          (Real.cosh (Lr r) * (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2)))| ≤ E := by
    intro φ₀
    let u₁ : V := Real.cos φ₀ • e₁ + Real.sin φ₀ • e₂
    let u₂ : V := (-Real.sin φ₀) • e₁ + Real.cos φ₀ • e₂
    have hu₁ : ‖u₁‖ = 1 := hdir_norm φ₀
    have hu₂ : ‖u₂‖ = 1 := by
      have hsq : ‖u₂‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
          he₁, he₂, he₁₂, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
        simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
        linarith [Real.sin_sq_add_cos_sq φ₀]
      exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
    have hu₁₂ : inner ℝ u₁ u₂ = 0 := by
      have he₂₁ : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm, he₁₂]
      rw [inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he₁, he₂, he₁₂, he₂₁]
      simp only [conj_trivial]; ring
    obtain ⟨x, y, c, K, hx, hy, hmin, hK, hKlo, heval⟩ :=
      exists_minimizing_clairaut_att_xray_le hR hn hρd hρ'c hρ'pos hanti hp hπ hu₁ hu₂ hu₁₂ hatt
        hAa hf
    have hsum : |attXRayIntegral n att f c.γ c.γ' +
        attXRayIntegral n att f (revCurve c).γ (revCurve c).γ'| ≤ 2 * δ := by
      have h1 := hxray x hx y hy c hmin
      have h2 := hxray y hy x hx (revCurve c)
        (by rw [radialLen_revCurve, hmin, radialBdryDist_comm])
      exact (abs_add_le _ _).trans (by linarith)
    rw [heval, abs_mul, abs_of_pos hK] at hsum
    have h0 := (mul_le_mul_of_nonneg_right hKlo (abs_nonneg _)).trans hsum
    set Λ := Aa * rho n R ^ 2 * π / (2 * p)
    set X := ∫ r in Ioo (turn n R p) R,
          (f (r • (Real.cos (∫ s in (turn n R p)..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))) • u₁ +
              Real.sin (∫ s in (turn n R p)..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))) • u₂)) +
           f (r • (Real.cos (-(∫ s in (turn n R p)..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2)))) • u₁ +
              Real.sin (-(∫ s in (turn n R p)..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2)))) • u₂))) *
          Real.cosh (∫ s in (turn n R p)..r,
            att s * rhoE n R s ^ 2 / (s * √(rhoE n R s ^ 2 - p ^ 2))) *
          (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2)) with hXdef
    have hX : |X| ≤ E := by
      calc |X| = (2 * Real.exp (-Λ) * |X|) * (Real.exp Λ / 2) := by
            rw [Real.exp_neg]; field_simp
        _ ≤ 2 * δ * (Real.exp Λ / 2) := mul_le_mul_of_nonneg_right h0 (by positivity)
        _ = E := by rw [hEdef]; ring
    have hrot : ∀ a : ℝ, Real.cos a • u₁ + Real.sin a • u₂ =
        Real.cos (φ₀ + a) • e₁ + Real.sin (φ₀ + a) • e₂ := fun a => by
      dsimp only [u₁, u₂]; rw [Real.cos_add, Real.sin_add]
      simp only [smul_add, smul_smul]; module
    have hcongr : ∫ r in Ioo r_p R,
          (Fpol r (φ₀ + ψ r) + Fpol r (φ₀ - ψ r)) *
            (Real.cosh (Lr r) * (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2))) =
        ∫ r in Ioo r_p R,
          (f (r • (Real.cos (ψ r) • u₁ + Real.sin (ψ r) • u₂)) +
           f (r • (Real.cos (-(ψ r)) • u₁ + Real.sin (-(ψ r)) • u₂))) * Real.cosh (Lr r) *
          (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2)) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
      rw [hrot (ψ r), hrot (-(ψ r)), ← sub_eq_add_neg, mul_assoc]
    rw [hcongr]; exact hX
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  let μφ := volume.restrict (Ioo (0 : ℝ) (2 * π))
  let μr := volume.restrict (Ioo r_p R)
  let W0 : ℝ → ℝ := fun r => n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2)
  let W : ℝ → ℝ := fun r => Real.cosh (Lr r) * W0 r
  let G2 : ℝ → ℝ → ℝ := fun φ₀ r => (Fpol r (φ₀ + ψ r) + Fpol r (φ₀ - ψ r)) * W r * trig φ₀
  have hW0_int : IntegrableOn W0 (Ioo r_p R) := by
    have h1 : IntegrableOn
        (fun r => (1 / 2 : ℝ) * (2 * rhoE n R r ^ 2 / (r * √(rhoE n R r ^ 2 - p ^ 2))))
        (Ioo r_p R) := (hTi.mono_set Ioo_subset_Ioc_self).const_mul (1 / 2 : ℝ)
    refine h1.congr_fun (fun r hr => ?_) measurableSet_Ioo
    have hr0 : 0 < r := hrp.1.trans hr.1
    have hrI : r ∈ Icc 0 R := ⟨hr0.le, hr.2.le⟩
    dsimp only [W0]; rw [rhoE_eq hrI, rho]; field_simp [hr0.ne']
  have hψ_cont : ContinuousOn ψ (Icc r_p R) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := r_p)
      (b := R) (f := fun s => p / (s * √(rhoE n R s ^ 2 - p ^ 2)))
      (by rw [uIcc_of_le hrp.2.le, integrableOn_Icc_iff_integrableOn_Ioc]; exact hAi)
    rwa [uIcc_of_le hrp.2.le] at h1
  have hT1 : IntegrableOn (fun s => rhoE n R s ^ 2 / (s * √(rhoE n R s ^ 2 - p ^ 2)))
      (Icc r_p R) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact IntegrableOn.congr_fun (hTi.const_mul (1 / 2 : ℝ)) (fun s _ => by ring) measurableSet_Ioc
  have hLi : IntegrableOn
      (fun s => att s * rhoE n R s ^ 2 / (s * √(rhoE n R s ^ 2 - p ^ 2))) (Icc r_p R) :=
    (hT1.continuousOn_mul (hatt.mono (Icc_subset_Icc_left hrp.1.le)) isCompact_Icc).congr_fun
      (fun s _ => (mul_div_assoc _ _ _).symm) measurableSet_Icc
  have hL_cont : ContinuousOn Lr (Icc r_p R) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := r_p)
      (b := R) (f := fun s => att s * rhoE n R s ^ 2 / (s * √(rhoE n R s ^ 2 - p ^ 2)))
      (by rw [uIcc_of_le hrp.2.le]; exact hLi)
    rwa [uIcc_of_le hrp.2.le] at h1
  have hcoshL : ContinuousOn (fun r => Real.cosh (Lr r)) (Icc r_p R) :=
    Real.continuous_cosh.comp_continuousOn hL_cont
  have hW_int : IntegrableOn W (Ioo r_p R) := by
    have hW0_Icc : IntegrableOn W0 (Icc r_p R) := by
      rw [integrableOn_Icc_iff_integrableOn_Ioo]; exact hW0_int
    exact (hW0_Icc.continuousOn_mul hcoshL isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hG2_int : Integrable (Function.uncurry G2) (μφ.prod μr) := by
    obtain ⟨Mf, hMf⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      hFpol_joint_cont
    have hMf_all : ∀ r ∈ Icc 0 R, ∀ φ : ℝ, |Fpol r φ| ≤ Mf := by
      intro r hr φ
      let k0 : ℤ := ⌊φ / (2 * π)⌋
      let φ' := φ - (k0 : ℝ) * (2 * π)
      have hφ' : φ' ∈ Icc 0 (2 * π) := by
        have hf1 := Int.floor_le (φ / (2 * π))
        have hf2 := Int.lt_floor_add_one (φ / (2 * π))
        exact ⟨by linarith only [(le_div_iff₀ h2pi).1 hf1],
          by linarith only [(div_lt_iff₀ h2pi).1 hf2]⟩
      have hper : Fpol r φ' = Fpol r φ := by
        simp only [Fpol, φ', Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
      simpa [Real.norm_eq_abs, hper] using hMf (r, φ') ⟨hr, hφ'⟩
    have hMf_nn : 0 ≤ Mf := (abs_nonneg _).trans (hMf_all 0 ⟨le_rfl, hR.le⟩ 0)
    have hG2_aesm : AEStronglyMeasurable (Function.uncurry G2) (μφ.prod μr) := by
      have hcont : ContinuousOn (Function.uncurry G2) (Ioo (0 : ℝ) (2 * π) ×ˢ Ioo r_p R) := by
        have hψ2 : ContinuousOn (fun z : ℝ × ℝ => ψ z.2) (Ioo 0 (2 * π) ×ˢ Ioo r_p R) :=
          hψ_cont.comp continuous_snd.continuousOn fun z hz => ⟨hz.2.1.le, hz.2.2.le⟩
        have hf_plus : ContinuousOn (fun z : ℝ × ℝ => Fpol z.2 (z.1 + ψ z.2))
            (Ioo 0 (2 * π) ×ˢ Ioo r_p R) := by
          have hadd : ContinuousOn (fun z : ℝ × ℝ => z.1 + ψ z.2)
              (Ioo 0 (2 * π) ×ˢ Ioo r_p R) := continuous_fst.continuousOn.add hψ2
          have hmap : ContinuousOn
              (fun z : ℝ × ℝ => z.2 • (Real.cos (z.1 + ψ z.2) • e₁ +
                Real.sin (z.1 + ψ z.2) • e₂)) (Ioo 0 (2 * π) ×ˢ Ioo r_p R) :=
            continuous_snd.continuousOn.smul
              (((Real.continuous_cos.continuousOn.comp hadd (mapsTo_univ _ _)).smul
                continuousOn_const).add
              ((Real.continuous_sin.continuousOn.comp hadd (mapsTo_univ _ _)).smul
                continuousOn_const))
          exact hf.comp hmap fun z hz => by
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
              Real.norm_of_nonneg (hrp.1.trans hz.2.1).le, hdir_norm, mul_one]
            exact hz.2.2.le
        have hf_minus : ContinuousOn (fun z : ℝ × ℝ => Fpol z.2 (z.1 - ψ z.2))
            (Ioo 0 (2 * π) ×ˢ Ioo r_p R) := by
          have hsub : ContinuousOn (fun z : ℝ × ℝ => z.1 - ψ z.2)
              (Ioo 0 (2 * π) ×ˢ Ioo r_p R) := continuous_fst.continuousOn.sub hψ2
          have hmap : ContinuousOn
              (fun z : ℝ × ℝ => z.2 • (Real.cos (z.1 - ψ z.2) • e₁ +
                Real.sin (z.1 - ψ z.2) • e₂)) (Ioo 0 (2 * π) ×ˢ Ioo r_p R) :=
            continuous_snd.continuousOn.smul
              (((Real.continuous_cos.continuousOn.comp hsub (mapsTo_univ _ _)).smul
                continuousOn_const).add
              ((Real.continuous_sin.continuousOn.comp hsub (mapsTo_univ _ _)).smul
                continuousOn_const))
          exact hf.comp hmap fun z hz => by
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
              Real.norm_of_nonneg (hrp.1.trans hz.2.1).le, hdir_norm, mul_one]
            exact hz.2.2.le
        have hW_c : ContinuousOn (fun z : ℝ × ℝ => W z.2) (Ioo 0 (2 * π) ×ˢ Ioo r_p R) := by
          have h0 : ContinuousOn W0 (Ioo r_p R) := by
            have hsubI : Ioo r_p R ⊆ Icc 0 R :=
              Ioo_subset_Icc_self.trans (Icc_subset_Icc_left hrp.1.le)
            refine (((hn.mono hsubI).pow 2).mul continuousOn_id).div
              (((hρ_cont.mono hsubI).pow 2).sub continuousOn_const).sqrt fun r hr => by
                have hρgt : p < rho n r := by
                  rw [← hρrp]
                  exact hm ⟨hrp.1.le, hrp.2.le⟩ ⟨(hrp.1.trans hr.1).le, hr.2.le⟩ hr.1
                exact (sqrt_pos.2 (by nlinarith only [hp.1, hρgt])).ne'
          have h1 : ContinuousOn W (Ioo r_p R) := (hcoshL.mono Ioo_subset_Icc_self).mul h0
          exact h1.comp continuous_snd.continuousOn fun z hz => hz.2
        exact ((hf_plus.add hf_minus).mul hW_c).mul (htrig_cont.comp continuous_fst).continuousOn
      rw [Measure.prod_restrict]
      exact hcont.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo)
    have hdom : Integrable (fun z : ℝ × ℝ => (2 * Mf) * W z.2) (μφ.prod μr) :=
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)).mul_prod hW_int
    refine hdom.mono' hG2_aesm ?_
    have hmem : ∀ᵐ z ∂(μφ.prod μr), z ∈ Ioo (0 : ℝ) (2 * π) ×ˢ Ioo r_p R := by
      rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
    filter_upwards [hmem] with z hz
    have hW_nn : 0 ≤ W z.2 := mul_nonneg (Real.cosh_pos _).le
      (div_nonneg (mul_nonneg (sq_nonneg _) (hrp.1.trans hz.2.1).le) (sqrt_nonneg _))
    have htr_le : |trig z.1| ≤ 1 := by
      dsimp only [trig]; split_ifs
      · exact Real.abs_sin_le_one _
      · exact Real.abs_cos_le_one _
    have hsum_le : |Fpol z.2 (z.1 + ψ z.2) + Fpol z.2 (z.1 - ψ z.2)| ≤ 2 * Mf := by
      have hrI : z.2 ∈ Icc 0 R := ⟨(hrp.1.trans hz.2.1).le, hz.2.2.le⟩
      calc |Fpol z.2 (z.1 + ψ z.2) + Fpol z.2 (z.1 - ψ z.2)|
          ≤ |Fpol z.2 (z.1 + ψ z.2)| + |Fpol z.2 (z.1 - ψ z.2)| := abs_add_le _ _
        _ ≤ Mf + Mf := add_le_add (hMf_all z.2 hrI _) (hMf_all z.2 hrI _)
        _ = 2 * Mf := by ring
    simp only [Function.uncurry, G2, Real.norm_eq_abs, abs_mul, abs_of_nonneg hW_nn]
    calc |Fpol z.2 (z.1 + ψ z.2) + Fpol z.2 (z.1 - ψ z.2)| * W z.2 * |trig z.1|
        ≤ (2 * Mf) * W z.2 * 1 := by
          exact mul_le_mul (mul_le_mul_of_nonneg_right hsum_le hW_nn) htr_le (abs_nonneg _)
            (by positivity)
      _ = 2 * Mf * W z.2 := mul_one _
  have hswap := MeasureTheory.integral_integral_swap hG2_int
  have hLHS : ‖∫ φ₀, ∫ r, G2 φ₀ r ∂μr ∂μφ‖ ≤ E * μφ.real univ := by
    refine MeasureTheory.norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall
      fun φ₀ => ?_)
    dsimp only [G2, μr]
    rw [MeasureTheory.integral_mul_const, Real.norm_eq_abs, abs_mul]
    have htr_le : |trig φ₀| ≤ 1 := by
      dsimp only [trig]; split_ifs
      · exact Real.abs_sin_le_one _
      · exact Real.abs_cos_le_one _
    calc _ ≤ E * 1 := mul_le_mul (hray_zero φ₀) htr_le (abs_nonneg _)
          ((abs_nonneg _).trans (hray_zero φ₀))
      _ = E := mul_one E
  have hμφ : μφ.real univ = 2 * π := by
    simp only [μφ, measureReal_restrict_apply_univ, Real.volume_real_Ioo, sub_zero,
      max_eq_left h2pi.le]
  rw [hμφ, hswap] at hLHS
  have h2 : ∫ r in Ioo r_p R,
      2 * ((Real.cos ((k : ℝ) * ψ r) * Real.cosh (Lr r) * W0 r) * mode r) =
      ∫ r, ∫ φ₀, G2 φ₀ r ∂μφ ∂μr := by
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    dsimp only [G2, μφ]
    have hpull : ∫ φ₀ in Ioo (0 : ℝ) (2 * π),
        (Fpol r (φ₀ + ψ r) + Fpol r (φ₀ - ψ r)) * W r * trig φ₀ =
        W r * ∫ φ₀ in (0 : ℝ)..2 * π, (Fpol r (φ₀ + ψ r) + Fpol r (φ₀ - ψ r)) * trig φ₀ := by
      rw [intervalIntegral.integral_of_le h2pi.le, integral_Ioc_eq_integral_Ioo,
        ← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun φ₀ _ => by ring
    rw [hpull]
    have hc_f : Continuous (fun φ => Fpol r φ) := by
      have hrI : r ∈ Icc 0 R := ⟨(hrp.1.trans hr.1).le, hr.2.le⟩
      have hmap : Continuous (fun φ : ℝ => r • (Real.cos φ • e₁ + Real.sin φ • e₂)) :=
        continuous_const.smul ((Real.continuous_cos.smul continuous_const).add
          (Real.continuous_sin.smul continuous_const))
      exact hf.comp_continuous hmap fun φ => by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hrI.1,
          hdir_norm, mul_one]; exact hrI.2
    rw [plane_fourier_shift_combine hc_f (hFpol_per r) k isSin (ψ r)]
    dsimp only [mode, W]; ring
  rw [MeasureTheory.integral_const_mul] at h2
  rw [← h2, Real.norm_eq_abs, abs_mul, abs_two] at hLHS
  dsimp only [W0, Lr] at hLHS
  linarith

omit [CompleteSpace V] in
/-- The radial mode integral with weight `cosh L(r)`, rewritten in `u = ρ(r)` as the attenuated
Abel integral of `abelDensity ρinv ρ' mode` (an identity; no data hypothesis). -/
theorem plane_mode_att_volterra_eq {n ρ' ρinv mode a : ℝ → ℝ} {R p : ℝ}
    (hR : 0 < R) (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hρinv_left : ∀ r ∈ Icc 0 R, ρinv (rho n r) = r)
    (hp : p ∈ Ioo 0 (rho n R)) (k : ℕ)
    (hq_cont : ContinuousOn (fun w => ρinv w * ρ' (ρinv w)) (Icc p (rho n R)))
    (hq_pos : ∀ w ∈ Icc p (rho n R), 0 < ρinv w * ρ' (ρinv w)) :
    let q : ℝ → ℝ := fun w => ρinv w * ρ' (ρinv w)
    ∫ u in Ioo p (rho n R),
      (attKern k (betaKern q) (depthKern fun w => a (ρinv w) * w ^ 2 / q w) p u /
        √(u ^ 2 - p ^ 2)) * abelDensity ρinv ρ' mode u =
      ∫ r in Ioo (turn n R p) R,
        (Real.cos ((k : ℝ) * (∫ s in (turn n R p)..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2)))) *
          Real.cosh (∫ s in (turn n R p)..r,
            a s * rhoE n R s ^ 2 / (s * √(rhoE n R s ^ 2 - p ^ 2))) *
          (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2))) * mode r := by
  obtain ⟨hm, -, -, -⟩ := rho_strictMono_and_linear_lower hR hρd hρ'c hρ'pos
  obtain ⟨hrp, hρrp, -, -, -, -⟩ := smooth_herglotz_integrability hR hn hρd hρ'c hρ'pos hp
  set r_p := turn n R p
  have hρ_cont : ContinuousOn (rho n) (Icc 0 R) := continuousOn_id.mul hn
  let q : ℝ → ℝ := fun w => ρinv w * ρ' (ρinv w)
  let H : ℝ → ℝ := abelDensity ρinv ρ' mode
  let ψ : ℝ → ℝ := fun r => ∫ s in r_p..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))
  have hpsi_eq : ∀ r ∈ Ioo r_p R, ψ r = psiKern q p (rho n r) := by
    intro r hr
    have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (f := rho n) (f' := ρ') (g := fun w => p / (q w * √(w ^ 2 - p ^ 2)))
      (a := r_p) (b := r)
      (by rw [uIcc_of_le hr.1.le]; exact hρ_cont.mono (Icc_subset_Icc hrp.1.le hr.2.le))
      (fun s hs => by
        rw [min_eq_left hr.1.le, max_eq_right hr.1.le] at hs
        exact (hρd s ⟨(hrp.1.trans hs.1).le, (hs.2.trans hr.2).le⟩).hasDerivAt
          (Icc_mem_nhds (hrp.1.trans hs.1) (hs.2.trans hr.2)))
      (fun s hs => by
        rw [min_eq_left hr.1.le, max_eq_right hr.1.le] at hs
        exact (hρ'pos s ⟨(hrp.1.trans hs.1).le, (hs.2.trans hr.2).le⟩).le)
    rw [hρrp] at hsub
    rw [psiKern, ← hsub]
    dsimp only [ψ]
    rw [intervalIntegral.integral_of_le hr.1.le, intervalIntegral.integral_of_le hr.1.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have hsI : s ∈ Icc 0 R := ⟨(hrp.1.trans hs.1).le, (hs.2.trans hr.2).le⟩
    simp only [Function.comp_apply, q, hρinv_left s hsI, rhoE_eq hsI]
    field_simp [(hρ'pos s hsI).ne']
  let Lr : ℝ → ℝ := fun r =>
    ∫ s in r_p..r, a s * rhoE n R s ^ 2 / (s * √(rhoE n R s ^ 2 - p ^ 2))
  have hL_eq : ∀ r ∈ Ioo r_p R,
      Lr r = ∫ w in p..rho n r, a (ρinv w) * w ^ 2 / q w / √(w ^ 2 - p ^ 2) := by
    intro r hr
    have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (f := rho n) (f' := ρ') (g := fun w => a (ρinv w) * w ^ 2 / q w / √(w ^ 2 - p ^ 2))
      (a := r_p) (b := r)
      (by rw [uIcc_of_le hr.1.le]; exact hρ_cont.mono (Icc_subset_Icc hrp.1.le hr.2.le))
      (fun s hs => by
        rw [min_eq_left hr.1.le, max_eq_right hr.1.le] at hs
        exact (hρd s ⟨(hrp.1.trans hs.1).le, (hs.2.trans hr.2).le⟩).hasDerivAt
          (Icc_mem_nhds (hrp.1.trans hs.1) (hs.2.trans hr.2)))
      (fun s hs => by
        rw [min_eq_left hr.1.le, max_eq_right hr.1.le] at hs
        exact (hρ'pos s ⟨(hrp.1.trans hs.1).le, (hs.2.trans hr.2).le⟩).le)
    rw [hρrp] at hsub
    rw [← hsub]
    dsimp only [Lr]
    rw [intervalIntegral.integral_of_le hr.1.le, intervalIntegral.integral_of_le hr.1.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have hsI : s ∈ Icc 0 R := ⟨(hrp.1.trans hs.1).le, (hs.2.trans hr.2).le⟩
    have hs0 : 0 < s := hrp.1.trans hs.1
    simp only [Function.comp_apply, q, hρinv_left s hsI, rhoE_eq hsI]
    unfold rho
    field_simp [(hρ'pos s hsI).ne', hs0.ne']
  have hsub_vol := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := rho n) (f' := ρ')
    (g := fun u =>
      (attKern k (betaKern q) (depthKern fun w => a (ρinv w) * w ^ 2 / q w) p u /
        √(u ^ 2 - p ^ 2)) * H u)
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
  dsimp only
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hp.2.le, ← hsub_vol,
    intervalIntegral.integral_of_le hrp.2.le, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have hrI : r ∈ Icc 0 R := ⟨(hrp.1.trans hr.1).le, hr.2.le⟩
  have hpr : p < rho n r := by
    have := hm ⟨hrp.1.le, hrp.2.le⟩ hrI hr.1; rwa [hρrp] at this
  have hρR : rho n r ≤ rho n R := (hm hrI ⟨hR.le, le_rfl⟩ hr.2).le
  have hkern : attKern k (betaKern q) (depthKern fun w => a (ρinv w) * w ^ 2 / q w) p (rho n r) =
      Real.cos ((k : ℝ) * ψ r) * Real.cosh (Lr r) := by
    unfold attKern
    rw [hL_eq r hr, integral_div_sqrt_eq_depthKern hp.1 hpr, hpsi_eq r hr,
      psiKern_eq_sqrt_mul_betaKern hp.1 le_rfl hpr hρR hq_cont hq_pos, mul_assoc]
  simp only [Function.comp_apply, H, abelDensity, hρinv_left r hrI]
  rw [hkern]
  dsimp only [ψ, Lr]
  have hr0 : r ≠ 0 := (hrp.1.trans hr.1).ne'
  unfold rho
  field_simp [(hρ'pos r hrI).ne']

/-- The bookkeeping of the attenuated per-mode constant: the weight bound `e^Λ ≥ 1` and the
`k`-independent part `e^{A₁ c}` of the Gronwall factor are absorbed into `K' = K e^{A₁ c} e^Λ`. -/
theorem att_mode_const_le {K Ex0 eA eL P δ η M S Hd Q : ℝ} (hK : 0 ≤ K) (hEx0 : 0 ≤ Ex0)
    (heA : 0 ≤ eA) (heL : 1 ≤ eL) (hη : 0 < η) (hM : 0 ≤ M)
    (hS : 0 ≤ S) (hHd : Hd ≤ (4 * P * (δ * eL) / η + M * S * η) * (Ex0 * eA)) (hQ : Q ≤ K)
    (hHd0 : 0 ≤ Hd) :
    Hd * Q ≤ K * eA * eL * Ex0 * (4 * P) * δ / η + K * eA * eL * Ex0 * M * S * η := by
  have h0 : 0 ≤ K * eA * Ex0 * M * S * η := by positivity
  have h1 : K * eA * Ex0 * M * S * η ≤ K * eA * eL * Ex0 * M * S * η := by
    nlinarith [mul_le_mul_of_nonneg_left heL h0]
  calc Hd * Q ≤ Hd * K := mul_le_mul_of_nonneg_left hQ hHd0
    _ ≤ (4 * P * (δ * eL) / η + M * S * η) * (Ex0 * eA) * K := mul_le_mul_of_nonneg_right hHd hK
    _ = K * eA * eL * Ex0 * (4 * P) * δ / η + K * eA * Ex0 * M * S * η := by
        field_simp
    _ ≤ _ := by linarith

/-! ## Per-mode stability for the attenuated transform, constants explicit in `k` -/

/-- **Per-mode stability for the attenuated X-ray transform, constants explicit in `k`.** For a
Lipschitz radial attenuation `att` on `[0, R]` (any sign), attenuated data at most `δ` on every
minimizer give `|planeMode f e₁ e₂ k isSin r| ≤ B e^{D k²} (δ/η + (L + G) η)` on `[r₀, R]`, with
`B`, `D`, `h₀` chosen before the mode `k`, the plane and `f`. -/
theorem curved_herglotz_att_xray_mode_stability_uniform {n att : ℝ → ℝ} {R r₀ La : ℝ}
    (hR : 0 < R) (h : IsC2SimpleHerglotzRadial n R) (hr₀ : r₀ ∈ Ioo 0 R) (hLa : 0 ≤ La)
    (hatt_lip : ∀ r₁ ∈ Icc 0 R, ∀ r₂ ∈ Icc 0 R, |att r₁ - att r₂| ≤ La * |r₁ - r₂|) :
    ∃ B D h₀ : ℝ, 0 ≤ B ∧ 0 ≤ D ∧ 0 < h₀ ∧ ∀ (k : ℕ) (isSin : Bool),
      ∀ (e₁ e₂ : V), ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
      ∀ (f : V → ℝ) (G L δ : ℝ), ContinuousOn f (Metric.closedBall 0 R) →
        (∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → |f x| ≤ G) →
        (∀ x y : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R → |f x - f y| ≤ L * ‖x - y‖) →
        (∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
          ∀ c : AdmissibleRadialCurve R x y, radialLen n c.γ c.γ' = radialBdryDist n R x y →
            |attXRayIntegral n att f c.γ c.γ'| ≤ δ) → 0 ≤ δ →
        ∀ η ∈ Ioc 0 h₀, ∀ r ∈ Icc r₀ R,
          |planeMode f e₁ e₂ k isSin r| ≤
            B * Real.exp (D * (k : ℝ) ^ 2) * δ / η +
              B * Real.exp (D * (k : ℝ) ^ 2) * (L + G) * η := by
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
  -- the attenuation, in the `u = ρ(r)` variable
  have hatt : ContinuousOn att (Icc 0 R) :=
    (LipschitzOnWith.of_dist_le_mul (K := ⟨La, hLa⟩) fun x hx y hy => by
      rw [Real.dist_eq, Real.dist_eq]; exact hatt_lip x hx y hy).continuousOn
  obtain ⟨Aa, hAa'⟩ := isCompact_Icc.exists_bound_of_continuousOn hatt
  have hAa : ∀ r ∈ Icc 0 R, |att r| ≤ Aa := fun r hr => by
    simpa [Real.norm_eq_abs] using hAa' r hr
  have hAa0 : 0 ≤ Aa := (abs_nonneg _).trans (hAa 0 ⟨le_rfl, hR.le⟩)
  have hg_cont : ContinuousOn (fun u => att (ρinv u)) (Icc a P) :=
    hatt.comp (hinv_cont.mono hIcc) fun u hu => (hmem u (hIcc hu)).1
  have hLg : 0 ≤ La * m⁻¹ := mul_nonneg hLa (inv_nonneg.2 hm0.le)
  have hg_lip : ∀ u ∈ Icc a P, ∀ v ∈ Icc a P,
      |att (ρinv u) - att (ρinv v)| ≤ La * m⁻¹ * |u - v| := fun u hu v hv => by
    calc |att (ρinv u) - att (ρinv v)| ≤ La * |ρinv u - ρinv v| :=
          hatt_lip _ (hmem u (hIcc hu)).1 _ (hmem v (hIcc hv)).1
      _ ≤ La * (m⁻¹ * |u - v|) := mul_le_mul_of_nonneg_left (hLi u hu v hv) hLa
      _ = La * m⁻¹ * |u - v| := by ring
  obtain ⟨A₀, A₁, hA₀, hA₁, hvolt0⟩ := volterra_medium_stability (g := fun u => att (ρinv u))
    ha0 haP hLq hqc hq_pos hq_lip' hLg hg_cont hg_lip
  set Λ := Aa * P ^ 2 * π / (2 * a) with hΛdef
  have hΛ0 : 0 ≤ Λ := by positivity
  set K := Qmax / a ^ 2
  have hQmax0 : 0 < Qmax := hqmin.trans_le (hq_lo umax humax)
  have hK0 : 0 ≤ K := by positivity
  have hP0 : 0 < P := ha0.trans haP
  have hX0 : 0 ≤ P ^ 2 / qmin * m⁻¹ :=
    mul_nonneg (div_nonneg (sq_nonneg _) hqmin.le) (inv_nonneg.2 hm0.le)
  have hY0 : 0 ≤ P ^ 2 / qmin := div_nonneg (sq_nonneg _) hqmin.le
  have hLw0 : 0 ≤ Lw := by positivity
  set Lw' := A₁ * (P ^ 2 / qmin) + Lw with hLw'def
  have hLw'0 : 0 ≤ Lw' := by positivity
  set K' := K * Real.exp (A₁ * (P - a)) * Real.exp Λ with hK'def
  have hK'0 : 0 ≤ K' := by positivity
  refine ⟨K' * Real.exp (P - a) *
      (4 * P + 2 * π * (P ^ 2 / qmin * m⁻¹ + A₀ * (P ^ 2 / qmin) + Lw')),
    A₀ * (P - a) + 1, P - a, by positivity,
    add_nonneg (mul_nonneg hA₀ (by linarith)) zero_le_one, by linarith, ?_⟩
  intro k isSin e₁ e₂ he₁ he₂ he₁₂ f G L δ hf hG hL hdata hδ0 η hη r hr
  set Mk : ℝ := (k : ℝ) ^ 2 * A₀ with hMkdef
  have hMk : 0 ≤ Mk := by positivity
  have hvolt := hvolt0 k
  set Ex := Real.exp ((Mk + 1) * (P - a))
  set M := 2 * π * max (P ^ 2 / qmin * m⁻¹) (Mk * (P ^ 2 / qmin) + Lw')
  have hEx0 : 0 ≤ Ex := (Real.exp_pos _).le
  have hM0 : 0 ≤ M := mul_nonneg (by positivity) (le_max_of_le_left hX0)
  have hfinal : 0 ≤ L + G ∧ |planeMode f e₁ e₂ k isSin r| ≤
      K' * Ex * (4 * P) * δ / η + K' * Ex * M * (L + G) * η := by
    set mode := planeMode f e₁ e₂ k isSin with hmode
    obtain ⟨hmG, hmL⟩ := planeMode_bound_lipschitz k isSin hr₀.1.le he₁ he₂ he₁₂ hf hG hL
    have hG0 : 0 ≤ G := by
      have := hmG r hr
      have h2 : 0 ≤ 2 * π * G := (abs_nonneg _).trans this
      nlinarith [pi_pos]
    have hL0 : 0 ≤ L := by
      have h1 := hmL r₀ ⟨le_rfl, hr₀.2.le⟩ R ⟨hr₀.2.le, le_rfl⟩
      have hpos : 0 < |r₀ - R| := abs_pos.2 (by linarith [hr₀.2])
      by_contra hneg; push Not at hneg
      have : 2 * π * L * |r₀ - R| < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hneg) hpos
      linarith [abs_nonneg (mode r₀ - mode R)]
    refine ⟨add_nonneg hL0 hG0, ?_⟩
    have hmode_cont : ContinuousOn mode (Icc r₀ R) := by
      refine Metric.continuousOn_iff.2 fun x hx ε hε => ⟨ε / (2 * π * L + 1),
        div_pos hε (by positivity), fun y hy hxy => ?_⟩
      rw [Real.dist_eq] at hxy ⊢
      calc |mode y - mode x| ≤ 2 * π * L * |y - x| := hmL y hy x hx
        _ ≤ (2 * π * L + 1) * |y - x| := by nlinarith [abs_nonneg (y - x)]
        _ < (2 * π * L + 1) * (ε / (2 * π * L + 1)) :=
            mul_lt_mul_of_pos_left hxy (by positivity)
        _ = ε := by field_simp
    set Hd := abelDensity ρinv ρ' mode
    have hHd_cont : ContinuousOn Hd (Icc a P) := by
      have hgc : ContinuousOn (fun u => mode (ρinv u)) (Icc a P) :=
        hmode_cont.comp (hinv_cont.mono hIcc) fun u hu => hmaps u hu
      exact (((continuousOn_id.pow 2).div hqc fun u hu => (hq_pos u hu).ne')).mul hgc
    have hHd_lip := abelDensity_lipschitz (q := q) (ρinv := ρinv) (ρ' := ρ') (g := mode)
      ha0.le (fun _ => rfl) hqmin hq_lo hq_hi hq_lip' hLq hmaps hLi hmG hmL (by positivity)
    have hHd_bd : ∀ u ∈ Icc a P, |Hd u| ≤ P ^ 2 / qmin * (2 * π * G) := by
      intro u hu
      have hqu := hq_pos u hu
      simp only [Hd, abelDensity]
      rw [abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) (by
        simpa [hqdef] using hqu.le))]
      have hu0 : 0 ≤ u := ha0.le.trans hu.1
      have h1 : u ^ 2 / (ρinv u * ρ' (ρinv u)) ≤ P ^ 2 / qmin := by
        have := hq_lo u hu
        exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hu0 hu.2 2) hqmin
          (by simpa [hqdef] using this)
      exact mul_le_mul h1 (hmG _ (hmaps u hu)) (abs_nonneg _) (by positivity)
    have hAbel : ∀ p ∈ Ioo a P,
        |∫ u in Ioo p P, (attKern k (betaKern q) (depthKern fun w => att (ρinv w) * w ^ 2 / q w)
          p u / √(u ^ 2 - p ^ 2)) * Hd u| ≤ π * (δ * Real.exp Λ) := by
      intro p hp
      have hp' : p ∈ Ioo 0 P := ⟨ha0.trans hp.1, hp.2⟩
      have hπ := ((hsimple.exists_angle_inv hR).1 p hp').2
      have h1 := plane_mode_att_radial_abs_le hR hsimple.cont hρd hρ'c hρ'pos
        hsimple.angle_strictAnti.antitoneOn hp' hπ he₁ he₂ he₁₂ hatt hAa hf hdata k isSin
      have h2 := plane_mode_att_volterra_eq (mode := mode) (a := att) hR hsimple.cont hρd hρ'c
        hρ'pos hleft hp' k (hqc.mono (Icc_subset_Icc_left hp.1.le))
        (fun w hw => hq_pos w ⟨hp.1.le.trans hw.1, hw.2⟩)
      simp only at h1 h2
      rw [h2]
      refine h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 ?_) hδ0) pi_pos.le)
      rw [hΛdef]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hp.1.le zero_le_two)
    have hb := hvolt Hd (P ^ 2 / qmin * (2 * π * G))
      (P ^ 2 / qmin * m⁻¹ * (2 * π * L) + 2 * π * G * Lw) (π * (δ * Real.exp Λ)) η hHd_cont
      hHd_bd hHd_lip hAbel hη.1 (by linarith [hη.2])
    set u := rho n r with hudef
    have hrI : r ∈ Icc 0 R := ⟨hr₀.1.le.trans hr.1, hr.2⟩
    have huI : u ∈ Icc a P := ⟨hm.monotoneOn hr₀I hrI hr.1, hm.monotoneOn hrI hRI hr.2⟩
    have hu0 : 0 < u := ha0.trans_le huI.1
    have hgr : mode r = Hd u * q u / u ^ 2 := by
      simp only [Hd, abelDensity, hudef, hleft r hrI, hqdef]
      have h1 : rho n r ≠ 0 := hu0.ne'
      have h2 : r ≠ 0 := (hr₀.1.trans_le hr.1).ne'
      have h3 := (hρ'pos r hrI).ne'
      field_simp
    have hfac : |q u / u ^ 2| ≤ K := by
      rw [abs_div, abs_of_pos (hq_pos u huI), abs_of_pos (pow_pos hu0 2)]
      exact div_le_div₀ hQmax0.le (hq_hi u huI) (pow_pos ha0 2) (pow_le_pow_left₀ ha0.le huI.1 2)
    have hLH : ((k : ℝ) ^ 2 * A₀ + A₁) * (P ^ 2 / qmin * (2 * π * G)) +
        (P ^ 2 / qmin * m⁻¹ * (2 * π * L) + 2 * π * G * Lw) ≤ M * (L + G) := by
      have h1 : P ^ 2 / qmin * m⁻¹ ≤ max (P ^ 2 / qmin * m⁻¹) (Mk * (P ^ 2 / qmin) + Lw') :=
        le_max_left _ _
      have h2 : Mk * (P ^ 2 / qmin) + Lw' ≤
          max (P ^ 2 / qmin * m⁻¹) (Mk * (P ^ 2 / qmin) + Lw') :=
        le_max_right _ _
      have hid : ((k : ℝ) ^ 2 * A₀ + A₁) * (P ^ 2 / qmin * (2 * π * G)) +
          (P ^ 2 / qmin * m⁻¹ * (2 * π * L) + 2 * π * G * Lw) =
          2 * π * G * (Mk * (P ^ 2 / qmin) + Lw') + 2 * π * L * (P ^ 2 / qmin * m⁻¹) := by
        rw [hMkdef, hLw'def]; ring
      rw [hid]
      calc 2 * π * G * (Mk * (P ^ 2 / qmin) + Lw') + 2 * π * L * (P ^ 2 / qmin * m⁻¹) ≤
          2 * π * G * max (P ^ 2 / qmin * m⁻¹) (Mk * (P ^ 2 / qmin) + Lw') +
            2 * π * L * max (P ^ 2 / qmin * m⁻¹) (Mk * (P ^ 2 / qmin) + Lw') :=
            add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity))
              (mul_le_mul_of_nonneg_left h1 (by positivity))
        _ = M * (L + G) := by simp only [M]; ring
    have hb' := hb u huI
    rw [hgr, mul_div_assoc, abs_mul]
    have he : 4 * (π * (δ * Real.exp Λ)) * P / (π * η) = 4 * P * (δ * Real.exp Λ) / η := by
      field_simp
    rw [he] at hb'
    have hη0 : 0 ≤ η := hη.1.le
    have hEx' : Real.exp (((k : ℝ) ^ 2 * A₀ + A₁ + 1) * (P - a)) =
        Ex * Real.exp (A₁ * (P - a)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hEx'] at hb'
    have hb2 : |Hd u| ≤ (4 * P * (δ * Real.exp Λ) / η + M * (L + G) * η) *
        (Ex * Real.exp (A₁ * (P - a))) := hb'.trans (by gcongr)
    exact att_mode_const_le hK0 hEx0 (Real.exp_pos _).le (Real.one_le_exp hΛ0) hη.1
      hM0 (add_nonneg hL0 hG0) hb2 hfac (abs_nonneg _)
  obtain ⟨hS0, hfin⟩ := hfinal
  obtain ⟨hC1, hC2⟩ := mode_const_le (c := P - a) k hK'0 hP0.le hX0 hY0 hLw'0 hA₀
  refine hfin.trans (add_le_add ?_ ?_)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC1 hδ0) hη.1.le
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2 hS0) hη.1.le


/-- **Hölder-`1/2` per-mode estimate for attenuated data, constants explicit in `k`.** As
`curved_herglotz_att_xray_mode_stability_uniform`, balanced: with `S = L + G > 0` and
`0 ≤ δ ≤ h₀² S`: `|planeMode f e₁ e₂ k isSin r| ≤ 2 B e^{D k²} √(δ S)` on `[r₀, R]`, with `B`,
`D`, `h₀` chosen before `k` and the plane. -/
theorem curved_herglotz_att_xray_mode_holder_uniform {n att : ℝ → ℝ} {R r₀ La : ℝ}
    (hR : 0 < R) (h : IsC2SimpleHerglotzRadial n R) (hr₀ : r₀ ∈ Ioo 0 R) (hLa : 0 ≤ La)
    (hatt_lip : ∀ r₁ ∈ Icc 0 R, ∀ r₂ ∈ Icc 0 R, |att r₁ - att r₂| ≤ La * |r₁ - r₂|) :
    ∃ B D h₀ : ℝ, 0 ≤ B ∧ 0 ≤ D ∧ 0 < h₀ ∧ ∀ (k : ℕ) (isSin : Bool),
      ∀ (e₁ e₂ : V), ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
      ∀ (f : V → ℝ) (G L δ : ℝ), ContinuousOn f (Metric.closedBall 0 R) →
        (∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → |f x| ≤ G) →
        (∀ x y : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R → |f x - f y| ≤ L * ‖x - y‖) →
        (∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
          ∀ c : AdmissibleRadialCurve R x y, radialLen n c.γ c.γ' = radialBdryDist n R x y →
            |attXRayIntegral n att f c.γ c.γ'| ≤ δ) →
        0 < L + G → 0 ≤ δ → δ ≤ h₀ ^ 2 * (L + G) →
        ∀ r ∈ Icc r₀ R, |planeMode f e₁ e₂ k isSin r| ≤
          2 * B * Real.exp (D * (k : ℝ) ^ 2) * √(δ * (L + G)) := by
  obtain ⟨B, D, h₀, hB, hD, hh₀, hmain0⟩ :=
    curved_herglotz_att_xray_mode_stability_uniform (V := V) hR h hr₀ hLa hatt_lip
  refine ⟨B, D, h₀, hB, hD, hh₀, ?_⟩
  intro k isSin e₁ e₂ he₁ he₂ he₁₂ f G L δ hf hG hL hdata hS hδ hδh r hr
  set C₁ := B * Real.exp (D * (k : ℝ) ^ 2) with hC₁def
  set C₂ := C₁
  have hC₁ : 0 ≤ C₁ := mul_nonneg hB (Real.exp_pos _).le
  have hC₂ : 0 ≤ C₂ := hC₁
  set S := L + G with hSdef
  have hmain' := fun η hη r hr =>
    hmain0 k isSin e₁ e₂ he₁ he₂ he₁₂ f G L δ hf hG hL hdata hδ η hη r hr
  have e2 : 2 * B * Real.exp (D * (k : ℝ) ^ 2) = C₁ + C₂ := by rw [hC₁def]; ring
  rw [e2]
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

open Finset in
/-- **Truncation estimate.** For a simple Herglotz radial medium and `0 < r₀ < R` there are
`C, D ≥ 0`, `h₀ > 0` depending only on `n`, `R`, `r₀` such that every source `f` continuous on
the ball, bounded by `G` and `L`-Lipschitz on the shell, with angular approximation order
`A (K + 1)^{-σ}` and attenuated X-ray data at most `δ` on all minimizing curves (`S = L + G > 0`,
`0 ≤ δ ≤ h₀² S`), satisfies, on every circle of radius `r ∈ [r₀, R]` in every plane through the
origin and for EVERY cut-off `K`,
`|f| ≤ C (K + 1) e^{D K²} √(δ S) + 5 A (K + 1)^{1 - σ}`. -/
theorem curved_herglotz_att_xray_angular_approx_bound {n att : ℝ → ℝ} {R r₀ La : ℝ}
    (hR : 0 < R) (h : IsC2SimpleHerglotzRadial n R) (hr₀ : r₀ ∈ Ioo 0 R) (hLa : 0 ≤ La)
    (hatt_lip : ∀ r₁ ∈ Icc 0 R, ∀ r₂ ∈ Icc 0 R, |att r₁ - att r₂| ≤ La * |r₁ - r₂|) :
    ∃ C D h₀ : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ 0 < h₀ ∧
      ∀ (f : V → ℝ) (G L A σ δ : ℝ), ContinuousOn f (Metric.closedBall 0 R) →
        (∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → |f x| ≤ G) →
        (∀ x y : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R → |f x - f y| ≤ L * ‖x - y‖) →
        HasAngularJacksonBound f A σ r₀ R →
        (∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
          ∀ c : AdmissibleRadialCurve R x y, radialLen n c.γ c.γ' = radialBdryDist n R x y →
            |attXRayIntegral n att f c.γ c.γ'| ≤ δ) →
        0 < L + G → 0 ≤ δ → δ ≤ h₀ ^ 2 * (L + G) →
        ∀ (e₁ e₂ : V), ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
        ∀ r ∈ Icc r₀ R, ∀ (φ : ℝ) (K : ℕ),
          |f (r • (Real.cos φ • e₁ + Real.sin φ • e₂))| ≤
            C * ((K : ℝ) + 1) * Real.exp (D * (K : ℝ) ^ 2) * √(δ * (L + G)) +
              5 * A * ((K : ℝ) + 1) ^ (1 - σ) := by
  obtain ⟨B, D, h₀, hB, hD, hh₀, hmain⟩ :=
    curved_herglotz_att_xray_mode_holder_uniform (V := V) hR h hr₀ hLa hatt_lip
  refine ⟨4 * B / π, D, h₀, by positivity, hD, hh₀, ?_⟩
  intro f G L A σ δ hfc hG hL htail hdata hS hδ hδh e₁ e₂ he₁ he₂ he₁₂ r hr φ K
  obtain ⟨a, b, hab⟩ := htail e₁ e₂ he₁ he₂ he₁₂ r hr K
  have hpi := pi_pos
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hrp : 0 < ((K : ℝ) + 1) ^ (-σ) := Real.rpow_pos_of_pos hK1 _
  have hA : 0 ≤ A := by
    have := (abs_nonneg _).trans (hab 0)
    exact nonneg_of_mul_nonneg_left this hrp
  have hcont : Continuous fun φ : ℝ => f (r • (Real.cos φ • e₁ + Real.sin φ • e₂)) := by
    refine hfc.comp_continuous (by fun_prop) fun φ => ?_
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      norm_cos_smul_add_sin_smul he₁ he₂ he₁₂, mul_one, Real.norm_of_nonneg
        (hr₀.1.le.trans hr.1)]
    exact hr.2
  have hb := abs_le_of_trig_approx hcont hab φ
  have hsum : ∑ j ∈ range (K + 1),
      (|planeMode f e₁ e₂ j false r| + |planeMode f e₁ e₂ j true r|) / π ≤
        4 * B / π * ((K : ℝ) + 1) * Real.exp (D * (K : ℝ) ^ 2) * √(δ * (L + G)) := by
    have hterm : ∀ j ∈ range (K + 1),
        (|planeMode f e₁ e₂ j false r| + |planeMode f e₁ e₂ j true r|) / π ≤
          4 * B / π * Real.exp (D * (K : ℝ) ^ 2) * √(δ * (L + G)) := by
      intro j hj
      have hjK : (j : ℝ) ≤ K := by exact_mod_cast (by have := mem_range.1 hj; omega : j ≤ K)
      have hexp : Real.exp (D * (j : ℝ) ^ 2) ≤ Real.exp (D * (K : ℝ) ^ 2) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg j) hjK 2) hD)
      have h1 := hmain j false e₁ e₂ he₁ he₂ he₁₂ f G L δ hfc hG hL hdata hS hδ hδh r hr
      have h2 := hmain j true e₁ e₂ he₁ he₂ he₁₂ f G L δ hfc hG hL hdata hS hδ hδh r hr
      have hsq := Real.sqrt_nonneg (δ * (L + G))
      have h3 : 2 * B * Real.exp (D * (j : ℝ) ^ 2) * √(δ * (L + G)) ≤
          2 * B * Real.exp (D * (K : ℝ) ^ 2) * √(δ * (L + G)) := by gcongr
      rw [div_le_iff₀ hpi]
      have e : 4 * B / π * Real.exp (D * (K : ℝ) ^ 2) * √(δ * (L + G)) * π =
          4 * B * Real.exp (D * (K : ℝ) ^ 2) * √(δ * (L + G)) := by field_simp
      rw [e]; linarith
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [Finset.sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  have htl : (4 * (K : ℝ) + 5) * (A * ((K : ℝ) + 1) ^ (-σ)) ≤
      5 * A * ((K : ℝ) + 1) ^ (1 - σ) := by
    rw [sub_eq_add_neg, Real.rpow_add hK1, Real.rpow_one]
    have : (4 * (K : ℝ) + 5) ≤ 5 * ((K : ℝ) + 1) := by
      have := Nat.cast_nonneg (α := ℝ) K; linarith
    have hAr := mul_nonneg hA hrp.le
    nlinarith
  linarith

/-- **Uniform stability from attenuated data for sources of angular approximation order
`σ > 1`.** For a simple Herglotz radial medium, a Lipschitz radial attenuation, `0 < r₀ < R`,
bounds `G`, `L` (`L + G > 0`), a tail constant `A` and `σ > 1`: for every `ε > 0` there is
`δ₀ > 0` such that every source `f` continuous on the ball,
bounded by `G` and `L`-Lipschitz on the shell, with angular approximation error `A (K + 1)^{-σ}`
and attenuated X-ray data at most `δ ≤ δ₀` on all minimizing curves satisfies `|f| ≤ ε` on every
circle of radius `r ∈ [r₀, R]` in every plane through the origin. (From the truncation estimate the
modulus is only logarithmic in `δ`; no explicit rate is stated. The restriction `σ > 1`, rather
than `σ > 0`, comes from this argument: `abs_le_of_trig_approx` loses a factor `4K + 5`.) -/
theorem curved_herglotz_att_xray_angular_approx_stability {n att : ℝ → ℝ} {R r₀ La : ℝ}
    (hR : 0 < R) (h : IsC2SimpleHerglotzRadial n R) (hr₀ : r₀ ∈ Ioo 0 R) (hLa : 0 ≤ La)
    (hatt_lip : ∀ r₁ ∈ Icc 0 R, ∀ r₂ ∈ Icc 0 R, |att r₁ - att r₂| ≤ La * |r₁ - r₂|)
    (G L A σ : ℝ) (hσ : 1 < σ) (hS : 0 < L + G) :
    ∀ ε > 0, ∃ δ₀ > 0, ∀ (f : V → ℝ) (δ : ℝ), ContinuousOn f (Metric.closedBall 0 R) →
        (∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → |f x| ≤ G) →
        (∀ x y : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R → |f x - f y| ≤ L * ‖x - y‖) →
        HasAngularJacksonBound f A σ r₀ R →
        (∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
          ∀ c : AdmissibleRadialCurve R x y, radialLen n c.γ c.γ' = radialBdryDist n R x y →
            |attXRayIntegral n att f c.γ c.γ'| ≤ δ) →
        0 ≤ δ → δ ≤ δ₀ →
        ∀ (e₁ e₂ : V), ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
        ∀ r ∈ Icc r₀ R, ∀ φ : ℝ, |f (r • (Real.cos φ • e₁ + Real.sin φ • e₂))| ≤ ε := by
  obtain ⟨C, D, h₀, hC, hD, hh₀, hmain⟩ :=
    curved_herglotz_att_xray_angular_approx_bound (V := V) hR h hr₀ hLa hatt_lip
  intro ε hε
  have hlim : Tendsto (fun K : ℕ => ((K : ℝ) + 1) ^ (1 - σ)) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop (y := σ - 1) (by linarith)).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    refine h1.congr fun K => ?_
    simp only [Function.comp_apply, neg_sub]
  set c := ε / (2 * (5 * |A| + 1)) with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨K, hK⟩ := (hlim.eventually (gt_mem_nhds hc0)).exists
  set M := C * ((K : ℝ) + 1) * Real.exp (D * (K : ℝ) ^ 2) with hM
  have hM0 : 0 ≤ M := by positivity
  set t := ε / (2 * (M + 1)) with ht
  have ht0 : 0 < t := by positivity
  refine ⟨min (h₀ ^ 2 * (L + G)) (t ^ 2 / (L + G)), lt_min (by positivity) (by positivity), ?_⟩
  intro f δ hfc hG hL htail hdata hδ hδ₀ e₁ e₂ he₁ he₂ he₁₂ r hr φ
  have hb := hmain f G L A σ δ hfc hG hL htail hdata hS hδ (hδ₀.trans (min_le_left _ _))
    e₁ e₂ he₁ he₂ he₁₂ r hr φ K
  have hsq : √(δ * (L + G)) ≤ t := by
    rw [Real.sqrt_le_left ht0.le]
    have := hδ₀.trans (min_le_right _ _)
    rw [le_div_iff₀ hS] at this
    linarith
  have h1 : M * √(δ * (L + G)) ≤ ε / 2 := by
    calc M * √(δ * (L + G)) ≤ M * t := mul_le_mul_of_nonneg_left hsq hM0
      _ ≤ (M + 1) * t := by nlinarith
      _ = ε / 2 := by rw [ht]; field_simp
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hx0 : 0 ≤ ((K : ℝ) + 1) ^ (1 - σ) := (Real.rpow_pos_of_pos hK1 _).le
  have h2 : 5 * A * ((K : ℝ) + 1) ^ (1 - σ) ≤ ε / 2 := by
    have hA := le_abs_self A
    calc 5 * A * ((K : ℝ) + 1) ^ (1 - σ) ≤ 5 * |A| * ((K : ℝ) + 1) ^ (1 - σ) := by gcongr
      _ ≤ (5 * |A| + 1) * c := by
          have : 5 * |A| * ((K : ℝ) + 1) ^ (1 - σ) ≤ 5 * |A| * c :=
            mul_le_mul_of_nonneg_left hK.le (by positivity)
          nlinarith
      _ = ε / 2 := by rw [hc]; field_simp
  have e : C * ((K : ℝ) + 1) * Real.exp (D * (K : ℝ) ^ 2) * √(δ * (L + G)) =
      M * √(δ * (L + G)) := by rw [hM]
  linarith

/-- **Whole-shell form.** In a finite-dimensional space of dimension `≥ 2` (e.g. `ℝ³`): under the
hypotheses of `curved_herglotz_att_xray_angular_approx_stability`, `|f x| ≤ ε` for every `x` in the
shell `r₀ ≤ ‖x‖ ≤ R`. -/
theorem curved_herglotz_att_xray_angular_approx_stability_shell [FiniteDimensional ℝ V]
    (hV : 2 ≤ Module.finrank ℝ V) {n att : ℝ → ℝ} {R r₀ La : ℝ} (hR : 0 < R)
    (h : IsC2SimpleHerglotzRadial n R) (hr₀ : r₀ ∈ Ioo 0 R) (hLa : 0 ≤ La)
    (hatt_lip : ∀ r₁ ∈ Icc 0 R, ∀ r₂ ∈ Icc 0 R, |att r₁ - att r₂| ≤ La * |r₁ - r₂|)
    (G L A σ : ℝ) (hσ : 1 < σ) (hS : 0 < L + G) :
    ∀ ε > 0, ∃ δ₀ > 0, ∀ (f : V → ℝ) (δ : ℝ), ContinuousOn f (Metric.closedBall 0 R) →
        (∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → |f x| ≤ G) →
        (∀ x y : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R → |f x - f y| ≤ L * ‖x - y‖) →
        HasAngularJacksonBound f A σ r₀ R →
        (∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
          ∀ c : AdmissibleRadialCurve R x y, radialLen n c.γ c.γ' = radialBdryDist n R x y →
            |attXRayIntegral n att f c.γ c.γ'| ≤ δ) →
        0 ≤ δ → δ ≤ δ₀ → ∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → |f x| ≤ ε := by
  intro ε hε
  obtain ⟨δ₀, hδ₀, hmain⟩ :=
    curved_herglotz_att_xray_angular_approx_stability (V := V) hR h hr₀ hLa hatt_lip G L A σ hσ
      hS ε hε
  refine ⟨δ₀, hδ₀, ?_⟩
  intro f δ hfc hG hL htail hdata hδ hδδ x hx1 hx2
  have hx0 : ‖x‖ ≠ 0 := (hr₀.1.trans_le hx1).ne'
  have he₁ : ‖‖x‖⁻¹ • x‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0]
  obtain ⟨e₂, he₂, he₁₂⟩ := exists_orthonormal_partner hV he₁
  have hb := hmain f δ hfc hG hL htail hdata hδ hδδ _ e₂ he₁ he₂ he₁₂ ‖x‖ ⟨hx1, hx2⟩ 0
  rwa [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, smul_smul,
    mul_inv_cancel₀ hx0, one_smul] at hb

/-- **Concrete instance in `ℝ³`**: `n(r) = 1 + 10 r²`, attenuation `a(r) = 3 + 5 r²`, sources with
angular approximation order `σ > 1`: uniform stability on the whole shell. -/
theorem quadIndex_att_xray_angular_approx_stability_example {R r₀ : ℝ} (hR : 0 < R)
    (hr₀ : r₀ ∈ Ioo 0 R) (G L A σ : ℝ) (hσ : 1 < σ) (hS : 0 < L + G) :
    ∀ ε > 0, ∃ δ₀ > 0, ∀ (f : EuclideanSpace ℝ (Fin 3) → ℝ) (δ : ℝ),
        ContinuousOn f (Metric.closedBall 0 R) →
        (∀ x : EuclideanSpace ℝ (Fin 3), r₀ ≤ ‖x‖ → ‖x‖ ≤ R → |f x| ≤ G) →
        (∀ x y : EuclideanSpace ℝ (Fin 3), r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R →
          |f x - f y| ≤ L * ‖x - y‖) →
        HasAngularJacksonBound f A σ r₀ R →
        (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
          ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
          ∀ c : AdmissibleRadialCurve R x y,
            radialLen (quadIndex 1 10) c.γ c.γ' = radialBdryDist (quadIndex 1 10) R x y →
            |attXRayIntegral (quadIndex 1 10) (quadIndex 3 5) f c.γ c.γ'| ≤ δ) →
        0 ≤ δ → δ ≤ δ₀ →
        ∀ x : EuclideanSpace ℝ (Fin 3), r₀ ≤ ‖x‖ → ‖x‖ ≤ R → |f x| ≤ ε := by
  refine curved_herglotz_att_xray_angular_approx_stability_shell (La := 10 * R) (by simp) hR
    (quadIndex_isC2SimpleHerglotzRadial (c₀ := 1) (c₁ := 10) hR one_pos (by norm_num)) hr₀
    (by positivity) ?_ G L A σ hσ hS
  intro r₁ hr₁ r₂ hr₂
  have hdiff : quadIndex 3 5 r₁ - quadIndex 3 5 r₂ = 5 * (r₁ + r₂) * (r₁ - r₂) := by
    simp only [quadIndex]; ring
  rw [hdiff, abs_mul, abs_of_nonneg (by nlinarith [hr₁.1, hr₂.1])]
  exact mul_le_mul_of_nonneg_right (by nlinarith [hr₁.2, hr₂.2]) (abs_nonneg _)

end MathlibExt.Analysis.Scattering.CurvedHerglotzAttenuatedXRayStability3D
