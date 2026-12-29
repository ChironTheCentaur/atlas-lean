/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayStability3D

/-! # Hölder stability of each angular mode of the curved geodesic X-ray transform

The medium `n(‖x‖)² |dx|²` on the ball of radius `R` (simple Herglotz radial index with a
Lipschitz `ρ'`, `IsC2SimpleHerglotzRadial`) and the X-ray integrals `geodesicXRayIntegral` along
length-minimizing boundary-to-boundary curves come from `CurvedHerglotzGeodesicXRayRigidity3D`
(D6), which proves injectivity mode by mode. This file makes that argument quantitative for ONE
angular Fourier mode at a time, extending `CurvedHerglotzGeodesicXRayStability3D` (D14, radial
sources) to non-radial sources mode by mode.

* `abel_cos_fubini`, `abs_abelCos_integral_le`: the Abel transform of the cosine-kernel data
  `∫_p^P cos(k Ψ(p, u)) H(u) / √(u² - p²) du` is `π ∫_s^P A_k(s, u) H(u) du`, so data at most
  `η` bound that second-kind Volterra integral by `2ηP/π`.
* `abs_le_of_volterra_data` (difference quotient with `A_k(u, u) = 1`) and
  `abs_le_of_integral_gronwall`; together `volterra_abel_cos_stability`:
  `|H| ≤ (4ηP/(πh) + (M_k G + L) h) exp((M_k + 1)(P - ε))`.
* `plane_mode_radial_abs_le`, `plane_mode_eq_abel`: X-ray data at most `δ` on every minimizing
  curve bound the cosine-kernel data of each plane mode by `π δ`.
* `planeMode`, `planeMode_bound_lipschitz`: the `k`-th cosine or sine mode on the circles of the
  plane `span {e₁, e₂}`, bounded by `2πG` and `2πL`-Lipschitz for a source bounded by `G` and
  `L`-Lipschitz on the shell `r₀ ≤ ‖x‖ ≤ R`.
* `curved_herglotz_xray_mode_stability`: `|planeMode f e₁ e₂ k isSin r| ≤ C₁ δ/h + C₂ (L + G) h`
  on `[r₀, R]`; `curved_herglotz_xray_mode_holder`: hence `≤ C √(δ (L + G))`;
  `quadIndex_xray_mode_holder_example`: for `n = 1 + 10 r²` in `ℝ³`.

Known on paper in stronger forms: sharp linear Sobolev stability for all sources on smooth simple
manifolds (Stefanov–Uhlmann 2004; Assylbekov–Stefanov 2020), and the mode-wise generalized Abel
inversion on spherically symmetric manifolds of low regularity (de Hoop–Ilmavirta 2017;
Ilmavirta–Mönkkönen et al. for spherically symmetric Finsler manifolds, arXiv 2203.16886). The
estimate here is weaker: one mode at a time, Hölder `1/2`, sup norms, with constants that grow
with `k`. Not covered: a bound for the whole source `f` (summing the modes needs decay in `k`
that these constants do not give), the behaviour near the centre `r₀ → 0`. -/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.CurvedHerglotzNonRadialXRayStability3D

open MeasureTheory Set Real Filter Topology InnerProductGeometry
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime
  MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayStability3D

/-! ## Abel–Fubini for the phase-shifted cosine kernel -/

/-- **Abel–Fubini with data.** The Abel transform of the cosine-kernel data
`d(p) = ∫_p^P cos(k Ψ(p, u)) H(u) / √(u² - p²) du` equals `π ∫_s^P A_k(s, u) H(u) du`. -/
theorem abel_cos_fubini {q H : ℝ → ℝ} {ε P Lq s : ℝ} (k : ℕ)
    (hε : 0 < ε) (hLq : 0 ≤ Lq)
    (hq_cont : ContinuousOn q (Icc ε P)) (hq_pos : ∀ w ∈ Icc ε P, 0 < q w)
    (hq_lip : ∀ w₁ ∈ Icc ε P, ∀ w₂ ∈ Icc ε P, |q w₁ - q w₂| ≤ Lq * |w₁ - w₂|)
    (hH_cont : ContinuousOn H (Icc ε P)) (hεs : ε ≤ s) (hsP : s < P) :
    π * ∫ u in s..P, abelCosKern q k s u * H u =
      ∫ p in Ioo s P, (2 * p / √(p ^ 2 - s ^ 2)) *
        ∫ u in Ioo p P, (Real.cos ((k : ℝ) * psiKern q p u) / √(u ^ 2 - p ^ 2)) * H u := by
  have hεP : ε < P := hεs.trans_lt hsP
  have hs : s ∈ Icc ε P := ⟨hεs, hsP.le⟩
  obtain ⟨Hmax, hHmax⟩ := isCompact_Icc.exists_bound_of_continuousOn hH_cont
  have hHmax_nn : 0 ≤ Hmax := (norm_nonneg (H ε)).trans (hHmax ε (left_mem_Icc.2 hεP.le))
  obtain ⟨LB2, hLB2, hB_jlip⟩ :=
    betaKern_joint_lipschitz hε hεP.le hLq hq_cont hq_pos hq_lip
  let μ := volume.restrict (Ioo s P)
  let K : ℝ → ℝ → ℝ := fun p u =>
    if p < u then
      (2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2))) *
        Real.cos ((k : ℝ) * √(u ^ 2 - p ^ 2) * betaKern q p u) * H u
    else 0
  -- Joint continuity of `betaKern` on `s < p < u < P` gives `AEStronglyMeasurable`
  have hB_cont_tri : ContinuousOn (fun z : ℝ × ℝ => betaKern q z.1 z.2)
      {z : ℝ × ℝ | s < z.1 ∧ z.1 < z.2 ∧ z.2 < P} := by
    refine Metric.continuousOn_iff.2 fun z hz δ hδ => ?_
    refine ⟨δ / (2 * (LB2 + 1)), div_pos hδ (by linarith), fun z' hz' hzz' => ?_⟩
    rw [Real.dist_eq]
    have h1 := hB_jlip z'.1 z'.2 z.1 z.2
      (hs.1.trans hz'.1.le) hz'.2.1.le hz'.2.2.le
      (hs.1.trans hz.1.le) hz.2.1.le hz.2.2.le
    have hd1 : |z'.1 - z.1| < δ / (2 * (LB2 + 1)) := by
      rw [← Real.dist_eq]; exact (le_max_left _ _).trans_lt (by rwa [← Prod.dist_eq])
    have hd2 : |z'.2 - z.2| < δ / (2 * (LB2 + 1)) := by
      rw [← Real.dist_eq]; exact (le_max_right _ _).trans_lt (by rwa [← Prod.dist_eq])
    calc |betaKern q z'.1 z'.2 - betaKern q z.1 z.2|
        ≤ LB2 * (|z'.1 - z.1| + |z'.2 - z.2|) := h1
      _ ≤ LB2 * (δ / (2 * (LB2 + 1)) + δ / (2 * (LB2 + 1))) :=
          mul_le_mul_of_nonneg_left (by linarith) hLB2
      _ < (LB2 + 1) * (δ / (LB2 + 1)) := by
          have : δ / (2 * (LB2 + 1)) + δ / (2 * (LB2 + 1)) = δ / (LB2 + 1) := by
            field_simp [(by linarith : LB2 + 1 ≠ 0)]; ring
          rw [this]
          exact mul_lt_mul_of_pos_right (by linarith) (div_pos hδ (by linarith))
      _ = δ := mul_div_cancel₀ δ (by linarith)
  have hK_aesm : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ) := by
    let T : Set (ℝ × ℝ) := {z : ℝ × ℝ | s < z.1 ∧ z.1 < z.2 ∧ z.2 < P}
    have hT_open : IsOpen T :=
      (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_fst continuous_snd).inter
          (isOpen_lt continuous_snd continuous_const))
    let gT : ℝ × ℝ → ℝ := fun z =>
      (2 * z.1 / (√(z.1 ^ 2 - s ^ 2) * √(z.2 ^ 2 - z.1 ^ 2))) *
        Real.cos ((k : ℝ) * √(z.2 ^ 2 - z.1 ^ 2) * betaKern q z.1 z.2) * H z.2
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
      have hcos_c : ContinuousOn
          (fun z : ℝ × ℝ =>
            Real.cos ((k : ℝ) * √(z.2 ^ 2 - z.1 ^ 2) * betaKern q z.1 z.2)) T :=
        Real.continuous_cos.continuousOn.comp
          (((continuousOn_const.mul
            (((continuous_snd.pow 2).sub (continuous_fst.pow 2)).sqrt).continuousOn)).mul
            hB_cont_tri) (mapsTo_univ _ _)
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
        ∫ p, ‖K p u‖ ∂μ ≤ π * Hmax := by
      intro u hu
      have hab := abel_weight_integrable_and_integral (hε.trans_le hs.1) hu.1
      let dom : ℝ → ℝ := fun p =>
        (Ioo s u).indicator
          (fun p => (2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2))) * Hmax) p
      have hdom_int : Integrable dom μ := by
        change IntegrableOn (fun p => (Ioo s u).indicator
          (fun p => (2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2))) * Hmax) p) (Ioo s P)
        rw [integrableOn_indicator_iff measurableSet_Ioo.nullMeasurableSet,
          inter_eq_left.2 (Ioo_subset_Ioo_right hu.2.le)]
        exact hab.1.mul_const Hmax
      have hK_meas_p : AEStronglyMeasurable (fun p => K p u) μ := by
        let gP : ℝ → ℝ := fun p =>
          (2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2))) *
            Real.cos ((k : ℝ) * √(u ^ 2 - p ^ 2) * betaKern q p u) * H u
        have hB_p : ContinuousOn (fun p => betaKern q p u) (Ioo s u) := by
          refine Metric.continuousOn_iff.2 fun p hp δ hδ => ?_
          refine ⟨δ / (LB2 + 1), div_pos hδ (by linarith), fun p' hp' hpp' => ?_⟩
          rw [Real.dist_eq]
          have h1 := hB_jlip p' u p u (hs.1.trans hp'.1.le) hp'.2.le hu.2.le
            (hs.1.trans hp.1.le) hp.2.le hu.2.le
          rw [sub_self, abs_zero, add_zero] at h1
          have h2 : |p' - p| < δ / (LB2 + 1) := by simpa [Real.dist_eq] using hpp'
          calc |betaKern q p' u - betaKern q p u| ≤ LB2 * |p' - p| := h1
            _ ≤ LB2 * (δ / (LB2 + 1)) := mul_le_mul_of_nonneg_left h2.le hLB2
            _ < (LB2 + 1) * (δ / (LB2 + 1)) := mul_lt_mul_of_pos_right (by linarith)
                (div_pos hδ (by linarith))
            _ = δ := mul_div_cancel₀ δ (by linarith)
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
          have h2 : ContinuousOn
              (fun p => Real.cos ((k : ℝ) * √(u ^ 2 - p ^ 2) * betaKern q p u)) (Ioo s u) :=
            Real.continuous_cos.continuousOn.comp
              ((continuousOn_const.mul
                ((continuousOn_const.sub (continuousOn_id.pow 2)).sqrt)).mul hB_p)
              (mapsTo_univ _ _)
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
          have hc : |Real.cos ((k : ℝ) * √(u ^ 2 - p ^ 2) * betaKern q p u)| ≤ 1 :=
            Real.abs_cos_le_one _
          have hm1 : 2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2)) *
              |Real.cos ((k : ℝ) * √(u ^ 2 - p ^ 2) * betaKern q p u)| ≤
              2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2)) := by
            simpa using mul_le_mul_of_nonneg_left hc hw_nn
          exact mul_le_mul hm1 hHu (abs_nonneg _) hw_nn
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
  have hLHS : ∫ p, ∫ u, K p u ∂μ ∂μ = ∫ p in Ioo s P, (2 * p / √(p ^ 2 - s ^ 2)) *
      ∫ u in Ioo p P, (Real.cos ((k : ℝ) * psiKern q p u) / √(u ^ 2 - p ^ 2)) * H u := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
    have hinner : ∫ u, K p u ∂μ =
        (2 * p / √(p ^ 2 - s ^ 2)) *
          ∫ u in Ioo p P,
            (Real.cos ((k : ℝ) * psiKern q p u) / √(u ^ 2 - p ^ 2)) * H u := by
      rw [← MeasureTheory.integral_const_mul]
      dsimp only [μ]
      have hind : ∫ u in Ioo s P, K p u = ∫ u in Ioo p P,
          (2 * p / √(p ^ 2 - s ^ 2)) *
            ((Real.cos ((k : ℝ) * psiKern q p u) / √(u ^ 2 - p ^ 2)) * H u) := by
        have hsub_eq : ∫ u in Ioo s P, K p u =
            ∫ u in Ioo s P, (Ioo p P).indicator
              (fun u => (2 * p / √(p ^ 2 - s ^ 2)) *
                ((Real.cos ((k : ℝ) * psiKern q p u) / √(u ^ 2 - p ^ 2)) * H u)) u := by
          refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
          simp only [K, Set.indicator, mem_Ioo]
          split_ifs with h1 h2 h2
          · rw [psiKern_eq_sqrt_mul_betaKern hε (hs.1.trans hp.1.le) h1 hu.2.le hq_cont hq_pos]
            have harg : (k : ℝ) * (√(u ^ 2 - p ^ 2) * betaKern q p u) =
                (k : ℝ) * √(u ^ 2 - p ^ 2) * betaKern q p u := by ring
            rw [harg]; ring
          · exact absurd ⟨h1, hu.2⟩ h2
          · exact absurd h2.1 h1
          · rfl
        rw [hsub_eq, MeasureTheory.setIntegral_indicator measurableSet_Ioo,
          inter_eq_right.2 (Ioo_subset_Ioo_left hp.1.le)]
      exact hind
    exact hinner
  have hRHS : ∫ u, ∫ p, K p u ∂μ ∂μ = π * ∫ u in s..P, abelCosKern q k s u * H u := by
    rw [intervalIntegral.integral_of_le hsP.le, integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have hinner : ∫ p in Ioo s P, K p u =
        (∫ p in Ioo s u,
          (2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2))) *
            Real.cos ((k : ℝ) * √(u ^ 2 - p ^ 2) * betaKern q p u)) * H u := by
      rw [← MeasureTheory.integral_mul_const]
      have hsub_eq : ∫ p in Ioo s P, K p u =
          ∫ p in Ioo s P, (Ioo s u).indicator
            (fun p => (2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2))) *
              Real.cos ((k : ℝ) * √(u ^ 2 - p ^ 2) * betaKern q p u) * H u) p := by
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
    rw [hinner, abel_inner_integral k hε hs.1 hu.1 hu.2.le hq_cont hq_pos]
    ring
  rw [← hRHS, ← hLHS, hswap]

/-- Cosine-kernel data at most `η` give `|∫_s^P A_k(s, u) H(u) du| ≤ 2ηP/π`. -/
theorem abs_abelCos_integral_le {q H : ℝ → ℝ} {ε P Lq s η : ℝ} (k : ℕ)
    (hε : 0 < ε) (hLq : 0 ≤ Lq)
    (hq_cont : ContinuousOn q (Icc ε P)) (hq_pos : ∀ w ∈ Icc ε P, 0 < q w)
    (hq_lip : ∀ w₁ ∈ Icc ε P, ∀ w₂ ∈ Icc ε P, |q w₁ - q w₂| ≤ Lq * |w₁ - w₂|)
    (hH_cont : ContinuousOn H (Icc ε P)) (hεs : ε ≤ s) (hsP : s < P)
    (hdata : ∀ p ∈ Ioo s P,
      |∫ u in Ioo p P, (Real.cos ((k : ℝ) * psiKern q p u) / √(u ^ 2 - p ^ 2)) * H u| ≤ η) :
    |∫ u in s..P, abelCosKern q k s u * H u| ≤ 2 * η * P / π := by
  have hs0 : 0 < s := hε.trans_le hεs
  obtain ⟨hwi, hw⟩ := abel_weight hs0 hsP.le
  have hle := norm_integral_le_of_norm_le (hwi.mul_const η) (μ := volume.restrict (Ioo s P))
    (f := fun p => (2 * p / √(p ^ 2 - s ^ 2)) *
      ∫ u in Ioo p P, (Real.cos ((k : ℝ) * psiKern q p u) / √(u ^ 2 - p ^ 2)) * H u)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (by linarith [hp.1])
        (sqrt_nonneg _))]
      exact mul_le_mul_of_nonneg_left (hdata p hp) (div_nonneg (by linarith [hp.1])
        (sqrt_nonneg _)))
  rw [Real.norm_eq_abs, MeasureTheory.integral_mul_const, hw,
    ← abel_cos_fubini k hε hLq hq_cont hq_pos hq_lip hH_cont hεs hsP, abs_mul,
    abs_of_pos pi_pos] at hle
  have hsq : √(P ^ 2 - s ^ 2) ≤ P := by
    rw [Real.sqrt_le_left (hs0.trans hsP).le]; nlinarith
  have hη : 0 ≤ η := (abs_nonneg _).trans (hdata ((s + P) / 2) ⟨by linarith, by linarith⟩)
  rw [le_div_iff₀ pi_pos]
  nlinarith [mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ 2 * η)]

/-! ## Quantitative second-kind Volterra step and integral Gronwall -/

/-- **Difference-quotient step.** If `A(u, u) = 1`, `A` is `Mk`-Lipschitz in its first slot, the
data `D(t) = ∫_t^P A(t, u) H(u) du` are at most `e`, and `H` is bounded by `G` and
`L`-Lipschitz, then `|H(s)| ≤ 2e/h + (Mk G + L) h + Mk ∫_s^P |H|` for `0 < h ≤ P - ε`. -/
theorem abs_le_of_volterra_data {A : ℝ → ℝ → ℝ} {H : ℝ → ℝ} {ε P Mk G L e h : ℝ}
    (hA_diag : ∀ u, A u u = 1)
    (hA_lip : ∀ s₁ s₂ u : ℝ, ε ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ u → u ≤ P →
      |A s₁ u - A s₂ u| ≤ Mk * (s₂ - s₁))
    (hA_cont : ∀ t ∈ Icc ε P, ContinuousOn (A t) (Icc t P))
    (hH_cont : ContinuousOn H (Icc ε P)) (hG : ∀ u ∈ Icc ε P, |H u| ≤ G)
    (hL : ∀ u ∈ Icc ε P, ∀ v ∈ Icc ε P, |H u - H v| ≤ L * |u - v|) (hMk : 0 ≤ Mk)
    (hD : ∀ t ∈ Icc ε P, |∫ u in t..P, A t u * H u| ≤ e) (hh : 0 < h) (hhP : h ≤ P - ε) :
    ∀ s ∈ Icc ε P, |H s| ≤ 2 * e / h + (Mk * G + L) * h + Mk * ∫ u in s..P, |H u| := by
  intro s hs
  set a := min s (P - h) with ha_def
  set b := a + h with hb_def
  have haε : ε ≤ a := le_min hs.1 (by linarith)
  have has : a ≤ s := min_le_left _ _
  have hbP : b ≤ P := by have := min_le_right s (P - h); linarith
  have hsb : s ≤ b := by
    rcases le_total s (P - h) with h1 | h1
    · rw [hb_def, ha_def, min_eq_left h1]; linarith
    · rw [hb_def, ha_def, min_eq_right h1]; linarith [hs.2]
  have hab : a ≤ b := by linarith
  have haI : a ∈ Icc ε P := ⟨haε, hab.trans hbP⟩
  have hbI : b ∈ Icc ε P := ⟨haε.trans hab, hbP⟩
  have hAa := hA_cont a haI
  have hAb := hA_cont b hbI
  have hAHa : ContinuousOn (fun u => A a u * H u) (Icc a P) :=
    hAa.mul (hH_cont.mono (Icc_subset_Icc_left haε))
  have hAHb : ContinuousOn (fun u => A b u * H u) (Icc b P) :=
    hAb.mul (hH_cont.mono (Icc_subset_Icc_left hbI.1))
  have hi1 := (hAHa.mono (Icc_subset_Icc_right hbP)).intervalIntegrable_of_Icc
    (μ := volume) hab
  have hi2 := (hAHa.mono (Icc_subset_Icc_left hab)).intervalIntegrable_of_Icc
    (μ := volume) hbP
  have hi3 := hAHb.intervalIntegrable_of_Icc (μ := volume) hbP
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have hDa := hD a haI
  have hDb := hD b hbI
  -- the tail difference
  have hdiffc : ContinuousOn (fun u => (A b u - A a u) * H u) (Icc b P) :=
    (hAHb.sub (hAHa.mono (Icc_subset_Icc_left hab))).congr fun u _ => by
      dsimp only [Pi.sub_apply]; ring
  have hHabs_s := (hH_cont.abs.mono (Icc_subset_Icc_left hs.1)).intervalIntegrable_of_Icc
    (μ := volume) hs.2
  have hHabs_b := (hH_cont.abs.mono (Icc_subset_Icc_left hbI.1)).intervalIntegrable_of_Icc
    (μ := volume) hbP
  have htail : |∫ u in b..P, (A b u - A a u) * H u| ≤ Mk * h * ∫ u in s..P, |H u| := by
    refine (intervalIntegral.abs_integral_le_integral_abs (μ := volume) hbP).trans ?_
    have hmon := intervalIntegral.integral_mono_on hbP
      (hdiffc.abs.intervalIntegrable_of_Icc (μ := volume) hbP)
      (hHabs_b.const_mul (Mk * h)) fun u hu => by
        rw [abs_mul, abs_sub_comm]
        have := hA_lip a b u haε hab hu.1 hu.2
        rw [hb_def, add_sub_cancel_left] at this
        exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
    rw [intervalIntegral.integral_const_mul] at hmon
    have hsb' : ∫ u in b..P, |H u| ≤ ∫ u in s..P, |H u| := by
      have hHabs_sb := (hH_cont.abs.mono (Icc_subset_Icc hs.1 hbP)).intervalIntegrable_of_Icc
        (μ := volume) hsb
      have hsp := intervalIntegral.integral_add_adjacent_intervals hHabs_sb hHabs_b
      have hnn : 0 ≤ ∫ u in s..b, |H u| :=
        intervalIntegral.integral_nonneg hsb fun _ _ => abs_nonneg _
      linarith
    exact hmon.trans (mul_le_mul_of_nonneg_left hsb' (by positivity))
  have hI1 : ∫ u in a..b, A a u * H u = (∫ u in a..P, A a u * H u) -
      (∫ u in b..P, A b u * H u) + ∫ u in b..P, (A b u - A a u) * H u := by
    have hsub := intervalIntegral.integral_sub hi3 hi2
    have hcongr : ∫ u in b..P, (A b u * H u - A a u * H u) =
        ∫ u in b..P, (A b u - A a u) * H u :=
      intervalIntegral.integral_congr fun u _ => by ring
    linarith
  have hI1_bd : |∫ u in a..b, A a u * H u| ≤ 2 * e + Mk * h * ∫ u in s..P, |H u| := by
    rw [hI1]
    calc |(∫ u in a..P, A a u * H u) - (∫ u in b..P, A b u * H u) +
          ∫ u in b..P, (A b u - A a u) * H u|
        ≤ |∫ u in a..P, A a u * H u| + |∫ u in b..P, A b u * H u| +
            |∫ u in b..P, (A b u - A a u) * H u| := by
          refine (abs_add_le _ _).trans ?_
          gcongr
          exact abs_sub _ _
      _ ≤ e + e + Mk * h * ∫ u in s..P, |H u| := by gcongr
      _ = 2 * e + Mk * h * ∫ u in s..P, |H u| := by ring
  -- the local average
  have hloc : |(∫ u in a..b, A a u * H u) - h * H s| ≤ h * ((Mk * G + L) * h) := by
    have hconst : h * H s = ∫ _ in a..b, H s := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hb_def, add_sub_cancel_left]
    rw [hconst, ← intervalIntegral.integral_sub hi1
      (intervalIntegrable_const (μ := volume) (c := H s))]
    refine (intervalIntegral.abs_integral_le_integral_abs (μ := volume) hab).trans ?_
    have hmon := intervalIntegral.integral_mono_on hab
      (((hAHa.mono (Icc_subset_Icc_right hbP)).sub
        continuousOn_const).abs.intervalIntegrable_of_Icc (μ := volume) hab)
      (intervalIntegrable_const (μ := volume) (c := (Mk * G + L) * h)) fun u hu => by
        have huI : u ∈ Icc ε P := ⟨haε.trans hu.1, hu.2.trans hbP⟩
        have h1 := hA_lip a u u haε hu.1 le_rfl (hu.2.trans hbP)
        rw [hA_diag] at h1
        have h2 := hL u huI s hs
        have hua : u - a ≤ h := by linarith [hu.2]
        have hus : |u - s| ≤ h := by
          rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
        have hGu := hG u huI
        have hG0 : 0 ≤ G := (abs_nonneg _).trans hGu
        have hL0 : 0 ≤ L := by
          by_contra hneg; push Not at hneg
          have := hL ε ⟨le_rfl, by linarith⟩ P ⟨by linarith, le_rfl⟩
          have hpos : 0 < |ε - P| := abs_pos.2 (by linarith)
          nlinarith [abs_nonneg (H ε - H P)]
        calc |A a u * H u - H s| = |(A a u - 1) * H u + (H u - H s)| := by ring_nf
          _ ≤ |A a u - 1| * |H u| + |H u - H s| := by
              rw [← abs_mul]; exact abs_add_le _ _
          _ ≤ (Mk * h) * G + L * h := by
              gcongr
              · exact h1.trans (mul_le_mul_of_nonneg_left hua hMk)
              · exact h2.trans (mul_le_mul_of_nonneg_left hus hL0)
          _ = (Mk * G + L) * h := by ring
    rw [intervalIntegral.integral_const, smul_eq_mul, hb_def, add_sub_cancel_left] at hmon
    exact hmon
  have hstep : h * |H s| ≤ h * (2 * e / h + (Mk * G + L) * h + Mk * ∫ u in s..P, |H u|) := by
    have h1 : h * |H s| = |h * H s| := by rw [abs_mul, abs_of_pos hh]
    have h2 : |h * H s| ≤ |(∫ u in a..b, A a u * H u) - h * H s| +
        |∫ u in a..b, A a u * H u| := by
      have := abs_add_le (h * H s - ∫ u in a..b, A a u * H u) (∫ u in a..b, A a u * H u)
      rw [sub_add_cancel, abs_sub_comm] at this
      exact this
    have hring : h * (2 * e / h + (Mk * G + L) * h + Mk * ∫ u in s..P, |H u|) =
        2 * e + h * ((Mk * G + L) * h) + Mk * h * ∫ u in s..P, |H u| := by
      field_simp
    linarith
  exact le_of_mul_le_mul_left hstep hh

/-- **Integral Gronwall.** `|H s| ≤ E + M ∫_s^P |H|` on `[ε, P]` gives
`|H s| ≤ E exp((M + 1)(P - ε))`. -/
theorem abs_le_of_integral_gronwall {H : ℝ → ℝ} {ε P E M : ℝ} (hεP : ε ≤ P)
    (hH_cont : ContinuousOn H (Icc ε P)) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hle : ∀ s ∈ Icc ε P, |H s| ≤ E + M * ∫ u in s..P, |H u|) :
    ∀ s ∈ Icc ε P, |H s| ≤ E * Real.exp ((M + 1) * (P - ε)) := by
  let Hc : ℝ → ℝ := fun u => |H (max ε (min P u))|
  have hHc_cont : Continuous Hc := by
    refine (hH_cont.abs.comp_continuous
      (continuous_const.max (continuous_const.min continuous_id)) fun u => ?_)
    exact ⟨le_max_left _ _, max_le hεP (min_le_left _ _)⟩
  have hHc_eq : ∀ u ∈ Icc ε P, Hc u = |H u| := fun u hu => by
    dsimp only [Hc]; rw [min_eq_right hu.2, max_eq_right hu.1]
  let Gf : ℝ → ℝ := fun t => ∫ u in (P - t)..P, Hc u
  have hG_deriv : ∀ t : ℝ, HasDerivAt Gf (Hc (P - t)) t := by
    intro t
    have hF : HasDerivAt (fun x => ∫ u in P..x, Hc u) (Hc (P - t)) (P - t) :=
      intervalIntegral.integral_hasDerivAt_right (hHc_cont.intervalIntegrable _ _)
        (hHc_cont.stronglyMeasurableAtFilter _ _) hHc_cont.continuousAt
    have hlin : HasDerivAt (fun r : ℝ => P - r) (-1) t := by
      simpa using (hasDerivAt_id' t).const_sub P
    have hneg := (hF.comp t hlin).neg
    have hfun : Gf = fun r => -(∫ u in P..(P - r), Hc u) := by
      ext r; dsimp only [Gf]; rw [intervalIntegral.integral_symm]
    rw [hfun]
    have hval : -(Hc (P - t) * -1) = Hc (P - t) := by ring
    rwa [hval] at hneg
  have hGcongr : ∀ t ∈ Icc (0 : ℝ) (P - ε), Gf t = ∫ u in (P - t)..P, |H u| := by
    intro t ht
    dsimp only [Gf]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (by linarith [ht.1])] at hu
    exact hHc_eq u ⟨by linarith [hu.1, ht.2], hu.2⟩
  have hG_nn : ∀ t ∈ Icc (0 : ℝ) (P - ε), 0 ≤ Gf t := fun t ht =>
    intervalIntegral.integral_nonneg (by linarith [ht.1]) fun _ _ => abs_nonneg _
  have hK : (M + 1) ≠ 0 := by linarith
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (f := Gf)
    (f' := fun t => Hc (P - t)) (δ := 0) (K := M + 1) (ε := E) (a := 0) (b := P - ε)
    (fun t _ => (hG_deriv t).continuousAt.continuousWithinAt)
    (fun t _ => (hG_deriv t).hasDerivWithinAt)
    (by simp [Gf])
    (fun t ht => by
      have htI : t ∈ Icc (0 : ℝ) (P - ε) := ⟨ht.1, ht.2.le⟩
      have hPt : P - t ∈ Icc ε P := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [Real.norm_of_nonneg (abs_nonneg _), Real.norm_of_nonneg (hG_nn t htI)]
      have h1 := hle (P - t) hPt
      have h2 : Hc (P - t) = |H (P - t)| := hHc_eq _ hPt
      rw [show |H (max ε (min P (P - t)))| = |H (P - t)| from h2, hGcongr t htI]
      have hnn : 0 ≤ ∫ u in (P - t)..P, |H u| := by rw [← hGcongr t htI]; exact hG_nn t htI
      nlinarith)
  intro s hs
  have htI : P - s ∈ Icc (0 : ℝ) (P - ε) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hb := hgr (P - s) htI
  rw [sub_zero, Real.norm_of_nonneg (hG_nn _ htI), gronwallBound_of_K_ne_0 hK, hGcongr _ htI,
    sub_sub_cancel] at hb
  simp only [zero_mul, zero_add] at hb
  have hx : 1 ≤ Real.exp ((M + 1) * (P - s)) := Real.one_le_exp (by nlinarith [hs.2])
  have hmono : Real.exp ((M + 1) * (P - s)) ≤ Real.exp ((M + 1) * (P - ε)) :=
    Real.exp_le_exp.2 (by nlinarith [hs.1])
  have hMK : M * (E / (M + 1)) ≤ E := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  have hint_nn : 0 ≤ ∫ u in s..P, |H u| :=
    intervalIntegral.integral_nonneg hs.2 fun _ _ => abs_nonneg _
  calc |H s| ≤ E + M * ∫ u in s..P, |H u| := hle s hs
    _ ≤ E + M * (E / (M + 1) * (Real.exp ((M + 1) * (P - s)) - 1)) := by gcongr
    _ ≤ E + E * (Real.exp ((M + 1) * (P - s)) - 1) := by
        rw [← mul_assoc]; gcongr
    _ = E * Real.exp ((M + 1) * (P - s)) := by ring
    _ ≤ E * Real.exp ((M + 1) * (P - ε)) := mul_le_mul_of_nonneg_left hmono hE

/-! ## Stability of the cosine-kernel Abel equation -/

/-- **Quantitative Abel–Volterra stability for the phase-shifted cosine kernel.** There is
`Mk ≥ 0`, depending only on `q`, `k`, `ε`, `P`, such that cosine-kernel data at most `η`, with
`|H| ≤ G` and `H` `L`-Lipschitz on `[ε, P]`, give
`|H| ≤ (4ηP/(πh) + (Mk G + L) h) exp((Mk + 1)(P - ε))` for every `0 < h ≤ P - ε`. -/
theorem volterra_abel_cos_stability {q : ℝ → ℝ} {ε P Lq : ℝ} (k : ℕ)
    (hε : 0 < ε) (hεP : ε < P) (hLq : 0 ≤ Lq)
    (hq_cont : ContinuousOn q (Icc ε P)) (hq_pos : ∀ w ∈ Icc ε P, 0 < q w)
    (hq_lip : ∀ w₁ ∈ Icc ε P, ∀ w₂ ∈ Icc ε P, |q w₁ - q w₂| ≤ Lq * |w₁ - w₂|) :
    ∃ Mk : ℝ, 0 ≤ Mk ∧ ∀ (H : ℝ → ℝ) (G L η h : ℝ), ContinuousOn H (Icc ε P) →
      (∀ u ∈ Icc ε P, |H u| ≤ G) →
      (∀ u ∈ Icc ε P, ∀ v ∈ Icc ε P, |H u - H v| ≤ L * |u - v|) →
      (∀ p ∈ Ioo ε P,
        |∫ u in Ioo p P, (Real.cos ((k : ℝ) * psiKern q p u) / √(u ^ 2 - p ^ 2)) * H u| ≤ η) →
      0 < h → h ≤ P - ε →
      ∀ s ∈ Icc ε P, |H s| ≤
        (4 * η * P / (π * h) + (Mk * G + L) * h) * Real.exp ((Mk + 1) * (P - ε)) := by
  obtain ⟨Mk, hMk, hA_lip⟩ := abelCosKern_lipschitz_fst k hε hεP.le hLq hq_cont hq_pos hq_lip
  refine ⟨Mk, hMk, fun H G L η h hH hG hL hdata hh hhP => ?_⟩
  have hη : 0 ≤ η := (abs_nonneg _).trans (hdata ((ε + P) / 2) ⟨by linarith, by linarith⟩)
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG ε ⟨le_rfl, hεP.le⟩)
  have hL0 : 0 ≤ L := by
    by_contra hneg; push Not at hneg
    have := hL ε ⟨le_rfl, hεP.le⟩ P ⟨hεP.le, le_rfl⟩
    have hpos : 0 < |ε - P| := abs_pos.2 (by linarith)
    nlinarith [abs_nonneg (H ε - H P)]
  have hP0 : 0 < P := hε.trans hεP
  have hD : ∀ t ∈ Icc ε P, |∫ u in t..P, abelCosKern q k t u * H u| ≤ 2 * η * P / π := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | htP
    · rw [intervalIntegral.integral_same, abs_zero]; positivity
    · exact abs_abelCos_integral_le k hε hLq hq_cont hq_pos hq_lip hH ht.1 htP
        fun p hp => hdata p ⟨ht.1.trans_lt hp.1, hp.2⟩
  have hstep := abs_le_of_volterra_data (A := abelCosKern q k) (abelCosKern_diag q k)
    hA_lip (fun t ht => abelCosKern_continuousOn_snd k hε hLq ht hq_cont hq_pos hq_lip)
    hH hG hL hMk hD hh hhP
  have hE : 0 ≤ 2 * (2 * η * P / π) / h + (Mk * G + L) * h := by positivity
  have hgr := abs_le_of_integral_gronwall hεP.le hH hMk hE hstep
  intro s hs
  have e : 2 * (2 * η * P / π) / h = 4 * η * P / (π * h) := by
    field_simp; ring
  rw [← e]
  exact hgr s hs

/-! ## Angular-mode data from X-ray data on a plane slice -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- **Quantitative plane-mode identity.** X-ray data at most `δ` on every minimizing curve give,
for each angular mode `k` (cosine or sine) on the plane `span {e₁, e₂}` and each `p`, a bound
`π δ` on the radial integral of the mode against the phase-shifted cosine kernel. -/
theorem plane_mode_radial_abs_le {n ρ' : ℝ → ℝ} {R p δ : ℝ} {e₁ e₂ : V} {f : V → ℝ}
    (hR : 0 < R) (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hanti : AntitoneOn (rayAngle n R) (Ioo 0 (rho n R)))
    (hp : p ∈ Ioo 0 (rho n R)) (hπ : rayAngle n R p < π)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : inner ℝ e₁ e₂ = 0)
    (hf : ContinuousOn f (Metric.closedBall 0 R))
    (hxray : ∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        |geodesicXRayIntegral n f c.γ c.γ'| ≤ δ)
    (k : ℕ) (isSin : Bool) :
    let r_p := turn n R p
    let ψ : ℝ → ℝ := fun r => ∫ s in r_p..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))
    let trig : ℝ → ℝ := fun φ => if isSin then Real.sin ((k : ℝ) * φ) else Real.cos ((k : ℝ) * φ)
    let mode : ℝ → ℝ := fun r =>
      ∫ φ in (0 : ℝ)..2 * π, f (r • (Real.cos φ • e₁ + Real.sin φ • e₂)) * trig φ
    |∫ r in Ioo r_p R,
      (Real.cos ((k : ℝ) * ψ r) * (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2))) * mode r| ≤ π * δ := by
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
  have hray_zero : ∀ φ₀ : ℝ,
      |∫ r in Ioo r_p R,
        (Fpol r (φ₀ + ψ r) + Fpol r (φ₀ - ψ r)) *
          (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2))| ≤ δ := by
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
    obtain ⟨x, y, c, hx, hy, hmin, heval⟩ :=
      exists_minimizing_clairaut_xray hR hn hρd hρ'c hρ'pos hanti hp hπ hu₁ hu₂ hu₁₂ hf
    have h0 := hxray x hx y hy c hmin
    rw [heval] at h0
    have hrot : ∀ a : ℝ, Real.cos a • u₁ + Real.sin a • u₂ =
        Real.cos (φ₀ + a) • e₁ + Real.sin (φ₀ + a) • e₂ := fun a => by
      dsimp only [u₁, u₂]; rw [Real.cos_add, Real.sin_add]
      simp only [smul_add, smul_smul]; module
    have hcongr : ∫ r in Ioo r_p R,
          (Fpol r (φ₀ + ψ r) + Fpol r (φ₀ - ψ r)) * (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2)) =
        ∫ r in Ioo r_p R,
          (f (r • (Real.cos (ψ r) • u₁ + Real.sin (ψ r) • u₂)) +
           f (r • (Real.cos (-(ψ r)) • u₁ + Real.sin (-(ψ r)) • u₂))) *
          (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2)) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
      rw [hrot (ψ r), hrot (-(ψ r)), ← sub_eq_add_neg]
    rw [hcongr]; exact h0
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  let μφ := volume.restrict (Ioo (0 : ℝ) (2 * π))
  let μr := volume.restrict (Ioo r_p R)
  let W : ℝ → ℝ := fun r => n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2)
  let G2 : ℝ → ℝ → ℝ := fun φ₀ r => (Fpol r (φ₀ + ψ r) + Fpol r (φ₀ - ψ r)) * W r * trig φ₀
  have hW_int : IntegrableOn W (Ioo r_p R) := by
    have h1 : IntegrableOn
        (fun r => (1 / 2 : ℝ) * (2 * rhoE n R r ^ 2 / (r * √(rhoE n R r ^ 2 - p ^ 2))))
        (Ioo r_p R) := (hTi.mono_set Ioo_subset_Ioc_self).const_mul (1 / 2 : ℝ)
    refine h1.congr_fun (fun r hr => ?_) measurableSet_Ioo
    have hr0 : 0 < r := hrp.1.trans hr.1
    have hrI : r ∈ Icc 0 R := ⟨hr0.le, hr.2.le⟩
    dsimp only [W]; rw [rhoE_eq hrI, rho]; field_simp [hr0.ne']
  have hψ_cont : ContinuousOn ψ (Icc r_p R) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := r_p)
      (b := R) (f := fun s => p / (s * √(rhoE n R s ^ 2 - p ^ 2)))
      (by rw [uIcc_of_le hrp.2.le, integrableOn_Icc_iff_integrableOn_Ioc]; exact hAi)
    rwa [uIcc_of_le hrp.2.le] at h1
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
          have h1 : ContinuousOn W (Ioo r_p R) := by
            have hsubI : Ioo r_p R ⊆ Icc 0 R :=
              Ioo_subset_Icc_self.trans (Icc_subset_Icc_left hrp.1.le)
            refine (((hn.mono hsubI).pow 2).mul continuousOn_id).div
              (((hρ_cont.mono hsubI).pow 2).sub continuousOn_const).sqrt fun r hr => by
                have hρgt : p < rho n r := by
                  rw [← hρrp]
                  exact hm ⟨hrp.1.le, hrp.2.le⟩ ⟨(hrp.1.trans hr.1).le, hr.2.le⟩ hr.1
                exact (sqrt_pos.2 (by nlinarith only [hp.1, hρgt])).ne'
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
    have hW_nn : 0 ≤ W z.2 := div_nonneg (mul_nonneg (sq_nonneg _) (hrp.1.trans hz.2.1).le)
      (sqrt_nonneg _)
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
  have hLHS : ‖∫ φ₀, ∫ r, G2 φ₀ r ∂μr ∂μφ‖ ≤ δ * μφ.real univ := by
    refine MeasureTheory.norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall
      fun φ₀ => ?_)
    dsimp only [G2, μr]
    rw [MeasureTheory.integral_mul_const, Real.norm_eq_abs, abs_mul]
    have htr_le : |trig φ₀| ≤ 1 := by
      dsimp only [trig]; split_ifs
      · exact Real.abs_sin_le_one _
      · exact Real.abs_cos_le_one _
    calc _ ≤ δ * 1 := mul_le_mul (hray_zero φ₀) htr_le (abs_nonneg _)
          ((abs_nonneg _).trans (hray_zero φ₀))
      _ = δ := mul_one δ
  have hμφ : μφ.real univ = 2 * π := by
    simp only [μφ, measureReal_restrict_apply_univ, Real.volume_real_Ioo, sub_zero,
      max_eq_left h2pi.le]
  rw [hμφ, hswap] at hLHS
  have h2 : ∫ r in Ioo r_p R, 2 * ((Real.cos ((k : ℝ) * ψ r) * W r) * mode r) =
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
    dsimp only [mode]; ring
  rw [MeasureTheory.integral_const_mul] at h2
  rw [← h2, Real.norm_eq_abs, abs_mul, abs_two] at hLHS
  dsimp only [W] at hLHS
  linarith

omit [CompleteSpace V] in
/-- Change of variables `u = ρ(r)` turning the plane-mode integral into the cosine-kernel Abel
integral of `abelDensity ρinv ρ' mode`. -/
theorem plane_mode_eq_abel {n ρ' ρinv mode : ℝ → ℝ} {R p : ℝ}
    (hR : 0 < R) (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hρinv_left : ∀ r ∈ Icc 0 R, ρinv (rho n r) = r)
    (hp : p ∈ Ioo 0 (rho n R)) (k : ℕ) :
    let q : ℝ → ℝ := fun w => ρinv w * ρ' (ρinv w)
    ∫ u in Ioo p (rho n R), (Real.cos ((k : ℝ) * psiKern q p u) / √(u ^ 2 - p ^ 2)) *
        abelDensity ρinv ρ' mode u =
      ∫ r in Ioo (turn n R p) R,
        (Real.cos ((k : ℝ) * (∫ s in (turn n R p)..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2)))) *
          (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2))) * mode r := by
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
  have hsub_vol := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := rho n) (f' := ρ')
    (g := fun u => (Real.cos ((k : ℝ) * psiKern q p u) / √(u ^ 2 - p ^ 2)) * H u)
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
  have hr0 : r ≠ 0 := (hrp.1.trans hr.1).ne'
  simp only [Function.comp_apply, H, abelDensity, hρinv_left r hrI, ← hpsi_eq r hr]
  dsimp only [ψ, rho]
  field_simp [(hρ'pos r hrI).ne']

/-! ## Angular modes of a Lipschitz source -/

/-- The `k`-th cosine (`isSin = false`) or sine (`isSin = true`) angular Fourier mode of `f` on
the circle of radius `r` in the plane `span {e₁, e₂}`. -/
def planeMode (f : V → ℝ) (e₁ e₂ : V) (k : ℕ) (isSin : Bool) (r : ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..2 * π, f (r • (Real.cos φ • e₁ + Real.sin φ • e₂)) *
    (if isSin then Real.sin ((k : ℝ) * φ) else Real.cos ((k : ℝ) * φ))

omit [CompleteSpace V] in
theorem norm_cos_smul_add_sin_smul {e₁ e₂ : V} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (he₁₂ : inner ℝ e₁ e₂ = 0) (φ : ℝ) : ‖Real.cos φ • e₁ + Real.sin φ • e₂‖ = 1 := by
  have hsq : ‖Real.cos φ • e₁ + Real.sin φ • e₂‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
      he₁, he₂, he₁₂, Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
    linarith [Real.sin_sq_add_cos_sq φ]
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)

omit [CompleteSpace V] in
/-- A source bounded by `G` and `L`-Lipschitz on the shell `r₀ ≤ ‖x‖ ≤ R` has angular modes
bounded by `2πG` and `2πL`-Lipschitz in `r ∈ [r₀, R]`. -/
theorem planeMode_bound_lipschitz {f : V → ℝ} {e₁ e₂ : V} {r₀ R G L : ℝ} (k : ℕ)
    (isSin : Bool) (hr₀ : 0 ≤ r₀) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (he₁₂ : inner ℝ e₁ e₂ = 0) (hf : ContinuousOn f (Metric.closedBall 0 R))
    (hG : ∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → |f x| ≤ G)
    (hL : ∀ x y : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R → |f x - f y| ≤ L * ‖x - y‖) :
    (∀ r ∈ Icc r₀ R, |planeMode f e₁ e₂ k isSin r| ≤ 2 * π * G) ∧
      ∀ r₁ ∈ Icc r₀ R, ∀ r₂ ∈ Icc r₀ R,
        |planeMode f e₁ e₂ k isSin r₁ - planeMode f e₁ e₂ k isSin r₂| ≤
          2 * π * L * |r₁ - r₂| := by
  set trig : ℝ → ℝ := fun φ =>
    if isSin then Real.sin ((k : ℝ) * φ) else Real.cos ((k : ℝ) * φ) with htrig
  have htr_le : ∀ φ, |trig φ| ≤ 1 := fun φ => by
    dsimp only [trig]; split_ifs
    · exact Real.abs_sin_le_one _
    · exact Real.abs_cos_le_one _
  have htrig_cont : Continuous trig := by
    dsimp only [trig]; split_ifs
    · exact Real.continuous_sin.comp (continuous_const.mul continuous_id)
    · exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hnorm : ∀ r ∈ Icc r₀ R, ∀ φ : ℝ, ‖r • (Real.cos φ • e₁ + Real.sin φ • e₂)‖ = r :=
    fun r hr φ => by
      rw [norm_smul, Real.norm_of_nonneg (hr₀.trans hr.1),
        norm_cos_smul_add_sin_smul he₁ he₂ he₁₂, mul_one]
  have h2pi : (0 : ℝ) ≤ 2 * π := by positivity
  refine ⟨fun r hr => ?_, fun r₁ hr₁ r₂ hr₂ => ?_⟩
  · have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π)
      (C := G) (f := fun φ => f (r • (Real.cos φ • e₁ + Real.sin φ • e₂)) * trig φ)
      fun φ _ => by
        rw [Real.norm_eq_abs, abs_mul]
        have h1 := hG _ (by rw [hnorm r hr φ]; exact hr.1) (by rw [hnorm r hr φ]; exact hr.2)
        have hG0 : 0 ≤ G := (abs_nonneg _).trans h1
        calc _ ≤ G * 1 := mul_le_mul h1 (htr_le φ) (abs_nonneg _) hG0
          _ = G := mul_one G
    rw [sub_zero, abs_of_nonneg h2pi, Real.norm_eq_abs] at this
    dsimp only [planeMode]
    linarith
  · have hcont : ∀ r ∈ Icc r₀ R,
        Continuous fun φ => f (r • (Real.cos φ • e₁ + Real.sin φ • e₂)) * trig φ := by
      intro r hr
      refine Continuous.mul ?_ htrig_cont
      refine hf.comp_continuous (continuous_const.smul ((Real.continuous_cos.smul
        continuous_const).add (Real.continuous_sin.smul continuous_const))) fun φ => ?_
      rw [Metric.mem_closedBall, dist_zero_right, hnorm r hr φ]; exact hr.2
    have hsub := intervalIntegral.integral_sub
      ((hcont r₁ hr₁).intervalIntegrable (μ := volume) 0 (2 * π))
      ((hcont r₂ hr₂).intervalIntegrable (μ := volume) 0 (2 * π))
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π)
      (C := L * |r₁ - r₂|)
      (f := fun φ => f (r₁ • (Real.cos φ • e₁ + Real.sin φ • e₂)) * trig φ -
        f (r₂ • (Real.cos φ • e₁ + Real.sin φ • e₂)) * trig φ)
      fun φ _ => by
        rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
        have h1 := hL _ _ (by rw [hnorm r₁ hr₁ φ]; exact hr₁.1)
          (by rw [hnorm r₁ hr₁ φ]; exact hr₁.2)
          (by rw [hnorm r₂ hr₂ φ]; exact hr₂.1) (by rw [hnorm r₂ hr₂ φ]; exact hr₂.2)
        rw [← sub_smul, norm_smul, norm_cos_smul_add_sin_smul he₁ he₂ he₁₂, mul_one,
          Real.norm_eq_abs] at h1
        have hL0 : 0 ≤ L * |r₁ - r₂| := (abs_nonneg _).trans h1
        calc _ ≤ L * |r₁ - r₂| * 1 := mul_le_mul h1 (htr_le φ) (abs_nonneg _) hL0
          _ = L * |r₁ - r₂| := mul_one _
    rw [sub_zero, abs_of_nonneg h2pi, Real.norm_eq_abs, hsub] at this
    dsimp only [planeMode]
    linarith

/-! ## Hölder stability of each angular mode -/

/-- **Per-mode stability of the curved geodesic X-ray transform.** For a simple Herglotz radial
medium (`IsC2SimpleHerglotzRadial`), `0 < r₀ < R` and an angular mode `k` (cosine or sine),
there are constants `C₁, C₂ ≥ 0`, `h₀ > 0` depending only on `n`, `R`, `r₀`, `k` (they are
chosen before the plane) such that: for every plane `span {e₁, e₂}` (`e₁, e₂` orthonormal) and
every source `f` continuous on the ball, bounded by `G` and
`L`-Lipschitz on the shell `r₀ ≤ ‖x‖ ≤ R`, whose X-ray integrals along all length-minimizing
boundary-to-boundary curves are at most `δ`, the mode satisfies
`|planeMode f e₁ e₂ k isSin r| ≤ C₁ δ/η + C₂ (L + G) η` on `[r₀, R]` for every `η ∈ (0, h₀]`.
The constants grow with `k`; no bound uniform in `k` is claimed. -/
theorem curved_herglotz_xray_mode_stability {n : ℝ → ℝ} {R r₀ : ℝ} (hR : 0 < R)
    (h : IsC2SimpleHerglotzRadial n R) (hr₀ : r₀ ∈ Ioo 0 R) (k : ℕ) (isSin : Bool) :
    ∃ C₁ C₂ h₀ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < h₀ ∧
      ∀ (e₁ e₂ : V), ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
      ∀ (f : V → ℝ) (G L δ : ℝ), ContinuousOn f (Metric.closedBall 0 R) →
        (∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → |f x| ≤ G) →
        (∀ x y : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R → |f x - f y| ≤ L * ‖x - y‖) →
        (∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
          ∀ c : AdmissibleRadialCurve R x y, radialLen n c.γ c.γ' = radialBdryDist n R x y →
            |geodesicXRayIntegral n f c.γ c.γ'| ≤ δ) →
        ∀ η ∈ Ioc 0 h₀, ∀ r ∈ Icc r₀ R,
          |planeMode f e₁ e₂ k isSin r| ≤ C₁ * δ / η + C₂ * (L + G) * η := by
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
  obtain ⟨Mk, hMk, hvolt⟩ := volterra_abel_cos_stability k ha0 haP hLq hqc hq_pos hq_lip'
  set Ex := Real.exp ((Mk + 1) * (P - a))
  set M := 2 * π * max (P ^ 2 / qmin * m⁻¹) (Mk * (P ^ 2 / qmin) + Lw)
  set K := Qmax / a ^ 2
  have hQmax0 : 0 < Qmax := hqmin.trans_le (hq_lo umax humax)
  have hK0 : 0 ≤ K := by positivity
  have hEx0 : 0 ≤ Ex := (Real.exp_pos _).le
  have hP0 : 0 < P := ha0.trans haP
  have hM0 : 0 ≤ M := mul_nonneg (by positivity) (le_max_of_le_left
    (mul_nonneg (div_nonneg (sq_nonneg _) hqmin.le) (inv_nonneg.2 hm0.le)))
  refine ⟨K * Ex * (4 * P), K * Ex * M, P - a, mul_nonneg (mul_nonneg hK0 hEx0) (by linarith),
    mul_nonneg (mul_nonneg hK0 hEx0) hM0, by linarith, ?_⟩
  intro e₁ e₂ he₁ he₂ he₁₂ f G L δ hf hG hL hdata η hη r hr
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
      |∫ u in Ioo p P, (Real.cos ((k : ℝ) * psiKern q p u) / √(u ^ 2 - p ^ 2)) * Hd u| ≤
        π * δ := by
    intro p hp
    have hp' : p ∈ Ioo 0 P := ⟨ha0.trans hp.1, hp.2⟩
    have hπ := ((hsimple.exists_angle_inv hR).1 p hp').2
    have h1 := plane_mode_radial_abs_le hR hsimple.cont hρd hρ'c hρ'pos
      hsimple.angle_strictAnti.antitoneOn hp' hπ he₁ he₂ he₁₂ hf hdata k isSin
    have h2 := plane_mode_eq_abel (mode := mode) hR hsimple.cont hρd hρ'c hρ'pos hleft hp' k
    simp only at h1 h2
    rw [h2]
    exact h1
  have hb := hvolt Hd (P ^ 2 / qmin * (2 * π * G))
    (P ^ 2 / qmin * m⁻¹ * (2 * π * L) + 2 * π * G * Lw) (π * δ) η hHd_cont hHd_bd hHd_lip
    hAbel hη.1 (by linarith [hη.2])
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
  have hLH : Mk * (P ^ 2 / qmin * (2 * π * G)) +
      (P ^ 2 / qmin * m⁻¹ * (2 * π * L) + 2 * π * G * Lw) ≤ M * (L + G) := by
    have h1 : P ^ 2 / qmin * m⁻¹ ≤ max (P ^ 2 / qmin * m⁻¹) (Mk * (P ^ 2 / qmin) + Lw) :=
      le_max_left _ _
    have h2 : Mk * (P ^ 2 / qmin) + Lw ≤ max (P ^ 2 / qmin * m⁻¹) (Mk * (P ^ 2 / qmin) + Lw) :=
      le_max_right _ _
    have hpi := pi_pos
    simp only [M]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * π * L),
      mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * π * G)]
  have hb' := hb u huI
  rw [hgr, mul_div_assoc, abs_mul]
  have he : 4 * (π * δ) * P / (π * η) = 4 * P * δ / η := by field_simp
  rw [he] at hb'
  have hη0 : 0 ≤ η := hη.1.le
  have hb2 : |Hd u| ≤ (4 * P * δ / η + M * (L + G) * η) * Ex := hb'.trans (by gcongr)
  calc |Hd u| * |q u / u ^ 2| ≤ ((4 * P * δ / η + M * (L + G) * η) * Ex) * K :=
        mul_le_mul hb2 hfac (abs_nonneg _) ((abs_nonneg _).trans hb2)
    _ = K * Ex * (4 * P) * δ / η + K * Ex * M * (L + G) * η := by
        field_simp

/-- **Hölder-`1/2` form of the per-mode estimate.** Under the hypotheses of
`curved_herglotz_xray_mode_stability`, with `S = L + G > 0` and `0 ≤ δ ≤ h₀² S`:
`|planeMode f e₁ e₂ k isSin r| ≤ C √(δ S)` on `[r₀, R]`, with `C` and `h₀` depending only on
`n`, `R`, `r₀` and `k` (chosen before the plane). One angular mode at a time. -/
theorem curved_herglotz_xray_mode_holder {n : ℝ → ℝ} {R r₀ : ℝ} (hR : 0 < R)
    (h : IsC2SimpleHerglotzRadial n R) (hr₀ : r₀ ∈ Ioo 0 R) (k : ℕ) (isSin : Bool) :
    ∃ C h₀ : ℝ, 0 ≤ C ∧ 0 < h₀ ∧
      ∀ (e₁ e₂ : V), ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
      ∀ (f : V → ℝ) (G L δ : ℝ), ContinuousOn f (Metric.closedBall 0 R) →
        (∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → |f x| ≤ G) →
        (∀ x y : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R → |f x - f y| ≤ L * ‖x - y‖) →
        (∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
          ∀ c : AdmissibleRadialCurve R x y, radialLen n c.γ c.γ' = radialBdryDist n R x y →
            |geodesicXRayIntegral n f c.γ c.γ'| ≤ δ) →
        0 < L + G → 0 ≤ δ → δ ≤ h₀ ^ 2 * (L + G) →
        ∀ r ∈ Icc r₀ R, |planeMode f e₁ e₂ k isSin r| ≤ C * √(δ * (L + G)) := by
  obtain ⟨C₁, C₂, h₀, hC₁, hC₂, hh₀, hmain⟩ :=
    curved_herglotz_xray_mode_stability (V := V) hR h hr₀ k isSin
  refine ⟨C₁ + C₂, h₀, by linarith, hh₀, ?_⟩
  intro e₁ e₂ he₁ he₂ he₁₂ f G L δ hf hG hL hdata hS hδ hδh r hr
  set S := L + G with hSdef
  have hmain' := hmain e₁ e₂ he₁ he₂ he₁₂ f G L δ hf hG hL hdata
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

/-- **Concrete strongly curved instance**: the per-mode Hölder estimate for the medium
`n(r) = 1 + 10 r²` on the ball of radius `R` in `ℝ³`, on the plane spanned by the first two
coordinate vectors. -/
theorem quadIndex_xray_mode_holder_example {R r₀ : ℝ} (hR : 0 < R) (hr₀ : r₀ ∈ Ioo 0 R)
    (k : ℕ) (isSin : Bool) :
    ∃ C h₀ : ℝ, 0 ≤ C ∧ 0 < h₀ ∧
      ∀ (f : EuclideanSpace ℝ (Fin 3) → ℝ) (G L δ : ℝ), ContinuousOn f (Metric.closedBall 0 R) →
        (∀ x : EuclideanSpace ℝ (Fin 3), r₀ ≤ ‖x‖ → ‖x‖ ≤ R → |f x| ≤ G) →
        (∀ x y : EuclideanSpace ℝ (Fin 3), r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R →
          |f x - f y| ≤ L * ‖x - y‖) →
        (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
          ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
          ∀ c : AdmissibleRadialCurve R x y,
            radialLen (quadIndex 1 10) c.γ c.γ' = radialBdryDist (quadIndex 1 10) R x y →
            |geodesicXRayIntegral (quadIndex 1 10) f c.γ c.γ'| ≤ δ) →
        0 < L + G → 0 ≤ δ → δ ≤ h₀ ^ 2 * (L + G) →
        ∀ r ∈ Icc r₀ R,
          |planeMode f (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
            (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) k isSin r| ≤ C * √(δ * (L + G)) := by
  obtain ⟨C, h₀, hC, hh₀, hmain⟩ := curved_herglotz_xray_mode_holder
    (V := EuclideanSpace ℝ (Fin 3)) hR
    (quadIndex_isC2SimpleHerglotzRadial (c₀ := 1) (c₁ := 10) hR one_pos (by norm_num)) hr₀ k
    isSin
  exact ⟨C, h₀, hC, hh₀, hmain _ _ (by simp) (by simp)
    (by simp [EuclideanSpace.inner_single_left])⟩

end MathlibExt.Analysis.Scattering.CurvedHerglotzNonRadialXRayStability3D
