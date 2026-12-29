/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D

/-!
# Attenuated geodesic X-ray rigidity on curved radial Herglotz balls in 3D

For a simple Herglotz radial index `n` on `[0, R]` (metric `n(‖x‖)² |dx|²` on `B_R ⊂ ℝ³`)
whose radial momentum `ρ = r n` has a Lipschitz derivative (`IsC2SimpleHerglotzRadial`:
`C^{1,1}`, e.g. `C²`), and a Lipschitz radial attenuation `a` on `[0, R]` (any sign, any size),
the attenuated ray integral
`attXRayIntegral n a f γ γ' = ∫₀¹ f(γ t) e^{-∫_t^1 a n |γ'|} n(‖γ t‖) ‖γ' t‖ dt`
determines a continuous `f`: if it vanishes along every length-minimizing `C¹`
boundary-to-boundary curve, then `f ≡ 0` on the closed ball
(`curved_herglotz_att_xray_injectivity_3D`). A concrete instance is
`quadIndex_att_xray_injectivity_3D_example` (`n = 1 + 10 r²`, `a = 3 + 5 r²`).

This is known mathematics: the attenuated (and matrix-weighted) geodesic X-ray transform is
injective on compact manifolds of dimension `≥ 3` with strictly convex boundary admitting a
strictly convex function (Paternain–Salo–Uhlmann–Zhou, arXiv 1605.07894); the 2D case is
Salo–Uhlmann (J. Differential Geom. 88 (2011)). This file is a formalization of the radial
special case, built on the unattenuated theorem `curved_herglotz_xray_injectivity_3D`.

## Proof outline

1. **Reversal and `cosh`.** On the Clairaut minimizer `c` of impact parameter `p` and on its
   reversal (also minimizing), the optical depths are `ℓ(Φ) ∓ ℓ(β)` for an odd function `ℓ` of
   the polar angle `β`; so `I(c) + I(rev c) = 2 e^{-ℓ(Φ)} · X(f · cosh(L(‖·‖)))`, an unattenuated
   ray integral with the radial weight `cosh L(r)`, `L(r) = ∫_{r_p}^r a ρ²/(s √(ρ² - p²)) ds`
   (`exists_minimizing_clairaut_att_xray`).
2. **Modes.** Fourier modes in the rotation angle give, for each `k`, an Abel equation in
   `u = ρ(r)` with kernel `cos(k √(u²-p²) B) · cosh(√(u²-p²) C)`, where `B` is the phase factor of
   the unattenuated file and `C = depthKern (a∘ρ⁻¹ · w²/q)` is a cosine average
   (`plane_mode_att_radial_eq_zero`, `plane_mode_att_volterra_eq_zero`).
3. **Volterra–Gronwall.** A generic Abel–Volterra uniqueness theorem
   (`volterra_abel_gen_eq_zero`) needs only a bounded, diagonal-one, Lipschitz-in-`s` kernel;
   `|cosh x - cosh y| ≤ cosh M · |x² - y²|` removes the square root as in the cosine case
   (`volterra_attKern_eq_zero`, `volterra_medium_eq_zero`). This is where `a` must be Lipschitz.
4. **Closure.** Every mode vanishes, so `f = 0` on every plane through `0`, hence on the ball.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.CurvedHerglotzAttenuatedXRayRigidity3D

open MeasureTheory Set Real Filter Topology InnerProductGeometry
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime
  MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D

/-! ## Section 1: a generic Abel–Volterra–Gronwall uniqueness theorem -/

/-- The Abel transform of a kernel `G`, in the variable `p = √(s² cos²α + u² sin²α)`. -/
def abelKern (G : ℝ → ℝ → ℝ) (s u : ℝ) : ℝ :=
  (2 / π) * ∫ α in (0 : ℝ)..π / 2, G (sqrtMix s u α) u

/-- `∫_s^u (2p / (√(p² - s²) √(u² - p²))) G(p, u) dp = π * abelKern G s u`. -/
theorem abel_inner_integral_gen (G : ℝ → ℝ → ℝ) {s u : ℝ} (hs0 : 0 < s) (hsu : s < u) :
    ∫ p in Ioo s u,
        (2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2))) *
          G p u =
      π * abelKern G s u := by
  have hu0 : 0 < u := hs0.trans hsu
  have hdiff : 0 < u ^ 2 - s ^ 2 := by nlinarith
  let p : ℝ → ℝ := fun α => sqrtMix s u α
  let p' : ℝ → ℝ := fun α => (u ^ 2 - s ^ 2) * Real.sin α * Real.cos α / p α
  have hp_cont : ContinuousOn p (uIcc 0 (π / 2)) := (continuous_sqrtMix s u).continuousOn
  have hp_in : ∀ α : ℝ, p α ∈ Icc s u := fun α =>
    ⟨le_sqrtMix hs0.le hsu.le, sqrtMix_le hs0.le hsu.le⟩
  have hp_pos : ∀ α : ℝ, 0 < p α := fun α => hs0.trans_le (hp_in α).1
  have hp_deriv : ∀ α ∈ Ioo (0 : ℝ) (π / 2), HasDerivAt p (p' α) α := by
    intro α _
    have hsq_pos : 0 < s ^ 2 * Real.cos α ^ 2 + u ^ 2 * Real.sin α ^ 2 := by
      have h1 : 0 < p α ^ 2 := sq_pos_of_pos (hp_pos α)
      rwa [show p α ^ 2 = _ from sqrtMix_sq] at h1
    have hd1 : HasDerivAt (fun t => s ^ 2 * Real.cos t ^ 2 + u ^ 2 * Real.sin t ^ 2)
        (2 * (u ^ 2 - s ^ 2) * Real.sin α * Real.cos α) α := by
      have hc := ((Real.hasDerivAt_cos α).pow 2).const_mul (s ^ 2)
      have hs' := ((Real.hasDerivAt_sin α).pow 2).const_mul (u ^ 2)
      convert hc.add hs' using 1; ring
    have hsqd := hd1.sqrt hsq_pos.ne'
    have hval : 2 * (u ^ 2 - s ^ 2) * Real.sin α * Real.cos α /
        (2 * √(s ^ 2 * Real.cos α ^ 2 + u ^ 2 * Real.sin α ^ 2)) = p' α := by
      dsimp [p', p, sqrtMix]; field_simp [(sqrt_pos.2 hsq_pos).ne']
    rwa [hval] at hsqd
  have hp'_nn : ∀ α ∈ Ioo (0 : ℝ) (π / 2), 0 ≤ p' α := by
    intro α hα
    have hsin := (Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, pi_pos])).le
    have hcos := (Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, pi_pos], hα.2⟩).le
    exact div_nonneg (by positivity) (hp_pos α).le
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := p) (f' := p')
    (g := fun x => (2 * x / (√(x ^ 2 - s ^ 2) * √(u ^ 2 - x ^ 2))) *
      G x u)
    (a := 0) (b := π / 2) hp_cont
    (by rw [min_eq_left (by positivity), max_eq_right (by positivity)]; exact hp_deriv)
    (by rw [min_eq_left (by positivity), max_eq_right (by positivity)]; exact hp'_nn)
  have hp0 : p 0 = s := by simp [p, sqrtMix, Real.cos_zero, Real.sin_zero, sqrt_sq hs0.le]
  have hppi : p (π / 2) = u := by
    simp [p, sqrtMix, Real.cos_pi_div_two, Real.sin_pi_div_two, sqrt_sq hu0.le]
  rw [hp0, hppi, intervalIntegral.integral_of_le hsu.le, integral_Ioc_eq_integral_Ioo] at hsub
  rw [← hsub]
  unfold abelKern
  have hpi : π * ((2 / π) * ∫ α in (0 : ℝ)..π / 2, G (sqrtMix s u α) u) =
      ∫ α in (0 : ℝ)..π / 2, 2 * G (sqrtMix s u α) u := by
    rw [← mul_assoc, mul_div_cancel₀ 2 pi_ne_zero, ← intervalIntegral.integral_const_mul]
  rw [hpi, intervalIntegral.integral_of_le (by positivity),
    intervalIntegral.integral_of_le (by positivity),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun α hα => ?_
  have hsin_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, pi_pos])
  have hcos_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, pi_pos], hα.2⟩
  have hsq1 : p α ^ 2 - s ^ 2 = (u ^ 2 - s ^ 2) * Real.sin α ^ 2 := by
    have h1 := sqrtMix_sq (a := s) (b := u) (θ := α)
    have hsc := Real.sin_sq_add_cos_sq α
    dsimp only [p]; nlinarith
  have hsq2 : u ^ 2 - p α ^ 2 = (u ^ 2 - s ^ 2) * Real.cos α ^ 2 := by
    have h1 := sqrtMix_sq (a := s) (b := u) (θ := α)
    have hsc := Real.sin_sq_add_cos_sq α
    dsimp only [p]; nlinarith
  have hrt1 : √(p α ^ 2 - s ^ 2) = √(u ^ 2 - s ^ 2) * Real.sin α := by
    rw [hsq1, sqrt_mul hdiff.le, sqrt_sq hsin_pos.le]
  have hrt2 : √(u ^ 2 - p α ^ 2) = √(u ^ 2 - s ^ 2) * Real.cos α := by
    rw [hsq2, sqrt_mul hdiff.le, sqrt_sq hcos_pos.le]
  have hrt_diff : 0 < √(u ^ 2 - s ^ 2) := sqrt_pos.2 hdiff
  have hsq_rt : u ^ 2 - s ^ 2 = √(u ^ 2 - s ^ 2) ^ 2 := (sq_sqrt hdiff.le).symm
  simp only [Function.comp_apply, p', hrt1, hrt2]
  rw [hsq_rt]
  field_simp [(hp_pos α).ne', hsin_pos.ne', hcos_pos.ne', hrt_diff.ne']
  rw [sqrt_sq hrt_diff.le]


/-- **Generic Abel–Volterra uniqueness.** If `∫_p^P G(p,u) H(u)/√(u²-p²) du = 0` for all
`p ∈ [ε, P)`, with `G` bounded, `G(u,u) = 1` and the Abel transform of `G` Lipschitz in its first
variable, then `H = 0` on `[ε, P]`. -/
theorem volterra_abel_gen_eq_zero {G : ℝ → ℝ → ℝ} {H : ℝ → ℝ} {ε P Kmax Mk : ℝ}
    (hε : 0 < ε) (hεP : ε < P) (hKmax : 0 ≤ Kmax) (hMk_nn : 0 ≤ Mk)
    (hG_cont : ContinuousOn (fun z : ℝ × ℝ => G z.1 z.2)
      {z : ℝ × ℝ | ε ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ P})
    (hG_bd : ∀ p u, ε ≤ p → p ≤ u → u ≤ P → |G p u| ≤ Kmax)
    (hA_lip : ∀ s₁ s₂ u : ℝ, ε ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ u → u ≤ P →
      |abelKern G s₁ u - abelKern G s₂ u| ≤ Mk * (s₂ - s₁))
    (hA_cont : ∀ s ∈ Icc ε P, ContinuousOn (fun u => abelKern G s u) (Icc s P))
    (hA_diag : ∀ s ∈ Icc ε P, abelKern G s s = 1)
    (hH_cont : ContinuousOn H (Icc ε P))
    (hH_zero : ∀ p ∈ Ico ε P,
      ∫ u in Ioo p P, (G p u / √(u ^ 2 - p ^ 2)) * H u = 0) :
    ∀ s ∈ Icc ε P, H s = 0 := by
  obtain ⟨Hmax, hHmax⟩ := isCompact_Icc.exists_bound_of_continuousOn hH_cont
  have hHmax_nn : 0 ≤ Hmax := (norm_nonneg (H ε)).trans (hHmax ε (left_mem_Icc.2 hεP.le))
  -- Step 1: Abel-Fubini transform giving `∫_s^P abelKern G s u * H u du = 0` for `s ∈ [ε, P]`
  have hAbel : ∀ s ∈ Icc ε P, ∫ u in s..P, abelKern G s u * H u = 0 := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with rfl | hsP
    · simp
    · let μ := volume.restrict (Ioo s P)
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
      -- LHS (`∫ p, ∫ u, K p u`) is `0` because the inner `u`-integral vanishes on `(s, P)`
      have hLHS : ∫ p, ∫ u, K p u ∂μ ∂μ = 0 := by
        refine MeasureTheory.integral_eq_zero_of_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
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
        simp only [Pi.zero_apply]; rw [hinner, hH_zero p ⟨hs.1.trans hp.1.le, hp.2⟩, mul_zero]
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
      have hprod0 : π * ∫ u in s..P, abelKern G s u * H u = 0 := by linarith
      exact (mul_eq_zero.1 hprod0).resolve_left pi_ne_zero
  -- Step 2: Difference-quotient inequality `|H s| ≤ Mk * ∫ u in s..P, |H u|` for `s ∈ [ε, P)`
  have hH_le : ∀ s ∈ Ico ε P, |H s| ≤ Mk * ∫ u in s..P, |H u| := by
    intro s hs
    have hAH_cont : ContinuousOn (fun u => abelKern G s u * H u) (Icc s P) :=
      (hA_cont _ ⟨hs.1, hs.2.le⟩).mul
        (hH_cont.mono (Icc_subset_Icc_left hs.1))
    -- Show `|H s| ≤ Mk * ∫ u in s..P, |H u| + η` for every `η > 0`
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousWithinAt_iff.1 (hAH_cont s ⟨le_rfl, hs.2.le⟩) η hη
    let s₂ := min P (s + δ / 2)
    have hs₂_gt : s < s₂ := lt_min hs.2 (by linarith)
    have hs₂_le : s₂ ≤ P := min_le_left _ _
    have hs₂_mem : s₂ ∈ Icc ε P := ⟨hs.1.trans hs₂_gt.le, hs₂_le⟩
    have hdiff_zero : (∫ u in s..s₂, abelKern G s u * H u) =
        ∫ u in s₂..P, (abelKern G s₂ u - abelKern G s u) * H u := by
      have hi1 := (hAH_cont.mono (Icc_subset_Icc_right hs₂_le)).intervalIntegrable_of_Icc
        (μ := volume) hs₂_gt.le
      have hi2 := (hAH_cont.mono (Icc_subset_Icc_left hs₂_gt.le)).intervalIntegrable_of_Icc
        (μ := volume) hs₂_le
      have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      rw [hAbel s ⟨hs.1, hs.2.le⟩] at hsplit
      have hAH2_cont : ContinuousOn (fun u => abelKern G s₂ u * H u) (Icc s₂ P) :=
        (hA_cont _ hs₂_mem).mul
          (hH_cont.mono (Icc_subset_Icc_left hs₂_mem.1))
      have hi2' := hAH2_cont.intervalIntegrable_of_Icc (μ := volume) hs₂_le
      have hsub := intervalIntegral.integral_sub hi2' hi2
      rw [hAbel s₂ hs₂_mem, zero_sub] at hsub
      have hcongr : ∫ u in s₂..P, (abelKern G s₂ u * H u - abelKern G s u * H u) =
          ∫ u in s₂..P, (abelKern G s₂ u - abelKern G s u) * H u :=
        intervalIntegral.integral_congr fun u _ => by ring
      linarith
    have hRHS_bd : |∫ u in s..s₂, abelKern G s u * H u| ≤
        Mk * (s₂ - s) * ∫ u in s..P, |H u| := by
      rw [hdiff_zero]
      refine (intervalIntegral.abs_integral_le_integral_abs (μ := volume) hs₂_le).trans ?_
      have hAH2_cont : ContinuousOn (fun u => abelKern G s₂ u * H u) (Icc s₂ P) :=
        (hA_cont _ hs₂_mem).mul
          (hH_cont.mono (Icc_subset_Icc_left hs₂_mem.1))
      have hsub_cont : ContinuousOn
          (fun u => (abelKern G s₂ u - abelKern G s u) * H u) (Icc s₂ P) :=
        (hAH2_cont.sub (hAH_cont.mono (Icc_subset_Icc_left hs₂_gt.le))).congr fun u _ => by
          dsimp only [Pi.sub_apply]; ring
      have hH_abs_i2 := (hH_cont.abs.mono (Icc_subset_Icc_left hs₂_mem.1)).intervalIntegrable_of_Icc
        (μ := volume) hs₂_le
      have hmon1 := intervalIntegral.integral_mono_on hs₂_le
        (hsub_cont.abs.intervalIntegrable_of_Icc (μ := volume) hs₂_le)
        (hH_abs_i2.const_mul (Mk * (s₂ - s))) fun u hu => by
          rw [abs_mul, abs_sub_comm]
          exact mul_le_mul_of_nonneg_right (hA_lip s s₂ u hs.1 hs₂_gt.le hu.1 hu.2) (abs_nonneg _)
      rw [intervalIntegral.integral_const_mul] at hmon1
      have hH_abs_i1 := (hH_cont.abs.mono (Icc_subset_Icc hs.1 hs₂_le)).intervalIntegrable_of_Icc
        (μ := volume) hs₂_gt.le
      have hle_tot : ∫ u in s₂..P, |H u| ≤ ∫ u in s..P, |H u| := by
        have hsp := intervalIntegral.integral_add_adjacent_intervals hH_abs_i1 hH_abs_i2
        have hnn : 0 ≤ ∫ u in s..s₂, |H u| :=
          intervalIntegral.integral_nonneg hs₂_gt.le fun _ _ => abs_nonneg _
        linarith
      exact hmon1.trans (mul_le_mul_of_nonneg_left hle_tot (by positivity))
    have hLHS_bd : |(∫ u in s..s₂, abelKern G s u * H u) - (s₂ - s) * H s| ≤
        η * (s₂ - s) := by
      have hconst : (s₂ - s) * H s = ∫ _ in s..s₂, H s := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [hconst, ← intervalIntegral.integral_sub
        ((hAH_cont.mono (Icc_subset_Icc_right hs₂_le)).intervalIntegrable_of_Icc
          (μ := volume) hs₂_gt.le)
        (intervalIntegrable_const (μ := volume) (c := H s))]
      refine (intervalIntegral.abs_integral_le_integral_abs (μ := volume) hs₂_gt.le).trans ?_
      have hmon := intervalIntegral.integral_mono_on hs₂_gt.le
        (((hAH_cont.mono (Icc_subset_Icc_right hs₂_le)).sub
          continuousOn_const).abs.intervalIntegrable_of_Icc (μ := volume) hs₂_gt.le)
        (intervalIntegrable_const (μ := volume) (c := η)) fun u hu => by
          have huI : u ∈ Icc s P := ⟨hu.1, hu.2.trans hs₂_le⟩
          have hdist : dist u s < δ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hu.1)]
            linarith [min_le_right P (s + δ / 2), hu.2]
          have hlt := hδ huI hdist
          rw [hA_diag s ⟨hs.1, hs.2.le⟩, one_mul, Real.dist_eq] at hlt
          exact hlt.le
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hmon
      exact hmon
    have hstep : (s₂ - s) * |H s| ≤ (s₂ - s) * ((Mk * ∫ u in s..P, |H u|) + η) := by
      have h1 : (s₂ - s) * |H s| = |(s₂ - s) * H s| := by
        rw [abs_mul, abs_of_pos (sub_pos.2 hs₂_gt)]
      have h2 : |(s₂ - s) * H s| ≤
          |(∫ u in s..s₂, abelKern G s u * H u) - (s₂ - s) * H s| +
            |∫ u in s..s₂, abelKern G s u * H u| := by
        have := abs_add_le ((s₂ - s) * H s - ∫ u in s..s₂, abelKern G s u * H u)
          (∫ u in s..s₂, abelKern G s u * H u)
        rw [sub_add_cancel, abs_sub_comm] at this
        exact this
      have hring : η * (s₂ - s) + Mk * (s₂ - s) * ∫ u in s..P, |H u| =
          (s₂ - s) * ((Mk * ∫ u in s..P, |H u|) + η) := by ring
      linarith
    exact le_of_mul_le_mul_left hstep (sub_pos.2 hs₂_gt)
  -- Step 3: Gronwall on `G(t) = ∫ u in (P - t)..P, |H_clamp u|` over `[0, P - ε]`
  let Hc : ℝ → ℝ := fun u => |H (max ε (min P u))|
  have hHc_cont : Continuous Hc := by
    refine (hH_cont.abs.comp_continuous
      (continuous_const.max (continuous_const.min continuous_id)) fun u => ?_)
    exact ⟨le_max_left _ _, max_le hεP.le (min_le_left _ _)⟩
  have hHc_eq : ∀ u ∈ Icc ε P, Hc u = |H u| := fun u hu => by
    dsimp only [Hc]; rw [min_eq_right hu.2, max_eq_right hu.1]
  let G : ℝ → ℝ := fun t => ∫ u in (P - t)..P, Hc u
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (Hc (P - t)) t := by
    intro t
    have hF : HasDerivAt (fun x => ∫ u in P..x, Hc u) (Hc (P - t)) (P - t) :=
      intervalIntegral.integral_hasDerivAt_right (hHc_cont.intervalIntegrable _ _)
        (hHc_cont.stronglyMeasurableAtFilter _ _) hHc_cont.continuousAt
    have hlin : HasDerivAt (fun r : ℝ => P - r) (-1) t := by
      simpa using (hasDerivAt_id' t).const_sub P
    have hneg := (hF.comp t hlin).neg
    have hfun : G = fun r => -(∫ u in P..(P - r), Hc u) := by
      ext r; dsimp only [G]; rw [intervalIntegral.integral_symm]
    rw [hfun]
    have hval : -(Hc (P - t) * -1) = Hc (P - t) := by ring
    rwa [hval] at hneg
  have hG_zero : ∀ t ∈ Icc (0 : ℝ) (P - ε), G t = 0 := by
    refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := Mk)
      (fun t _ => (hG_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hG_deriv t).hasDerivWithinAt)
      (by simp [G]) ?_
    intro t ht
    have hPt : P - t ∈ Ioc ε P := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hG_nn : 0 ≤ G t :=
      intervalIntegral.integral_nonneg (by linarith [ht.1]) fun _ _ => abs_nonneg _
    rw [Real.norm_of_nonneg (abs_nonneg _), Real.norm_of_nonneg hG_nn]
    rw [min_eq_right hPt.2, max_eq_right hPt.1.le]
    have hcongr : G t = ∫ u in (P - t)..P, |H u| := by
      dsimp only [G]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le (by linarith [ht.1])] at hu
      exact hHc_eq u ⟨hPt.1.le.trans hu.1, hu.2⟩
    rw [hcongr]
    rcases eq_or_lt_of_le hPt.2 with hEq | hLt
    · -- `t = 0`: `H P = 0` by continuity of `H` and `hH_le` as `s → P⁻`
      have hHP : |H P| = 0 := by
        refine le_antisymm ?_ (abs_nonneg _)
        refine le_of_forall_pos_le_add fun η hη => ?_
        obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousWithinAt_iff.1
          (hH_cont.abs P ⟨hεP.le, le_rfl⟩) (η / 2) (half_pos hη)
        let s' := max ε (P - min (δ / 2) (η / (2 * (Mk * Hmax + 1))))
        have hmin_pos : 0 < min (δ / 2) (η / (2 * (Mk * Hmax + 1))) :=
          lt_min (half_pos hδpos) (div_pos hη (by positivity))
        have hs'_lt : s' < P := max_lt hεP (by linarith)
        have hs'_ge : ε ≤ s' := le_max_left _ _
        have hdist : dist s' P < δ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hs'_lt.le)]
          linarith [le_max_right ε (P - min (δ / 2) (η / (2 * (Mk * Hmax + 1)))),
            min_le_left (δ / 2) (η / (2 * (Mk * Hmax + 1)))]
        have h1 := hδ ⟨hs'_ge, hs'_lt.le⟩ hdist
        rw [Real.dist_eq, abs_lt] at h1
        have h2 := hH_le s' ⟨hs'_ge, hs'_lt⟩
        have h3 : ∫ u in s'..P, |H u| ≤ (P - s') * Hmax := by
          have hm := intervalIntegral.integral_mono_on hs'_lt.le
            ((hH_cont.abs.mono (Icc_subset_Icc_left hs'_ge)).intervalIntegrable_of_Icc hs'_lt.le)
            (intervalIntegrable_const (μ := volume) (c := Hmax)) fun u hu => by
              simpa [Real.norm_eq_abs] using hHmax u ⟨hs'_ge.trans hu.1, hu.2⟩
          rwa [intervalIntegral.integral_const, smul_eq_mul] at hm
        have h4 : Mk * ((P - s') * Hmax) ≤ η / 2 := by
          have hPs' : P - s' ≤ η / (2 * (Mk * Hmax + 1)) := by
            linarith [le_max_right ε (P - min (δ / 2) (η / (2 * (Mk * Hmax + 1)))),
              min_le_right (δ / 2) (η / (2 * (Mk * Hmax + 1)))]
          calc Mk * ((P - s') * Hmax) = (Mk * Hmax) * (P - s') := by ring
            _ ≤ (Mk * Hmax) * (η / (2 * (Mk * Hmax + 1))) :=
                mul_le_mul_of_nonneg_left hPs' (by positivity)
            _ ≤ (Mk * Hmax + 1) * (η / (2 * (Mk * Hmax + 1))) :=
                mul_le_mul_of_nonneg_right (by linarith) (div_pos hη (by positivity)).le
            _ = η / 2 := by field_simp [(by positivity : Mk * Hmax + 1 ≠ 0)]
        have h23 : |H s'| ≤ Mk * ((P - s') * Hmax) :=
          h2.trans (mul_le_mul_of_nonneg_left h3 hMk_nn)
        linarith
      rw [hEq, hHP, intervalIntegral.integral_same, mul_zero]
    · exact hH_le (P - t) ⟨hPt.1.le, hLt⟩
  -- Deduce `H s = 0` for all `s ∈ [ε, P]`
  intro s hs
  rcases eq_or_lt_of_le hs.2 with hsEq | hsP
  · rw [hsEq]
    -- At `s = P`, use `H` continuous and `H u = 0` for `u ∈ [ε, P)`
    have hzero_lt : ∀ u ∈ Ico ε P, H u = 0 := fun u hu => by
      have hG0 := hG_zero (P - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hcongr : ∫ v in u..P, |H v| = 0 := by
        have h1 : G (P - u) = ∫ v in u..P, |H v| := by
          dsimp only [G]; rw [sub_sub_cancel]
          refine intervalIntegral.integral_congr fun v hv => ?_
          rw [uIcc_of_le hu.2.le] at hv
          exact hHc_eq v ⟨hu.1.trans hv.1, hv.2⟩
        linarith
      have hle := hH_le u hu
      rw [hcongr, mul_zero] at hle
      exact abs_eq_zero.1 (le_antisymm hle (abs_nonneg _))
    by_contra hne
    have hpos : 0 < |H P| := abs_pos.2 hne
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousWithinAt_iff.1 (hH_cont P ⟨hεP.le, le_rfl⟩)
      (|H P| / 2) (half_pos hpos)
    let u := max ε (P - δ / 2)
    have hu_mem : u ∈ Ico ε P := ⟨le_max_left _ _, max_lt hεP (by linarith)⟩
    have hdist : dist u P < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hu_mem.2.le)]
      linarith [le_max_right ε (P - δ / 2)]
    have h1 := hδ ⟨hu_mem.1, hu_mem.2.le⟩ hdist
    rw [hzero_lt u hu_mem, Real.dist_eq, zero_sub, abs_neg] at h1
    linarith
  · have hG0 := hG_zero (P - s) ⟨by linarith, by linarith [hs.1]⟩
    have hcongr : ∫ v in s..P, |H v| = 0 := by
      have h1 : G (P - s) = ∫ v in s..P, |H v| := by
        dsimp only [G]; rw [sub_sub_cancel]
        refine intervalIntegral.integral_congr fun v hv => ?_
        rw [uIcc_of_le hsP.le] at hv
        exact hHc_eq v ⟨hs.1.trans hv.1, hv.2⟩
      linarith
    have hle := hH_le s ⟨hs.1, hsP⟩
    rw [hcongr, mul_zero] at hle
    exact abs_eq_zero.1 (le_antisymm hle (abs_nonneg _))

/-! ### Kernel facts for the generic theorem -/

/-- `sqrtMix s s α = s`. -/
theorem sqrtMix_self {s : ℝ} (hs : 0 ≤ s) (α : ℝ) : sqrtMix s s α = s := by
  rw [sqrtMix, show s ^ 2 * Real.cos α ^ 2 + s ^ 2 * Real.sin α ^ 2 = s ^ 2 by
    rw [← mul_add, Real.cos_sq_add_sin_sq, mul_one], sqrt_sq hs]

/-- The Abel transform of a kernel equal to `1` on the diagonal is `1` on the diagonal. -/
theorem abelKern_diag_of {G : ℝ → ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s) (hG : G s s = 1) :
    abelKern G s s = 1 := by
  unfold abelKern
  simp only [sqrtMix_self hs, hG, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  field_simp [pi_ne_zero]

/-- The point `(sqrtMix s u α, u)` lies in the closed triangle `ε ≤ p ≤ u ≤ P`. -/
theorem sqrtMix_mem_tri {ε P s u : ℝ} (hε : 0 < ε) (hs : ε ≤ s) (hsu : s ≤ u) (huP : u ≤ P)
    (α : ℝ) : (sqrtMix s u α, u) ∈ {z : ℝ × ℝ | ε ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ P} :=
  ⟨hs.trans (le_sqrtMix (hε.trans_le hs).le hsu), sqrtMix_le (hε.trans_le hs).le hsu, huP⟩

/-- Continuity of the Abel transform in its second variable. -/
theorem abelKern_continuousOn_snd_of {G : ℝ → ℝ → ℝ} {ε P s : ℝ} (hε : 0 < ε)
    (hG_cont : ContinuousOn (fun z : ℝ × ℝ => G z.1 z.2)
      {z : ℝ × ℝ | ε ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ P})
    (hs : s ∈ Icc ε P) : ContinuousOn (fun u => abelKern G s u) (Icc s P) := by
  let cu : ℝ → ℝ := fun u => max s (min P u)
  let F : ℝ → ℝ → ℝ := fun u α => G (max ε (min (sqrtMix s (cu u) α) (cu u))) (cu u)
  have hcu : Continuous cu := continuous_const.max (continuous_const.min continuous_id)
  have hF : Continuous (Function.uncurry F) := by
    have hmap : Continuous fun z : ℝ × ℝ =>
        ((max ε (min (sqrtMix s (cu z.1) z.2) (cu z.1)), cu z.1) : ℝ × ℝ) := by
      refine Continuous.prodMk (continuous_const.max (Continuous.min ?_ (hcu.comp continuous_fst)))
        (hcu.comp continuous_fst)
      unfold sqrtMix
      fun_prop
    refine hG_cont.comp_continuous hmap fun z => ⟨le_max_left _ _, ?_, ?_⟩
    · exact max_le (hs.1.trans (le_max_left _ _)) (min_le_right _ _)
    · exact max_le hs.2 (min_le_left _ _)
  have hcont : Continuous fun u => (2 / π) * ∫ α in (0 : ℝ)..π / 2, F u α :=
    continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hF 0 (π / 2))
  refine hcont.continuousOn.congr fun u hu => ?_
  have hcuu : cu u = u := by simp only [cu]; rw [min_eq_right hu.2, max_eq_right hu.1]
  unfold abelKern
  congr 1
  refine intervalIntegral.integral_congr fun α _ => ?_
  simp only [F, hcuu]
  have h0 : 0 ≤ s := (hε.trans_le hs.1).le
  rw [min_eq_left (sqrtMix_le h0 hu.1), max_eq_right (hs.1.trans (le_sqrtMix h0 hu.1))]

/-- The Abel transform of a kernel whose `p`-variation is controlled by `|p₁² - p₂²|` is
Lipschitz in its first variable. -/
theorem abelKern_lipschitz_of {G : ℝ → ℝ → ℝ} {ε P Mk : ℝ} (hε : 0 < ε)
    (hG_cont : ContinuousOn (fun z : ℝ × ℝ => G z.1 z.2)
      {z : ℝ × ℝ | ε ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ P})
    (h : ∀ s₁ s₂ u : ℝ, ε ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ u → u ≤ P → ∀ α : ℝ,
      |G (sqrtMix s₁ u α) u - G (sqrtMix s₂ u α) u| ≤ Mk * (s₂ - s₁))
    (s₁ s₂ u : ℝ) (h1 : ε ≤ s₁) (h12 : s₁ ≤ s₂) (h2u : s₂ ≤ u) (huP : u ≤ P) :
    |abelKern G s₁ u - abelKern G s₂ u| ≤ Mk * (s₂ - s₁) := by
  have hc : ∀ s, ε ≤ s → s ≤ u → Continuous fun α => G (sqrtMix s u α) u := fun s hs hsu =>
    hG_cont.comp_continuous ((continuous_sqrtMix s u).prodMk continuous_const)
      fun α => sqrtMix_mem_tri hε hs hsu huP α
  have hi : ∀ s, ε ≤ s → s ≤ u →
      IntervalIntegrable (fun α => G (sqrtMix s u α) u) volume 0 (π / 2) := fun s hs hsu =>
    (hc s hs hsu).intervalIntegrable _ _
  unfold abelKern
  rw [← mul_sub,
    ← intervalIntegral.integral_sub (hi s₁ h1 (h12.trans h2u)) (hi s₂ (h1.trans h12) h2u),
    abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / π)]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := π / 2)
    (C := Mk * (s₂ - s₁)) (f := fun α => G (sqrtMix s₁ u α) u - G (sqrtMix s₂ u α) u)
    (fun α _ => by rw [Real.norm_eq_abs]; exact h s₁ s₂ u h1 h12 h2u huP α)
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < π / 2)] at hb
  calc 2 / π * |∫ α in (0 : ℝ)..π / 2, G (sqrtMix s₁ u α) u - G (sqrtMix s₂ u α) u|
      ≤ 2 / π * (Mk * (s₂ - s₁) * (π / 2)) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = Mk * (s₂ - s₁) := by field_simp

/-! ## Section 2: the attenuated kernel `cos (k X B) cosh (X C)`, `X = √(u² - p²)` -/

/-- `sinh t ≤ t cosh t` for `t ≥ 0`. -/
theorem sinh_le_mul_cosh {t : ℝ} (ht : 0 ≤ t) : Real.sinh t ≤ t * Real.cosh t := by
  let h : ℝ → ℝ := fun t => t * Real.cosh t - Real.sinh t
  have hd : ∀ x, HasDerivAt h (x * Real.sinh x) x := fun x => by
    have := ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)
    exact this.congr_deriv (by simp only [id]; ring)
  have hmono : MonotoneOn h (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => by
        rw [interior_Ici] at hx
        rw [(hd x).deriv]
        exact mul_nonneg (le_of_lt hx) (Real.sinh_nonneg_iff.2 (le_of_lt hx))
  have := hmono (mem_Ici.2 le_rfl) ht ht
  simp only [h, zero_mul, Real.sinh_zero, sub_zero] at this
  linarith

/-- `cosh x - cosh y ≤ cosh M · (x² - y²)` for `0 ≤ y ≤ x ≤ M`. -/
theorem cosh_sub_cosh_le_of_le {x y M : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hxM : x ≤ M) :
    Real.cosh x - Real.cosh y ≤ Real.cosh M * (x ^ 2 - y ^ 2) := by
  rcases eq_or_lt_of_le hyx with rfl | hlt
  · simp
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope Real.cosh Real.sinh hlt
    Real.continuous_cosh.continuousOn fun t _ => Real.hasDerivAt_cosh t
  have hξ0 : 0 ≤ ξ := hy.trans hξ.1.le
  have hxy : 0 < x - y := sub_pos.2 hlt
  have heq : Real.cosh x - Real.cosh y = Real.sinh ξ * (x - y) := by
    rw [hξeq]; field_simp
  have h1 : Real.sinh ξ ≤ ξ * Real.cosh ξ := sinh_le_mul_cosh hξ0
  have h2 : Real.cosh ξ ≤ Real.cosh M := by
    rw [Real.cosh_le_cosh, abs_of_nonneg hξ0, abs_of_nonneg (hξ0.trans (hξ.2.le.trans hxM))]
    exact hξ.2.le.trans hxM
  have h3 : ξ * Real.cosh ξ ≤ (x + y) * Real.cosh M :=
    mul_le_mul (by linarith [hξ.2]) h2 (Real.cosh_pos ξ).le (by linarith)
  rw [heq, show x ^ 2 - y ^ 2 = (x + y) * (x - y) by ring]
  nlinarith

/-- `|cosh x - cosh y| ≤ cosh M · |x² - y²|` for `|x|, |y| ≤ M`: the `cosh` analogue of
`abs_cos_sub_cos_le_half_sq`, which removes the square root `√(u² - p²)`. -/
theorem abs_cosh_sub_cosh_le {x y M : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |Real.cosh x - Real.cosh y| ≤ Real.cosh M * |x ^ 2 - y ^ 2| := by
  rw [← Real.cosh_abs x, ← Real.cosh_abs y, ← sq_abs x, ← sq_abs y]
  rcases le_total |y| |x| with h | h
  · have := cosh_sub_cosh_le_of_le (abs_nonneg y) h hx
    have hc : Real.cosh |y| ≤ Real.cosh |x| := by
      rw [Real.cosh_le_cosh, abs_abs, abs_abs]; exact h
    have hs : |y| ^ 2 ≤ |x| ^ 2 := pow_le_pow_left₀ (abs_nonneg y) h 2
    rw [abs_of_nonneg (sub_nonneg.2 hc), abs_of_nonneg (sub_nonneg.2 hs)]; exact this
  · have := cosh_sub_cosh_le_of_le (abs_nonneg x) h hy
    have hc : Real.cosh |x| ≤ Real.cosh |y| := by
      rw [Real.cosh_le_cosh, abs_abs, abs_abs]; exact h
    have hs : |x| ^ 2 ≤ |y| ^ 2 := pow_le_pow_left₀ (abs_nonneg x) h 2
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hc), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 hs)]; exact this

/-- The squared phase `(√(u² - p²) B)²` is Lipschitz in `p`. -/
theorem abs_sq_sqrt_mul_sub_le {p₁ p₂ u P B₁ B₂ CB LB : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (h1 : p₁ ≤ u) (h2 : p₂ ≤ u) (hu : u ≤ P) (hB₁ : |B₁| ≤ CB) (hB₂ : |B₂| ≤ CB)
    (hL : |B₁ - B₂| ≤ LB * |p₁ - p₂|) :
    |(√(u ^ 2 - p₁ ^ 2) * B₁) ^ 2 - (√(u ^ 2 - p₂ ^ 2) * B₂) ^ 2| ≤
      (2 * P * CB ^ 2 + 2 * P ^ 2 * CB * LB) * |p₁ - p₂| := by
  have hX₁ : 0 ≤ u ^ 2 - p₁ ^ 2 := by nlinarith
  have hX₂ : 0 ≤ u ^ 2 - p₂ ^ 2 := by nlinarith
  rw [mul_pow, mul_pow, sq_sqrt hX₁, sq_sqrt hX₂]
  have hCB : 0 ≤ CB := (abs_nonneg _).trans hB₁
  have hP : 0 ≤ P := hp₁.trans (h1.trans hu)
  have hLB : 0 ≤ LB * |p₁ - p₂| := (abs_nonneg _).trans hL
  have hsplit : (u ^ 2 - p₁ ^ 2) * B₁ ^ 2 - (u ^ 2 - p₂ ^ 2) * B₂ ^ 2 =
      (p₂ - p₁) * (p₂ + p₁) * B₁ ^ 2 + (u ^ 2 - p₂ ^ 2) * ((B₁ - B₂) * (B₁ + B₂)) := by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hX₂, abs_sub_comm p₂ p₁,
    abs_of_nonneg (by positivity : 0 ≤ p₂ + p₁), abs_of_nonneg (sq_nonneg B₁)]
  have hB1sq : B₁ ^ 2 ≤ CB ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hB₁ 2
  have hsum : |B₁ + B₂| ≤ 2 * CB := (abs_add_le _ _).trans (by linarith)
  have hX₂P : u ^ 2 - p₂ ^ 2 ≤ P ^ 2 := by nlinarith
  have hpp : p₂ + p₁ ≤ 2 * P := by linarith
  have t1 : |p₁ - p₂| * (p₂ + p₁) * B₁ ^ 2 ≤ |p₁ - p₂| * (2 * P) * CB ^ 2 := by
    have := mul_le_mul hpp hB1sq (sq_nonneg _) (by positivity)
    nlinarith [abs_nonneg (p₁ - p₂)]
  have t2 : (u ^ 2 - p₂ ^ 2) * (|B₁ - B₂| * |B₁ + B₂|) ≤
      P ^ 2 * ((LB * |p₁ - p₂|) * (2 * CB)) := by
    have h3 : |B₁ - B₂| * |B₁ + B₂| ≤ (LB * |p₁ - p₂|) * (2 * CB) :=
      mul_le_mul hL hsum (abs_nonneg _) hLB
    exact mul_le_mul hX₂P h3 (by positivity) (sq_nonneg _)
  nlinarith [abs_nonneg (p₁ - p₂)]

/-- The attenuated kernel. -/
def attKern (k : ℕ) (B C : ℝ → ℝ → ℝ) (p u : ℝ) : ℝ :=
  Real.cos ((k : ℝ) * √(u ^ 2 - p ^ 2) * B p u) * Real.cosh (√(u ^ 2 - p ^ 2) * C p u)

/-- The attenuated kernel is `1` on the diagonal. -/
theorem attKern_diag (k : ℕ) (B C : ℝ → ℝ → ℝ) (p : ℝ) : attKern k B C p p = 1 := by
  simp [attKern]

/-- The attenuated kernel varies in `p` by at most a constant times `|p₁² - p₂²|`. -/
theorem attKern_lipschitz {k : ℕ} {B C : ℝ → ℝ → ℝ} {ε P CB LB CC LC : ℝ} (hε : 0 < ε)
    (hB_bd : ∀ p u, ε ≤ p → p ≤ u → u ≤ P → |B p u| ≤ CB)
    (hC_bd : ∀ p u, ε ≤ p → p ≤ u → u ≤ P → |C p u| ≤ CC)
    (hB_lip : ∀ p₁ p₂ u, ε ≤ p₁ → ε ≤ p₂ → p₁ ≤ u → p₂ ≤ u → u ≤ P →
      |B p₁ u - B p₂ u| ≤ LB * |p₁ - p₂|)
    (hC_lip : ∀ p₁ p₂ u, ε ≤ p₁ → ε ≤ p₂ → p₁ ≤ u → p₂ ≤ u → u ≤ P →
      |C p₁ u - C p₂ u| ≤ LC * |p₁ - p₂|)
    {p₁ p₂ u : ℝ} (h1 : ε ≤ p₁) (h2 : ε ≤ p₂) (h1u : p₁ ≤ u) (h2u : p₂ ≤ u) (huP : u ≤ P) :
    |attKern k B C p₁ u - attKern k B C p₂ u| ≤
      Real.cosh (P * CC) * ((k : ℝ) ^ 2 * (2 * P * CB ^ 2 + 2 * P ^ 2 * CB * LB) +
        (2 * P * CC ^ 2 + 2 * P ^ 2 * CC * LC)) * |p₁ - p₂| := by
  have hp₁ : 0 ≤ p₁ := hε.le.trans h1
  have hp₂ : 0 ≤ p₂ := hε.le.trans h2
  set X₁ := √(u ^ 2 - p₁ ^ 2)
  set X₂ := √(u ^ 2 - p₂ ^ 2)
  have hX₁ : X₁ ≤ P := by
    refine (sqrt_le_sqrt (by nlinarith : u ^ 2 - p₁ ^ 2 ≤ P ^ 2)).trans ?_
    rw [sqrt_sq (hp₁.trans (h1u.trans huP))]
  have hX₂ : X₂ ≤ P := by
    refine (sqrt_le_sqrt (by nlinarith : u ^ 2 - p₂ ^ 2 ≤ P ^ 2)).trans ?_
    rw [sqrt_sq (hp₂.trans (h2u.trans huP))]
  have hb₁ : |X₁ * C p₁ u| ≤ P * CC := by
    rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul hX₁ (hC_bd p₁ u h1 h1u huP) (abs_nonneg _) (hp₁.trans (h1u.trans huP))
  have hb₂ : |X₂ * C p₂ u| ≤ P * CC := by
    rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul hX₂ (hC_bd p₂ u h2 h2u huP) (abs_nonneg _) (hp₂.trans (h2u.trans huP))
  have hcos := abs_cos_sub_cos_le_half_sq ((k : ℝ) * X₁ * B p₁ u) ((k : ℝ) * X₂ * B p₂ u)
  have hcosh := abs_cosh_sub_cosh_le hb₁ hb₂
  have hA := abs_sq_sqrt_mul_sub_le (P := P) hp₁ hp₂ h1u h2u huP (hB_bd p₁ u h1 h1u huP)
    (hB_bd p₂ u h2 h2u huP) (hB_lip p₁ p₂ u h1 h2 h1u h2u huP)
  have hC := abs_sq_sqrt_mul_sub_le (P := P) hp₁ hp₂ h1u h2u huP (hC_bd p₁ u h1 h1u huP)
    (hC_bd p₂ u h2 h2u huP) (hC_lip p₁ p₂ u h1 h2 h1u h2u huP)
  have hk : ((k : ℝ) * X₁ * B p₁ u) ^ 2 - ((k : ℝ) * X₂ * B p₂ u) ^ 2 =
      (k : ℝ) ^ 2 * ((X₁ * B p₁ u) ^ 2 - (X₂ * B p₂ u) ^ 2) := by ring
  rw [hk, abs_mul ((k : ℝ) ^ 2), abs_of_nonneg (sq_nonneg (k : ℝ))] at hcos
  have hcM : 1 ≤ Real.cosh (P * CC) := Real.one_le_cosh _
  have hch₁ : Real.cosh (X₁ * C p₁ u) ≤ Real.cosh (P * CC) := by
    rw [Real.cosh_le_cosh]; exact hb₁.trans (le_abs_self _)
  unfold attKern
  have hsplit : Real.cos ((k : ℝ) * X₁ * B p₁ u) * Real.cosh (X₁ * C p₁ u) -
      Real.cos ((k : ℝ) * X₂ * B p₂ u) * Real.cosh (X₂ * C p₂ u) =
      (Real.cos ((k : ℝ) * X₁ * B p₁ u) - Real.cos ((k : ℝ) * X₂ * B p₂ u)) *
        Real.cosh (X₁ * C p₁ u) +
      Real.cos ((k : ℝ) * X₂ * B p₂ u) * (Real.cosh (X₁ * C p₁ u) - Real.cosh (X₂ * C p₂ u)) := by
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (Real.cosh_pos _)]
  have e1 : |Real.cos ((k : ℝ) * X₁ * B p₁ u) - Real.cos ((k : ℝ) * X₂ * B p₂ u)| *
      Real.cosh (X₁ * C p₁ u) ≤
      ((k : ℝ) ^ 2 * ((2 * P * CB ^ 2 + 2 * P ^ 2 * CB * LB) * |p₁ - p₂|)) *
        Real.cosh (P * CC) := by
    have hAnn : 0 ≤ (2 * P * CB ^ 2 + 2 * P ^ 2 * CB * LB) * |p₁ - p₂| :=
      (abs_nonneg _).trans hA
    refine mul_le_mul ?_ hch₁ (Real.cosh_pos _).le (mul_nonneg (sq_nonneg _) hAnn)
    refine hcos.trans ?_
    have := mul_le_mul_of_nonneg_left hA (sq_nonneg (k : ℝ))
    nlinarith [abs_nonneg ((X₁ * B p₁ u) ^ 2 - (X₂ * B p₂ u) ^ 2), sq_nonneg (k : ℝ)]
  have e2 : |Real.cos ((k : ℝ) * X₂ * B p₂ u)| *
      |Real.cosh (X₁ * C p₁ u) - Real.cosh (X₂ * C p₂ u)| ≤
      Real.cosh (P * CC) * ((2 * P * CC ^ 2 + 2 * P ^ 2 * CC * LC) * |p₁ - p₂|) := by
    have hc1 := Real.abs_cos_le_one ((k : ℝ) * X₂ * B p₂ u)
    have hr := hcosh.trans (mul_le_mul_of_nonneg_left hC (Real.cosh_pos _).le)
    calc _ ≤ 1 * |Real.cosh (X₁ * C p₁ u) - Real.cosh (X₂ * C p₂ u)| :=
          mul_le_mul_of_nonneg_right hc1 (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hr
  have hfin : ((k : ℝ) ^ 2 * ((2 * P * CB ^ 2 + 2 * P ^ 2 * CB * LB) * |p₁ - p₂|)) *
        Real.cosh (P * CC) +
      Real.cosh (P * CC) * ((2 * P * CC ^ 2 + 2 * P ^ 2 * CC * LC) * |p₁ - p₂|) =
      Real.cosh (P * CC) * ((k : ℝ) ^ 2 * (2 * P * CB ^ 2 + 2 * P ^ 2 * CB * LB) +
        (2 * P * CC ^ 2 + 2 * P ^ 2 * CC * LC)) * |p₁ - p₂| := by ring
  linarith

/-- Continuity of the attenuated kernel on the triangle `ε ≤ p ≤ u ≤ P`. -/
theorem attKern_continuousOn {k : ℕ} {B C : ℝ → ℝ → ℝ} {ε P : ℝ}
    (hB : ContinuousOn (fun z : ℝ × ℝ => B z.1 z.2) {z : ℝ × ℝ | ε ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ P})
    (hC : ContinuousOn (fun z : ℝ × ℝ => C z.1 z.2) {z : ℝ × ℝ | ε ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ P}) :
    ContinuousOn (fun z : ℝ × ℝ => attKern k B C z.1 z.2)
      {z : ℝ × ℝ | ε ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ P} := by
  have hX : Continuous fun z : ℝ × ℝ => √(z.2 ^ 2 - z.1 ^ 2) := by fun_prop
  unfold attKern
  exact (Real.continuous_cos.comp_continuousOn
      ((continuous_const.mul hX).continuousOn.mul hB)).mul
    (Real.continuous_cosh.comp_continuousOn (hX.continuousOn.mul hC))

/-- A uniform bound for the attenuated kernel on the triangle. -/
theorem abs_attKern_le {k : ℕ} {B C : ℝ → ℝ → ℝ} {ε P CC : ℝ} (hε : 0 < ε)
    (hC_bd : ∀ p u, ε ≤ p → p ≤ u → u ≤ P → |C p u| ≤ CC)
    {p u : ℝ} (hp : ε ≤ p) (hpu : p ≤ u) (huP : u ≤ P) :
    |attKern k B C p u| ≤ Real.cosh (P * CC) := by
  have hp0 : 0 ≤ p := hε.le.trans hp
  have hX : √(u ^ 2 - p ^ 2) ≤ P := by
    refine (sqrt_le_sqrt (by nlinarith : u ^ 2 - p ^ 2 ≤ P ^ 2)).trans ?_
    rw [sqrt_sq (hp0.trans (hpu.trans huP))]
  have hb : |√(u ^ 2 - p ^ 2) * C p u| ≤ P * CC := by
    rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul hX (hC_bd p u hp hpu huP) (abs_nonneg _) (hp0.trans (hpu.trans huP))
  unfold attKern
  rw [abs_mul, abs_of_pos (Real.cosh_pos _)]
  have hc : Real.cosh (√(u ^ 2 - p ^ 2) * C p u) ≤ Real.cosh (P * CC) := by
    rw [Real.cosh_le_cosh]; exact hb.trans (le_abs_self _)
  calc _ ≤ 1 * Real.cosh (P * CC) :=
        mul_le_mul (Real.abs_cos_le_one _) hc (Real.cosh_pos _).le zero_le_one
    _ = _ := one_mul _

/-- **Abel–Volterra–Gronwall uniqueness for the attenuated kernel.** -/
theorem volterra_attKern_eq_zero {k : ℕ} {B C : ℝ → ℝ → ℝ} {H : ℝ → ℝ}
    {ε P CB LB CC LC : ℝ} (hε : 0 < ε) (hεP : ε < P)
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
      |C p₁ u - C p₂ u| ≤ LC * |p₁ - p₂|)
    (hH_cont : ContinuousOn H (Icc ε P))
    (hH_zero : ∀ p ∈ Ico ε P,
      ∫ u in Ioo p P, (attKern k B C p u / √(u ^ 2 - p ^ 2)) * H u = 0) :
    ∀ s ∈ Icc ε P, H s = 0 := by
  have hG := attKern_continuousOn (k := k) hB_cont hC_cont
  have hP : 0 ≤ P := (hε.trans hεP).le
  set Mk := Real.cosh (P * CC) * ((k : ℝ) ^ 2 * (2 * P * CB ^ 2 + 2 * P ^ 2 * CB * LB) +
    (2 * P * CC ^ 2 + 2 * P ^ 2 * CC * LC)) with hMk
  have hMk_nn : 0 ≤ Mk := mul_nonneg (Real.cosh_pos _).le (by positivity)
  refine volterra_abel_gen_eq_zero (G := attKern k B C) (Kmax := Real.cosh (P * CC)) (Mk := Mk)
    hε hεP (Real.cosh_pos _).le hMk_nn hG
    (fun p u hp hpu huP => abs_attKern_le hε hC_bd hp hpu huP) ?_
    (fun s hs => abelKern_continuousOn_snd_of hε hG hs)
    (fun s hs => abelKern_diag_of (hε.le.trans hs.1) (attKern_diag k B C s)) hH_cont hH_zero
  refine abelKern_lipschitz_of hε hG fun s₁ s₂ u h1 h12 h2u huP α => ?_
  have hs₁ : 0 < s₁ := hε.trans_le h1
  have hs₂ : 0 < s₂ := hs₁.trans_le h12
  have hm₁ := sqrtMix_mem_tri (α := α) hε h1 (h12.trans h2u) huP
  have hm₂ := sqrtMix_mem_tri (α := α) hε (h1.trans h12) h2u huP
  refine (attKern_lipschitz hε hB_bd hC_bd hB_lip hC_lip hm₁.1 hm₂.1 hm₁.2.1 hm₂.2.1
    huP).trans ?_
  refine (mul_le_mul_of_nonneg_left (abs_sqrtMix_sub_le hs₁ hs₂ (h12.trans h2u) h2u)
    hMk_nn).trans ?_
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h12)]

/-! ## Section 3: the optical-depth kernel `C` and the phase kernel `B` -/

/-- Cosine average `∫₀^{π/2} φ(√(p² cos²β + u² sin²β)) cos β dβ`. -/
def cosAvg (φ : ℝ → ℝ) (p u : ℝ) : ℝ :=
  ∫ β in (0 : ℝ)..π / 2, φ (sqrtMix p u β) * Real.cos β

/-- The optical-depth factor: `∫_p^u h(w) / √(w² - p²) dw = √(u² - p²) * depthKern h p u`. -/
def depthKern (h : ℝ → ℝ) (p u : ℝ) : ℝ := cosAvg (fun w => h w / w) p u

/-- `sqrtMix p u β` stays in `[ε, P]`. -/
theorem sqrtMix_mem_Icc {ε P p u : ℝ} (hε : 0 < ε) (hp : ε ≤ p) (hpu : p ≤ u) (huP : u ≤ P)
    (β : ℝ) : sqrtMix p u β ∈ Icc ε P :=
  ⟨hp.trans (le_sqrtMix (hε.le.trans hp) hpu), (sqrtMix_le (hε.le.trans hp) hpu).trans huP⟩

/-- Joint continuity of `sqrtMix`. -/
theorem continuous_sqrtMix_uncurry :
    Continuous fun z : (ℝ × ℝ) × ℝ => sqrtMix z.1.1 z.1.2 z.2 := by
  unfold sqrtMix; fun_prop

/-- Continuity of the cosine average on the triangle. -/
theorem cosAvg_continuousOn {φ : ℝ → ℝ} {ε P : ℝ} (hε : 0 < ε) (hφ : ContinuousOn φ (Icc ε P)) :
    ContinuousOn (fun z : ℝ × ℝ => cosAvg φ z.1 z.2)
      {z : ℝ × ℝ | ε ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ P} := by
  rcases lt_or_ge P ε with hPε | hεP
  · intro z hz; exact absurd (hz.1.trans (hz.2.1.trans hz.2.2)) (not_le.2 hPε)
  let cl : ℝ → ℝ := fun w => max ε (min P w)
  have hcl : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  have hφc : Continuous (φ ∘ cl) :=
    hφ.comp_continuous hcl fun w => ⟨le_max_left _ _, max_le hεP (min_le_left _ _)⟩
  let F : ℝ × ℝ → ℝ → ℝ := fun z β => (φ ∘ cl) (sqrtMix z.1 z.2 β) * Real.cos β
  have hF : Continuous (Function.uncurry F) :=
    (hφc.comp continuous_sqrtMix_uncurry).mul (Real.continuous_cos.comp continuous_snd)
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hF 0
    (π / 2)).continuousOn.congr fun z hz => ?_
  unfold cosAvg
  refine intervalIntegral.integral_congr fun β _ => ?_
  have hm := sqrtMix_mem_Icc (β := β) hε hz.1 hz.2.1 hz.2.2
  simp only [F, Function.comp_apply, cl, min_eq_right hm.2, max_eq_right hm.1]

/-- A uniform bound for the cosine average. -/
theorem abs_cosAvg_le {φ : ℝ → ℝ} {ε P Mφ p u : ℝ} (hε : 0 < ε)
    (hφ : ∀ w ∈ Icc ε P, |φ w| ≤ Mφ) (hp : ε ≤ p) (hpu : p ≤ u) (huP : u ≤ P) :
    |cosAvg φ p u| ≤ π / 2 * Mφ := by
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := π / 2) (C := Mφ)
    (f := fun β => φ (sqrtMix p u β) * Real.cos β) fun β _ => by
      rw [Real.norm_eq_abs, abs_mul]
      calc _ ≤ Mφ * 1 := mul_le_mul (hφ _ (sqrtMix_mem_Icc hε hp hpu huP β))
            (Real.abs_cos_le_one _) (abs_nonneg _) ((abs_nonneg _).trans (hφ ε ⟨le_rfl,
              hp.trans (hpu.trans huP)⟩))
        _ = Mφ := mul_one _
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < π / 2)] at hb
  unfold cosAvg; linarith

/-- The cosine average is Lipschitz in `p` when its integrand is. -/
theorem abs_cosAvg_sub_le {φ : ℝ → ℝ} {ε P Lφ p₁ p₂ u : ℝ} (hε : 0 < ε)
    (hφc : ContinuousOn φ (Icc ε P))
    (hφL : ∀ w₁ ∈ Icc ε P, ∀ w₂ ∈ Icc ε P, |φ w₁ - φ w₂| ≤ Lφ * |w₁ - w₂|) (hLφ : 0 ≤ Lφ)
    (h1 : ε ≤ p₁) (h2 : ε ≤ p₂) (h1u : p₁ ≤ u) (h2u : p₂ ≤ u) (huP : u ≤ P) :
    |cosAvg φ p₁ u - cosAvg φ p₂ u| ≤ π / 2 * Lφ * |p₁ - p₂| := by
  have hi : ∀ p, ε ≤ p → p ≤ u →
      IntervalIntegrable (fun β => φ (sqrtMix p u β) * Real.cos β) volume 0 (π / 2) :=
    fun p hp hpu => ((hφc.comp_continuous (continuous_sqrtMix p u)
      fun β => sqrtMix_mem_Icc hε hp hpu huP β).mul Real.continuous_cos).intervalIntegrable _ _
  unfold cosAvg
  rw [← intervalIntegral.integral_sub (hi p₁ h1 h1u) (hi p₂ h2 h2u)]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := π / 2)
    (C := Lφ * |p₁ - p₂|)
    (f := fun β => φ (sqrtMix p₁ u β) * Real.cos β - φ (sqrtMix p₂ u β) * Real.cos β)
    fun β _ => by
      rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
      have hw := hφL _ (sqrtMix_mem_Icc hε h1 h1u huP β) _ (sqrtMix_mem_Icc hε h2 h2u huP β)
      have hs := abs_sqrtMix_sub_le (θ := β) (hε.trans_le h1) (hε.trans_le h2) h1u h2u
      calc _ ≤ (Lφ * |p₁ - p₂|) * 1 :=
            mul_le_mul (hw.trans (mul_le_mul_of_nonneg_left hs hLφ)) (Real.abs_cos_le_one _)
              (abs_nonneg _) (by positivity)
        _ = _ := mul_one _
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < π / 2)] at hb
  linarith

/-- Exact substitution `w = √(p² cos²β + u² sin²β)`. -/
theorem integral_div_sqrt_eq_depthKern {h : ℝ → ℝ} {p u : ℝ} (hp0 : 0 < p) (hpu : p < u) :
    ∫ w in p..u, h w / √(w ^ 2 - p ^ 2) = √(u ^ 2 - p ^ 2) * depthKern h p u := by
  have hu0 : 0 < u := hp0.trans hpu
  have hdiff : 0 < u ^ 2 - p ^ 2 := by nlinarith
  let w : ℝ → ℝ := fun β => sqrtMix p u β
  let w' : ℝ → ℝ := fun β => (u ^ 2 - p ^ 2) * Real.sin β * Real.cos β / w β
  have hw_cont : ContinuousOn w (uIcc 0 (π / 2)) := (continuous_sqrtMix p u).continuousOn
  have hw_in : ∀ β : ℝ, w β ∈ Icc p u := fun β =>
    ⟨le_sqrtMix hp0.le hpu.le, sqrtMix_le hp0.le hpu.le⟩
  have hw_pos : ∀ β : ℝ, 0 < w β := fun β => hp0.trans_le (hw_in β).1
  have hw_deriv : ∀ β ∈ Ioo (0 : ℝ) (π / 2), HasDerivAt w (w' β) β := by
    intro β _
    have hsq_pos : 0 < p ^ 2 * Real.cos β ^ 2 + u ^ 2 * Real.sin β ^ 2 := by
      have h1 : 0 < w β ^ 2 := sq_pos_of_pos (hw_pos β)
      rwa [show w β ^ 2 = _ from sqrtMix_sq] at h1
    have hd1 : HasDerivAt (fun t => p ^ 2 * Real.cos t ^ 2 + u ^ 2 * Real.sin t ^ 2)
        (2 * (u ^ 2 - p ^ 2) * Real.sin β * Real.cos β) β := by
      have hc := ((Real.hasDerivAt_cos β).pow 2).const_mul (p ^ 2)
      have hs := ((Real.hasDerivAt_sin β).pow 2).const_mul (u ^ 2)
      convert hc.add hs using 1; ring
    have hsqd := hd1.sqrt hsq_pos.ne'
    have hval : 2 * (u ^ 2 - p ^ 2) * Real.sin β * Real.cos β /
        (2 * √(p ^ 2 * Real.cos β ^ 2 + u ^ 2 * Real.sin β ^ 2)) = w' β := by
      dsimp [w', w, sqrtMix]; field_simp [(sqrt_pos.2 hsq_pos).ne']
    rwa [hval] at hsqd
  have hw'_nn : ∀ β ∈ Ioo (0 : ℝ) (π / 2), 0 ≤ w' β := by
    intro β hβ
    have hs : 0 ≤ Real.sin β := (Real.sin_pos_of_pos_of_lt_pi hβ.1 (by linarith [hβ.2, pi_pos])).le
    have hc : 0 ≤ Real.cos β :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, pi_pos], hβ.2⟩).le
    exact div_nonneg (by positivity) (hw_pos β).le
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := w) (f' := w') (g := fun x => h x / √(x ^ 2 - p ^ 2))
    (a := 0) (b := π / 2) hw_cont
    (by rw [min_eq_left (by positivity), max_eq_right (by positivity)]; exact hw_deriv)
    (by rw [min_eq_left (by positivity), max_eq_right (by positivity)]; exact hw'_nn)
  have hw0 : w 0 = p := by
    simp [w, sqrtMix, Real.cos_zero, Real.sin_zero, sqrt_sq hp0.le]
  have hwpi : w (π / 2) = u := by
    simp [w, sqrtMix, Real.cos_pi_div_two, Real.sin_pi_div_two, sqrt_sq hu0.le]
  rw [hw0, hwpi] at hsub
  rw [← hsub, depthKern, cosAvg, ← intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_of_le (by positivity),
    intervalIntegral.integral_of_le (by positivity),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun β hβ => ?_
  have hsin_pos : 0 < Real.sin β :=
    Real.sin_pos_of_pos_of_lt_pi hβ.1 (by linarith [hβ.2, pi_pos])
  have hsq_eq : w β ^ 2 - p ^ 2 = (u ^ 2 - p ^ 2) * Real.sin β ^ 2 := by
    have h1 := sqrtMix_sq (a := p) (b := u) (θ := β)
    have hsc := Real.sin_sq_add_cos_sq β
    dsimp only [w]
    nlinarith
  have hrt_eq : √(w β ^ 2 - p ^ 2) = √(u ^ 2 - p ^ 2) * Real.sin β := by
    rw [hsq_eq, sqrt_mul hdiff.le, sqrt_sq hsin_pos.le]
  have hwne : sqrtMix p u β ≠ 0 := (hw_pos β).ne'
  simp only [Function.comp_apply, w', w, hrt_eq]
  have hrt_diff : 0 < √(u ^ 2 - p ^ 2) := sqrt_pos.2 hdiff
  have hsq_rt : u ^ 2 - p ^ 2 = √(u ^ 2 - p ^ 2) ^ 2 := (sq_sqrt hdiff.le).symm
  rw [hsq_rt]
  field_simp [hwne, hsin_pos.ne', hrt_diff.ne']
  rw [sqrt_sq hrt_diff.le]

/-- `|f₁ g₁ - f₂ g₂| ≤ Mg |f₁ - f₂| + Mf |g₁ - g₂|`. -/
theorem abs_mul_sub_mul_le {f₁ f₂ g₁ g₂ Mf Mg : ℝ} (hf₁ : |f₁| ≤ Mf) (hg₂ : |g₂| ≤ Mg) :
    |f₁ * g₁ - f₂ * g₂| ≤ Mf * |g₁ - g₂| + Mg * |f₁ - f₂| := by
  have : f₁ * g₁ - f₂ * g₂ = f₁ * (g₁ - g₂) + (f₁ - f₂) * g₂ := by ring
  rw [this]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := mul_le_mul_of_nonneg_right hf₁ (abs_nonneg (g₁ - g₂))
  have h2 := mul_le_mul_of_nonneg_left hg₂ (abs_nonneg (f₁ - f₂))
  linarith

/-- **Volterra uniqueness for the medium's kernels**: the phase factor `betaKern q` (D6) and the
optical-depth factor `depthKern (g w² / q)`, with `g` the attenuation read in the `w = ρ(r)`
variable. -/
theorem volterra_medium_eq_zero {k : ℕ} {q g H : ℝ → ℝ} {ε P Lq Lg : ℝ} (hε : 0 < ε) (hεP : ε < P)
    (hLq : 0 ≤ Lq) (hq_cont : ContinuousOn q (Icc ε P)) (hq_pos : ∀ w ∈ Icc ε P, 0 < q w)
    (hq_lip : ∀ w₁ ∈ Icc ε P, ∀ w₂ ∈ Icc ε P, |q w₁ - q w₂| ≤ Lq * |w₁ - w₂|)
    (hLg : 0 ≤ Lg) (hg_cont : ContinuousOn g (Icc ε P))
    (hg_lip : ∀ w₁ ∈ Icc ε P, ∀ w₂ ∈ Icc ε P, |g w₁ - g w₂| ≤ Lg * |w₁ - w₂|)
    (hH_cont : ContinuousOn H (Icc ε P))
    (hH_zero : ∀ p ∈ Ico ε P, ∫ u in Ioo p P,
      (attKern k (betaKern q) (depthKern fun w => g w * w ^ 2 / q w) p u / √(u ^ 2 - p ^ 2)) *
        H u = 0) :
    ∀ s ∈ Icc ε P, H s = 0 := by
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
  refine volterra_attKern_eq_zero (CB := CB) (LB := LB) (CC := π / 2 * (Mg * P * (1 / qmin)))
    (LC := π / 2 * Lφ) hε hεP hCB hLB (by positivity) (by positivity) hB_cont
    (cosAvg_continuousOn hε hφ_cont)
    (fun p u hp hpu huP => hB_bd p ⟨hp, hpu.trans huP⟩ u ⟨hp.trans hpu, huP⟩ hpu)
    (fun p u hp hpu huP => abs_cosAvg_le hε hφ_bd hp hpu huP)
    (fun p₁ p₂ u h1 h2 h1u h2u huP => hB_lip p₁ ⟨h1, h1u.trans huP⟩ p₂ ⟨h2, h2u.trans huP⟩ u
      ⟨h1.trans h1u, huP⟩ h1u h2u)
    (fun p₁ p₂ u h1 h2 h1u h2u huP => abs_cosAvg_sub_le hε hφ_cont hφ_lip hLφ h1 h2 h1u h2u huP)
    hH_cont hH_zero

/-! ## Section 4: from the radial equation to the Volterra equation in `u = ρ(r)` -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The radial mode equation with weight `cosh L(r)`, rewritten in `u = ρ(r)` as an Abel
equation with the attenuated kernel. -/
theorem plane_mode_att_volterra_eq_zero {n ρ' ρinv mode a : ℝ → ℝ} {R p : ℝ}
    (hR : 0 < R) (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hρinv_left : ∀ r ∈ Icc 0 R, ρinv (rho n r) = r)
    (hp : p ∈ Ioo 0 (rho n R)) (k : ℕ)
    (hq_cont : ContinuousOn (fun w => ρinv w * ρ' (ρinv w)) (Icc p (rho n R)))
    (hq_pos : ∀ w ∈ Icc p (rho n R), 0 < ρinv w * ρ' (ρinv w))
    (hradial_zero : ∫ r in Ioo (turn n R p) R,
      (Real.cos ((k : ℝ) * (∫ s in (turn n R p)..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2)))) *
        Real.cosh (∫ s in (turn n R p)..r, a s * rhoE n R s ^ 2 / (s * √(rhoE n R s ^ 2 - p ^ 2))) *
        (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2))) * mode r = 0) :
    let q : ℝ → ℝ := fun w => ρinv w * ρ' (ρinv w)
    let H : ℝ → ℝ := fun u => (n (ρinv u) ^ 2 * ρinv u / ρ' (ρinv u)) * mode (ρinv u)
    ∫ u in Ioo p (rho n R),
      (attKern k (betaKern q) (depthKern fun w => a (ρinv w) * w ^ 2 / q w) p u /
        √(u ^ 2 - p ^ 2)) * H u = 0 := by
  obtain ⟨hm, -, -, -⟩ := rho_strictMono_and_linear_lower hR hρd hρ'c hρ'pos
  obtain ⟨hrp, hρrp, -, -, -, -⟩ := smooth_herglotz_integrability hR hn hρd hρ'c hρ'pos hp
  set r_p := turn n R p
  have hρ_cont : ContinuousOn (rho n) (Icc 0 R) := continuousOn_id.mul hn
  let q : ℝ → ℝ := fun w => ρinv w * ρ' (ρinv w)
  let H : ℝ → ℝ := fun u => (n (ρinv u) ^ 2 * ρinv u / ρ' (ρinv u)) * mode (ρinv u)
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
    intervalIntegral.integral_of_le hrp.2.le, integral_Ioc_eq_integral_Ioo, ← hradial_zero]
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
  simp only [Function.comp_apply, H, hρinv_left r hrI]
  rw [hkern]
  dsimp only [ψ, Lr]
  field_simp [(hρ'pos r hrI).ne']

/-! ## Section 5: reversed curves and the attenuated X-ray integral -/

omit [CompleteSpace V] in
/-- The reversed curve has derivative `-γ'(1 - t)`. -/
theorem revCurve_hasDeriv {R : ℝ} {x y : V} (c : AdmissibleRadialCurve R x y) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun t => c.γ (1 - t)) (-c.γ' (1 - t)) (Icc 0 1) t := by
  have hmap : MapsTo (fun t : ℝ => 1 - t) (Icc (0 : ℝ) 1) (Icc 0 1) := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have h1 : HasDerivWithinAt (fun t : ℝ => 1 - t) (-1) (Icc 0 1) t := by
    simpa using (hasDerivWithinAt_id t (Icc (0 : ℝ) 1)).const_sub 1
  have := (c.hasDeriv (1 - t) (hmap ht)).scomp t h1 hmap
  simpa [Function.comp_def, neg_one_smul] using this

/-- The reversed curve `t ↦ γ (1 - t)`. -/
def revCurve {R : ℝ} {x y : V} (c : AdmissibleRadialCurve R x y) :
    AdmissibleRadialCurve R y x where
  γ t := c.γ (1 - t)
  γ' t := -c.γ' (1 - t)
  hasDeriv := revCurve_hasDeriv c
  cont_deriv := by
    have hmap : MapsTo (fun t : ℝ => 1 - t) (Icc (0 : ℝ) 1) (Icc 0 1) := fun s hs =>
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    exact (c.cont_deriv.comp (continuousOn_const.sub continuousOn_id) hmap).neg
  in_ball := fun t (ht : t ∈ Icc (0 : ℝ) 1) =>
    c.in_ball (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  start_eq := by simp [c.end_eq]
  end_eq := by simp [c.start_eq]

omit [CompleteSpace V] in
/-- Reversal preserves radial length. -/
theorem radialLen_revCurve (n : ℝ → ℝ) {R : ℝ} {x y : V} (c : AdmissibleRadialCurve R x y) :
    radialLen n (revCurve c).γ (revCurve c).γ' = radialLen n c.γ c.γ' := by
  unfold radialLen
  simp only [revCurve, norm_neg]
  rw [intervalIntegral.integral_comp_sub_left (fun t => n ‖c.γ t‖ * ‖c.γ' t‖) (1 : ℝ)]
  norm_num

omit [CompleteSpace V] in
/-- The boundary distance is symmetric. -/
theorem radialBdryDist_comm (n : ℝ → ℝ) (R : ℝ) (x y : V) :
    radialBdryDist n R y x = radialBdryDist n R x y := by
  unfold radialBdryDist
  congr 1
  ext L
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨revCurve c, radialLen_revCurve n c⟩
  · rintro ⟨c, rfl⟩; exact ⟨revCurve c, radialLen_revCurve n c⟩

/-- The attenuated geodesic X-ray integral of `f` along `(γ, γ')`, attenuation `a(‖x‖)` per unit
Riemannian length: `∫₀¹ f(γ t) exp(-∫_t^1 a n ‖γ'‖) n ‖γ'‖ dt`. -/
def attXRayIntegral (n a : ℝ → ℝ) (f : V → ℝ) (γ γ' : ℝ → V) : ℝ :=
  ∫ t in (0 : ℝ)..1, f (γ t) *
    Real.exp (-∫ s in t..1, a ‖γ s‖ * n ‖γ s‖ * ‖γ' s‖) * n ‖γ t‖ * ‖γ' t‖

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
/-- With `a = 0` this is the X-ray integral of #1478. -/
theorem attXRayIntegral_zero (n : ℝ → ℝ) (f : V → ℝ) (γ γ' : ℝ → V) :
    attXRayIntegral n (fun _ => 0) f γ γ' = geodesicXRayIntegral n f γ γ' := by
  simp [attXRayIntegral, geodesicXRayIntegral]

omit [CompleteSpace V] in
/-- On the reversed curve the attenuation runs from the start: no integrability is needed. -/
theorem attXRayIntegral_revCurve (n a : ℝ → ℝ) (f : V → ℝ) {R : ℝ} {x y : V}
    (c : AdmissibleRadialCurve R x y) :
    attXRayIntegral n a f (revCurve c).γ (revCurve c).γ' =
      ∫ t in (0 : ℝ)..1, f (c.γ t) *
        Real.exp (-∫ s in (0 : ℝ)..t, a ‖c.γ s‖ * n ‖c.γ s‖ * ‖c.γ' s‖) *
          n ‖c.γ t‖ * ‖c.γ' t‖ := by
  unfold attXRayIntegral
  simp only [revCurve, norm_neg]
  have hin : ∀ t : ℝ, (∫ s in t..1, a ‖c.γ (1 - s)‖ * n ‖c.γ (1 - s)‖ * ‖c.γ' (1 - s)‖) =
      ∫ s in (0 : ℝ)..(1 - t), a ‖c.γ s‖ * n ‖c.γ s‖ * ‖c.γ' s‖ := fun t => by
    rw [intervalIntegral.integral_comp_sub_left
      (fun s => a ‖c.γ s‖ * n ‖c.γ s‖ * ‖c.γ' s‖) (1 : ℝ)]
    norm_num
  simp only [hin]
  rw [intervalIntegral.integral_comp_sub_left (fun t => f (c.γ t) *
      Real.exp (-∫ s in (0 : ℝ)..t, a ‖c.γ s‖ * n ‖c.γ s‖ * ‖c.γ' s‖) * n ‖c.γ t‖ * ‖c.γ' t‖)
    (1 : ℝ)]
  norm_num
/-! ## Section 6: the attenuated sum identity on Clairaut minimizers, and plane modes -/

/-- **Attenuated sum identity.** For impact parameter `p`, the Clairaut minimizer `c` and its
reversal have attenuated ray integrals summing to `K` times the radial form of the unattenuated
ray integral of `f · cosh L`, with `K = 2 e^{-ℓ(Φ)} > 0` and `L` the radial optical depth. -/
theorem exists_minimizing_clairaut_att_xray {n ρ' att : ℝ → ℝ} {R p : ℝ} {u₁ u₂ : V} {f : V → ℝ}
    (hR : 0 < R) (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hanti : AntitoneOn (rayAngle n R) (Ioo 0 (rho n R)))
    (hp : p ∈ Ioo 0 (rho n R)) (hπ : rayAngle n R p < π)
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hu₁₂ : inner ℝ u₁ u₂ = 0)
    (hatt : ContinuousOn att (Icc 0 R)) (hf : ContinuousOn f (Metric.closedBall 0 R)) :
    ∃ (x y : V) (c : AdmissibleRadialCurve R x y) (K : ℝ),
      x ∈ Metric.sphere (0 : V) R ∧ y ∈ Metric.sphere (0 : V) R ∧
      radialLen n c.γ c.γ' = radialBdryDist n R x y ∧ 0 < K ∧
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
  refine ⟨x, y, c, 2 * Real.exp (-ℓ Φ), by simpa [Metric.mem_sphere, dist_zero_right] using hx,
    by simpa [Metric.mem_sphere, dist_zero_right] using hy, hlen, by positivity, ?_⟩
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

/-- **Plane modes.** Vanishing attenuated data on minimizers gives, for every Fourier mode `k`,
the radial equation with the extra weight `cosh L(r)`. -/
theorem plane_mode_att_radial_eq_zero {n ρ' att : ℝ → ℝ} {R p : ℝ} {e₁ e₂ : V} {f : V → ℝ}
    (hR : 0 < R) (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hanti : AntitoneOn (rayAngle n R) (Ioo 0 (rho n R)))
    (hp : p ∈ Ioo 0 (rho n R)) (hπ : rayAngle n R p < π)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : inner ℝ e₁ e₂ = 0)
    (hatt : ContinuousOn att (Icc 0 R)) (hf : ContinuousOn f (Metric.closedBall 0 R))
    (hxray : ∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        attXRayIntegral n att f c.γ c.γ' = 0)
    (k : ℕ) (isSin : Bool) :
    let r_p := turn n R p
    let ψ : ℝ → ℝ := fun r => ∫ s in r_p..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))
    let trig : ℝ → ℝ := fun φ => if isSin then Real.sin ((k : ℝ) * φ) else Real.cos ((k : ℝ) * φ)
    let mode : ℝ → ℝ := fun r =>
      ∫ φ in (0 : ℝ)..2 * π, f (r • (Real.cos φ • e₁ + Real.sin φ • e₂)) * trig φ
    ∫ r in Ioo r_p R,
      (Real.cos ((k : ℝ) * ψ r) *
        Real.cosh (∫ s in r_p..r, att s * rhoE n R s ^ 2 / (s * √(rhoE n R s ^ 2 - p ^ 2))) *
        (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2))) * mode r = 0 := by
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
  have hray_zero : ∀ φ₀ : ℝ,
      ∫ r in Ioo r_p R,
        (Fpol r (φ₀ + ψ r) + Fpol r (φ₀ - ψ r)) *
          (Real.cosh (Lr r) * (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2))) = 0 := by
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
    obtain ⟨x, y, c, K, hx, hy, hmin, hK, heval⟩ :=
      exists_minimizing_clairaut_att_xray hR hn hρd hρ'c hρ'pos hanti hp hπ hu₁ hu₂ hu₁₂ hatt hf
    have hsum : attXRayIntegral n att f c.γ c.γ' +
        attXRayIntegral n att f (revCurve c).γ (revCurve c).γ' = 0 := by
      rw [hxray x hx y hy c hmin, hxray y hy x hx (revCurve c)
        (by rw [radialLen_revCurve, hmin, radialBdryDist_comm]), add_zero]
    rw [heval] at hsum
    have h0 := (mul_eq_zero.1 hsum).resolve_left hK.ne'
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
    rw [hcongr]; exact h0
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
  have hLHS : ∫ φ₀, ∫ r, G2 φ₀ r ∂μr ∂μφ = 0 := by
    refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun φ₀ => ?_)
    dsimp only [G2, μr, Pi.zero_apply]
    rw [MeasureTheory.integral_mul_const, hray_zero φ₀, zero_mul]
  have hRHS_zero : ∫ r, ∫ φ₀, G2 φ₀ r ∂μφ ∂μr = 0 := by linarith
  have h2 : ∫ r in Ioo r_p R,
      2 * ((Real.cos ((k : ℝ) * ψ r) * Real.cosh (Lr r) * W0 r) * mode r) = 0 := by
    rw [← hRHS_zero]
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
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero


/-! ## Section 7: attenuated X-ray injectivity in the plane and in 3D -/

/-- The inverse `ρ⁻¹` of the radial momentum is Lipschitz, from the linear lower bound on `ρ`. -/
theorem rhoInv_lipschitz {n ρinv : ℝ → ℝ} {R P m : ℝ} (hm0 : 0 < m)
    (hlin : ∀ a ∈ Icc 0 R, ∀ b ∈ Icc 0 R, a ≤ b → m * (b - a) ≤ rho n b - rho n a)
    (hmem : ∀ w ∈ Icc 0 P, ρinv w ∈ Icc 0 R ∧ rho n (ρinv w) = w)
    (hmono : StrictMonoOn ρinv (Icc 0 P)) :
    ∀ w₁ ∈ Icc 0 P, ∀ w₂ ∈ Icc 0 P, |ρinv w₁ - ρinv w₂| ≤ m⁻¹ * |w₁ - w₂| := by
  have key : ∀ w₁ ∈ Icc 0 P, ∀ w₂ ∈ Icc 0 P, w₁ ≤ w₂ →
      |ρinv w₁ - ρinv w₂| ≤ m⁻¹ * |w₁ - w₂| := by
    intro w₁ hw₁ w₂ hw₂ h
    have hr : ρinv w₁ ≤ ρinv w₂ := hmono.monotoneOn hw₁ hw₂ h
    have hl := hlin _ (hmem w₁ hw₁).1 _ (hmem w₂ hw₂).1 hr
    rw [(hmem w₁ hw₁).2, (hmem w₂ hw₂).2] at hl
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hr), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 h), inv_mul_eq_div, le_div_iff₀ hm0]
    linarith
  intro w₁ hw₁ w₂ hw₂
  rcases le_total w₁ w₂ with h | h
  · exact key w₁ hw₁ w₂ hw₂ h
  · rw [abs_sub_comm, abs_sub_comm w₁]; exact key w₂ hw₂ w₁ hw₁ h

/-- **2D equatorial-plane attenuated X-ray injectivity.**
If a continuous function `f` on `closedBall 0 R` has vanishing attenuated X-ray integral
(Lipschitz attenuation `att` on `[0, R]`) along
every length-minimizing `C¹` boundary-to-boundary curve in `(B_R, n(‖x‖)² |dx|²)` with endpoints
on `S_R ∩ span {e₁, e₂}`, then `f` vanishes on the entire 2D disk `B_R ∩ span {e₁, e₂}`. -/
theorem curved_herglotz_att_xray_injectivity_plane {n att : ℝ → ℝ} {R La : ℝ} {e₁ e₂ : V}
    {f : V → ℝ}
    (hR : 0 < R) (h : IsC2SimpleHerglotzRadial n R)
    (hLa : 0 ≤ La) (hatt_lip : ∀ r₁ ∈ Icc 0 R, ∀ r₂ ∈ Icc 0 R, |att r₁ - att r₂| ≤ La * |r₁ - r₂|)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : inner ℝ e₁ e₂ = 0)
    (hf : ContinuousOn f (Metric.closedBall 0 R))
    (hxray : ∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        attXRayIntegral n att f c.γ c.γ' = 0) :
    ∀ r ∈ Icc 0 R, ∀ φ : ℝ, f (r • (Real.cos φ • e₁ + Real.sin φ • e₂)) = 0 := by
  obtain ⟨ρ', hρd, hρ'c, hρ'pos, Lρ', hLρ'_nn, hρ'_lip⟩ := h.exists_rho_deriv_lip
  have hn : ContinuousOn n (Icc 0 R) := h.simple.cont
  have hanti : AntitoneOn (rayAngle n R) (Ioo 0 (rho n R)) := h.simple.angle_strictAnti.antitoneOn
  have hm : StrictMonoOn (rho n) (Icc 0 R) := h.simple.strictMono hR
  set P := rho n R
  have hP0 : 0 < P := h.simple.rho_R_pos hR
  obtain ⟨ρinv, Lq, hρinv_mem, hρinv_left, hρinv_mono, hρinv_cont, hLq_nn, hq_cont, hq_lip⟩ :=
    exists_rho_inv_q_lipschitz hR hn hρd hρ'c hρ'pos hLρ'_nn hρ'_lip
  obtain ⟨-, m, hm0, hlin⟩ := rho_strictMono_and_linear_lower hR hρd hρ'c hρ'pos
  have hatt : ContinuousOn att (Icc 0 R) :=
    (LipschitzOnWith.of_dist_le_mul (K := ⟨La, hLa⟩) fun x hx y hy => by
      rw [Real.dist_eq, Real.dist_eq]; exact hatt_lip x hx y hy).continuousOn
  have hρinv_lip := rhoInv_lipschitz hm0 hlin hρinv_mem hρinv_mono
  let g : ℝ → ℝ := fun w => att (ρinv w)
  have hg_cont : ContinuousOn g (Icc 0 P) :=
    hatt.comp hρinv_cont fun w hw => (hρinv_mem w hw).1
  have hLg : 0 ≤ La * m⁻¹ := mul_nonneg hLa (inv_nonneg.2 hm0.le)
  have hg_lip : ∀ w₁ ∈ Icc 0 P, ∀ w₂ ∈ Icc 0 P, |g w₁ - g w₂| ≤ La * m⁻¹ * |w₁ - w₂| := by
    intro w₁ hw₁ w₂ hw₂
    calc |g w₁ - g w₂| ≤ La * |ρinv w₁ - ρinv w₂| :=
          hatt_lip _ (hρinv_mem w₁ hw₁).1 _ (hρinv_mem w₂ hw₂).1
      _ ≤ La * (m⁻¹ * |w₁ - w₂|) := mul_le_mul_of_nonneg_left (hρinv_lip w₁ hw₁ w₂ hw₂) hLa
      _ = La * m⁻¹ * |w₁ - w₂| := by ring
  let q : ℝ → ℝ := fun w => ρinv w * ρ' (ρinv w)
  have hq_pos0 : ∀ w ∈ Ioc 0 P, 0 < q w := fun w hw => by
    have hrw_pos : 0 < ρinv w := by
      have h0 : ρinv 0 = 0 := by simpa [rho_zero] using hρinv_left 0 ⟨le_rfl, hR.le⟩
      rw [← h0]; exact hρinv_mono ⟨le_rfl, hP0.le⟩ ⟨hw.1.le, hw.2⟩ hw.1
    exact mul_pos hrw_pos (hρ'pos _ (hρinv_mem w ⟨hw.1.le, hw.2⟩).1)
  let Fpol : ℝ → ℝ → ℝ := fun r φ => f (r • (Real.cos φ • e₁ + Real.sin φ • e₂))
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
  have hmode_zero : ∀ (k : ℕ) (isSin : Bool),
      ∀ r ∈ Ioc 0 R,
        (∫ φ in (0 : ℝ)..2 * π,
          Fpol r φ * (if isSin then Real.sin ((k : ℝ) * φ) else Real.cos ((k : ℝ) * φ))) = 0 := by
    intro k isSin
    let trig : ℝ → ℝ := fun φ => if isSin then Real.sin ((k : ℝ) * φ) else Real.cos ((k : ℝ) * φ)
    let mode : ℝ → ℝ := fun r => ∫ φ in (0 : ℝ)..2 * π, Fpol r φ * trig φ
    have htrig_cont : Continuous trig := by
      unfold trig; split_ifs
      · exact Real.continuous_sin.comp (continuous_const.mul continuous_id)
      · exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
    have hmode_cont : ContinuousOn mode (Icc 0 R) :=
      plane_mode_continuousOn hFpol_joint_cont htrig_cont
    let H : ℝ → ℝ := fun u => (n (ρinv u) ^ 2 * ρinv u / ρ' (ρinv u)) * mode (ρinv u)
    have hH_cont : ContinuousOn H (Icc 0 P) := by
      have h1 : ContinuousOn (fun u => n (ρinv u) ^ 2 * ρinv u / ρ' (ρinv u)) (Icc 0 P) :=
        (((hn.comp hρinv_cont fun u hu => (hρinv_mem u hu).1).pow 2).mul hρinv_cont).div
          (hρ'c.comp hρinv_cont fun u hu => (hρinv_mem u hu).1) fun u hu =>
            (hρ'pos _ (hρinv_mem u hu).1).ne'
      exact h1.mul (hmode_cont.comp hρinv_cont fun u hu => (hρinv_mem u hu).1)
    have hVolterra : ∀ p ∈ Ioo 0 P,
        ∫ u in Ioo p P, (attKern k (betaKern q) (depthKern fun w => g w * w ^ 2 / q w) p u /
          √(u ^ 2 - p ^ 2)) * H u = 0 := by
      intro p hp
      have hπ : rayAngle n R p < π := ((h.simple.exists_angle_inv hR).1 p hp).2
      have hrad := plane_mode_att_radial_eq_zero hR hn hρd hρ'c hρ'pos hanti hp hπ he₁ he₂ he₁₂
        hatt hf hxray k isSin
      exact plane_mode_att_volterra_eq_zero hR hn hρd hρ'c hρ'pos hρinv_left hp k
        (hq_cont.mono (Icc_subset_Icc_left hp.1.le))
        (fun w hw => hq_pos0 w ⟨hp.1.trans_le hw.1, hw.2⟩) hrad
    intro r hr
    have hρr_pos : 0 < rho n r := by
      have := hm ⟨le_rfl, hR.le⟩ ⟨hr.1.le, hr.2⟩ hr.1; rwa [rho_zero] at this
    have hρr_le : rho n r ≤ P := hm.monotoneOn ⟨hr.1.le, hr.2⟩ ⟨hR.le, le_rfl⟩ hr.2
    let ε := min (rho n r / 2) (P / 2)
    have hε0 : 0 < ε := lt_min (half_pos hρr_pos) (half_pos hP0)
    have hεP : ε < P := (min_le_right _ _).trans_lt (half_lt_self hP0)
    have hρr_mem : rho n r ∈ Icc ε P := ⟨(min_le_left _ _).trans (half_le_self hρr_pos.le), hρr_le⟩
    have hq_pos_ε : ∀ w ∈ Icc ε P, 0 < q w := fun w hw => hq_pos0 w ⟨hε0.trans_le hw.1, hw.2⟩
    have hH0 := volterra_medium_eq_zero (k := k) (g := g) (H := H) hε0 hεP hLq_nn
      (hq_cont.mono (Icc_subset_Icc_left hε0.le)) hq_pos_ε
      (fun w₁ hw₁ w₂ hw₂ => hq_lip w₁ ⟨hε0.le.trans hw₁.1, hw₁.2⟩ w₂ ⟨hε0.le.trans hw₂.1, hw₂.2⟩)
      hLg (hg_cont.mono (Icc_subset_Icc_left hε0.le))
      (fun w₁ hw₁ w₂ hw₂ => hg_lip w₁ ⟨hε0.le.trans hw₁.1, hw₁.2⟩ w₂ ⟨hε0.le.trans hw₂.1, hw₂.2⟩)
      (hH_cont.mono (Icc_subset_Icc_left hε0.le))
      (fun p hp => hVolterra p ⟨hε0.trans_le hp.1, hp.2⟩)
      (rho n r) hρr_mem
    have hrI : r ∈ Icc 0 R := ⟨hr.1.le, hr.2⟩
    dsimp only [H] at hH0
    rw [hρinv_left r hrI] at hH0
    have hnr_pos : 0 < n r := pos_of_mul_pos_right (show 0 < r * n r from hρr_pos) hr.1.le
    have hfac_pos : 0 < n r ^ 2 * r / ρ' r :=
      div_pos (mul_pos (sq_pos_of_pos hnr_pos) hr.1) (hρ'pos r hrI)
    exact (mul_eq_zero.1 hH0).resolve_left hfac_pos.ne'
  have hzero_pos : ∀ r ∈ Ioc 0 R, ∀ φ : ℝ, Fpol r φ = 0 := by
    intro r hr φ
    have h2pi : (0 : ℝ) < 2 * π := by positivity
    let k0 : ℤ := ⌊φ / (2 * π)⌋
    let φ' := φ - (k0 : ℝ) * (2 * π)
    have hφ' : φ' ∈ Icc 0 (2 * π) := by
      have hf1 := Int.floor_le (φ / (2 * π))
      have hf2 := Int.lt_floor_add_one (φ / (2 * π))
      exact ⟨by linarith only [(le_div_iff₀ h2pi).1 hf1],
        by linarith only [(div_lt_iff₀ h2pi).1 hf2]⟩
    have hper : Fpol r φ = Fpol r φ' := by
      simp only [Fpol, φ', Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
    rw [hper]
    have hg_cont : ContinuousOn (Fpol r) (Icc 0 (2 * π)) :=
      hFpol_joint_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun θ hθ => ⟨⟨hr.1.le, hr.2⟩, hθ⟩
    exact eq_zero_of_fourier_cos_sin_eq_zero hg_cont
      (fun k => by simpa using hmode_zero k false r hr)
      (fun k => by simpa using hmode_zero k true r hr) φ' hφ'
  intro r hr φ
  rcases eq_or_lt_of_le hr.1 with rfl | hrpos
  · have hlim : Tendsto (fun t : ℝ => Fpol t φ) (𝓝[>] 0) (𝓝 (Fpol 0 φ)) := by
      have hc : ContinuousOn (fun t : ℝ => Fpol t φ) (Icc 0 R) :=
        hf.comp (continuous_id.smul continuous_const).continuousOn fun t ht => by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1,
            hdir_norm, mul_one]; exact ht.2
      have h1 : Tendsto (fun t : ℝ => Fpol t φ) (𝓝[Ioo 0 R] 0) (𝓝 (Fpol 0 φ)) :=
        (hc 0 ⟨le_rfl, hR.le⟩).mono_left (nhdsWithin_mono 0 Ioo_subset_Icc_self)
      exact h1.mono_left (nhdsWithin_le_iff.2 (Ioo_mem_nhdsGT hR))
    have hzero_ev : (fun t : ℝ => Fpol t φ) =ᶠ[𝓝[>] 0] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhdsGT hR] with t ht
      exact hzero_pos t ⟨ht.1, ht.2.le⟩ φ
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hzero_ev.symm)
  · exact hzero_pos r ⟨hrpos, hr.2⟩ φ

/-- **Global 3D attenuated X-ray injectivity on a curved radial metric.**
For any simple Herglotz radial refractive index `n` on `[0, R]` with `ρ = r n` having a Lipschitz
derivative (`IsC2SimpleHerglotzRadial`, i.e. `C^{1,1}`, e.g. `C²`), any Lipschitz radial
attenuation `att` on `[0, R]` (of any sign and size) and ANY continuous function
`f : EuclideanSpace ℝ (Fin 3) → ℝ` on `Metric.closedBall 0 R`: if the attenuated arc-length
integral `attXRayIntegral n att f c.γ c.γ'` vanishes along every minimizing `C¹`
boundary-to-boundary curve `c` in `(B_R, n(‖x‖)² |dx|²)`, then `f` vanishes identically on
`Metric.closedBall 0 R`. -/
theorem curved_herglotz_att_xray_injectivity_3D {n att : ℝ → ℝ} {R La : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hR : 0 < R) (h : IsC2SimpleHerglotzRadial n R)
    (hLa : 0 ≤ La) (hatt_lip : ∀ r₁ ∈ Icc 0 R, ∀ r₂ ∈ Icc 0 R, |att r₁ - att r₂| ≤ La * |r₁ - r₂|)
    (hf : ContinuousOn f (Metric.closedBall 0 R))
    (hxray : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        attXRayIntegral n att f c.γ c.γ' = 0) :
    ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, f x = 0 := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  rcases eq_or_lt_of_le (norm_nonneg x) with h0 | hpos
  · have hx0 : x = 0 := norm_eq_zero.1 h0.symm
    subst hx0
    let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
    have he₁ : ‖e₁‖ = 1 := by simp [e₁]
    have he₂ : ‖e₂‖ = 1 := by simp [e₂]
    have he₁₂ : inner ℝ e₁ e₂ = 0 := by simp [e₁, e₂, EuclideanSpace.inner_single_left]
    simpa using curved_herglotz_att_xray_injectivity_plane hR h hLa hatt_lip he₁ he₂ he₁₂ hf hxray 0
      ⟨le_rfl, hR.le⟩ 0
  · let e₁ : EuclideanSpace ℝ (Fin 3) := ‖x‖⁻¹ • x
    have he₁ : ‖e₁‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne']
    have hsum : e₁ 0 ^ 2 + e₁ 1 ^ 2 + e₁ 2 ^ 2 = 1 := by
      have h1 : ‖e₁‖ ^ 2 = ∑ i : Fin 3, ‖e₁ i‖ ^ 2 := EuclideanSpace.norm_sq_eq e₁
      rw [he₁, one_pow, Fin.sum_univ_three] at h1
      simpa only [Real.norm_eq_abs, sq_abs] using h1.symm
    have hex : ∃ i : Fin 3, e₁ i ^ 2 < 1 := by
      by_contra hnot; push Not at hnot; linarith [hnot 0, hnot 1, hnot 2]
    obtain ⟨i, hi⟩ := hex
    let b_i : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1
    have hbi : ‖b_i‖ = 1 := by simp [b_i]
    have hbie₁ : inner ℝ b_i e₁ = e₁ i := by simp [b_i, EuclideanSpace.inner_single_left]
    let w := b_i - (e₁ i) • e₁
    have hwe₁ : inner ℝ w e₁ = 0 := by
      rw [inner_sub_left, inner_smul_left, hbie₁, real_inner_self_eq_norm_sq, he₁]
      simp only [conj_trivial, one_pow, mul_one, sub_self]
    have hw_sq : ‖w‖ ^ 2 = 1 - e₁ i ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, inner_smul_right, hbi, he₁, hbie₁, Real.norm_eq_abs]
      simp only [mul_one, sq_abs]; ring
    have hw_pos : 0 < ‖w‖ := by
      have : 0 < ‖w‖ ^ 2 := by linarith
      exact norm_pos_iff.2 fun h0 => by rw [h0, norm_zero] at this; norm_num at this
    let e₂ := ‖w‖⁻¹ • w
    have he₂ : ‖e₂‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
    have he₁₂ : inner ℝ e₁ e₂ = 0 := by
      rw [real_inner_comm, inner_smul_left, hwe₁, mul_zero]
    have hx_eq : ‖x‖ • (Real.cos 0 • e₁ + Real.sin 0 • e₂) = x := by
      rw [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
      dsimp only [e₁]
      rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    rw [← hx_eq]
    exact curved_herglotz_att_xray_injectivity_plane hR h hLa hatt_lip he₁ he₂ he₁₂ hf hxray ‖x‖
      ⟨hpos.le, hx⟩ 0

/-- Concrete witness: attenuated X-ray injectivity on the strongly curved radial metric
`n(r) = 1 + 10 r²` with the non-constant attenuation `a(r) = 3 + 5 r²` on `B_R ⊂ ℝ³`. -/
theorem quadIndex_att_xray_injectivity_3D_example {R : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hR : 0 < R) (hf : ContinuousOn f (Metric.closedBall 0 R))
    (hxray : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen (quadIndex 1 10) c.γ c.γ' = radialBdryDist (quadIndex 1 10) R x y →
        attXRayIntegral (quadIndex 1 10) (quadIndex 3 5) f c.γ c.γ' = 0) :
    ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, f x = 0 := by
  refine curved_herglotz_att_xray_injectivity_3D (La := 10 * R) hR
    (quadIndex_isC2SimpleHerglotzRadial hR one_pos (by norm_num)) (by positivity) ?_ hf hxray
  intro r₁ hr₁ r₂ hr₂
  have hdiff : quadIndex 3 5 r₁ - quadIndex 3 5 r₂ = 5 * (r₁ + r₂) * (r₁ - r₂) := by
    simp only [quadIndex]; ring
  rw [hdiff, abs_mul, abs_of_nonneg (by nlinarith [hr₁.1, hr₂.1])]
  exact mul_le_mul_of_nonneg_right (by nlinarith [hr₁.2, hr₂.2]) (abs_nonneg _)

end MathlibExt.Analysis.Scattering.CurvedHerglotzAttenuatedXRayRigidity3D
