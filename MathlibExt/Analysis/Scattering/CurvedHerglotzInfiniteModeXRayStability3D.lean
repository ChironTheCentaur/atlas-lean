/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedHerglotzFiniteHarmonicXRayStability3D

/-! # Stability of the curved geodesic X-ray transform for sources of angular approximation order σ

The medium `n(‖x‖)² |dx|²` on the ball of radius `R` (`IsC2SimpleHerglotzRadial`) and the X-ray
integrals `geodesicXRayIntegral` along length-minimizing boundary-to-boundary curves come from
`CurvedHerglotzGeodesicXRayRigidity3D` (D6). `CurvedHerglotzNonRadialXRayStability3D` (D16) bounds
one angular mode at a time, and `CurvedHerglotzFiniteHarmonicXRayStability3D` (D16b) sums those
bounds for sources of finite angular degree. This file removes the finite-degree restriction for
sources of angular approximation order `σ > 1` (a Jackson-type class), and witnesses the class
on a source of infinite angular degree, `x ↦ exp ⟪x, v⟫`.

* `abelCosKern_lipschitz_fst_sq`, `volterra_abel_cos_stability_of_lip`, `mode_const_le`: the
  per-mode constants of D16 with their `k`-dependence exposed: they are `≤ B e^{D k²}`.
* `curved_herglotz_xray_mode_stability_uniform`, `curved_herglotz_xray_mode_holder_uniform`: the
  per-mode estimates of D16 with `B`, `D`, `h₀` chosen before the mode `k` and the plane.
* `abs_le_of_trig_approx`: a function within `e` of a trigonometric polynomial of degree `≤ K` on a
  circle is bounded by its first `K + 1` mode sizes over `π` plus `(4K + 5) e`.
* `HasAngularJacksonBound f A σ r₀ R`: on every circle of radius `r ∈ [r₀, R]` in every plane
  through the origin, `f` is within `A (K + 1)^{-σ}` of a trigonometric polynomial of degree `≤ K`,
  for every `K` (a Jackson-type smoothness class in the angle);
  `hasAngularJacksonBound_of_degree`: every source of finite angular degree is in it.
* `curved_herglotz_xray_angular_approx_bound`: for every cut-off `K`,
  `|f| ≤ C (K + 1) e^{D K²} √(δ (L + G)) + 5 A (K + 1)^{1 - σ}`.
* `curved_herglotz_xray_angular_approx_stability` (planes), `..._shell` (whole shell, dimension
  `≥ 2`), `quadIndex_xray_angular_approx_stability_example` (`n = 1 + 10 r²` in `ℝ³`): for `σ > 1`,
  `|f| ≤ ε` once the data are at most some `δ₀(ε) > 0`, uniformly over the class with fixed
  `G`, `L`, `A`, `σ`.
* `hasAngularJacksonBound_exp_inner` (Taylor truncation, via `trigSpan` and `mul_mem_trigSpan`:
  products of trigonometric polynomials) and `not_hasAngularDegreeLE_exp_inner` (via
  `not_trigPoly_exp_cos`): `x ↦ exp ⟪x, v⟫` with `R ‖v‖ ≤ 1`, `v ≠ 0` is in the class with
  `A = 3`, `σ = 2`, and has angular degree `≤ D` for NO `D`, so the theorems above apply to a source
  that D16b does not cover.

The modulus is only logarithmic: the per-mode constants are bounded by `e^{D k²}` (this method's
bound from the Gronwall step, not shown sharp), so balancing the two terms of the truncation
bound gives `|f| ≲ (log (1/δ))^{-(σ - 1)/2}` (the explicit rate is not stated here). This is an
artifact of the method. Known on paper in far stronger forms: sharp linear Sobolev stability for
ALL sources on smooth simple manifolds (Stefanov–Uhlmann 2004; Assylbekov–Stefanov 2020), and
mode-wise inversion on spherically symmetric manifolds (de Hoop–Ilmavirta 2017; Ilmavirta–Mönkkönen
et al., arXiv 2203.16886). Not covered: sources without angular approximation order, an explicit
rate, the behaviour near the centre `r₀ → 0`. -/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.CurvedHerglotzInfiniteModeXRayStability3D

open MeasureTheory Set Real Filter Topology InnerProductGeometry Finset
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime
  MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayStability3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzNonRadialXRayStability3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzFiniteHarmonicXRayStability3D

/-! ## The `k`-dependence of the per-mode constants -/

/-- `abelCosKern_lipschitz_fst` with the `k`-dependence of the Lipschitz constant exposed: it is
`k² A₀` with `A₀` independent of `k`. -/
theorem abelCosKern_lipschitz_fst_sq {q : ℝ → ℝ} {ε P Lq : ℝ}
    (hε : 0 < ε) (hεP : ε ≤ P) (hLq : 0 ≤ Lq)
    (hq_cont : ContinuousOn q (Icc ε P)) (hq_pos : ∀ w ∈ Icc ε P, 0 < q w)
    (hq_lip : ∀ w₁ ∈ Icc ε P, ∀ w₂ ∈ Icc ε P, |q w₁ - q w₂| ≤ Lq * |w₁ - w₂|) :
    ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∀ (k : ℕ) (s₁ s₂ u : ℝ), ε ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ u → u ≤ P →
      |abelCosKern q k s₁ u - abelCosKern q k s₂ u| ≤ (k : ℝ) ^ 2 * A₀ * (s₂ - s₁) := by
  obtain ⟨CB, LB, hCB, hLB, hB_bd, hB_lip⟩ :=
    betaKern_bound_and_lipschitz hε hεP hLq hq_cont hq_pos hq_lip
  have hP0 : 0 < P := hε.trans_le hεP
  refine ⟨P * CB ^ 2 + P ^ 2 * CB * LB, by positivity, fun k s₁ s₂ u hs₁ hs₁₂ hs₂u huP => ?_⟩
  let Mk : ℝ := (k : ℝ) ^ 2 * (P * CB ^ 2 + P ^ 2 * CB * LB)
  change _ ≤ Mk * (s₂ - s₁)
  have hcont_s : ∀ s ∈ Icc ε u, ContinuousOn
      (fun α => Real.cos ((k : ℝ) * √(u ^ 2 - s ^ 2) * Real.cos α * betaKern q (sqrtMix s u α) u))
      (Icc 0 (π / 2)) := by
    intro s hs
    have hB_cont : ContinuousOn (fun α => betaKern q (sqrtMix s u α) u) (Icc 0 (π / 2)) := by
      refine Metric.continuousOn_iff.2 fun α _ δ hδ => ?_
      have hsm_c : Continuous (fun a => sqrtMix s u a) := continuous_sqrtMix s u
      obtain ⟨η, hηpos, hη⟩ := Metric.continuousAt_iff.1 hsm_c.continuousAt (δ / (LB + 1))
        (div_pos hδ (by linarith))
      refine ⟨η, hηpos, fun α' _ hα' => ?_⟩
      have hs0 : 0 < s := hε.trans_le hs.1
      have hp1I : sqrtMix s u α' ∈ Icc ε P :=
        ⟨hs.1.trans (le_sqrtMix hs0.le hs.2), (sqrtMix_le hs0.le hs.2).trans huP⟩
      have hp2I : sqrtMix s u α ∈ Icc ε P :=
        ⟨hs.1.trans (le_sqrtMix hs0.le hs.2), (sqrtMix_le hs0.le hs.2).trans huP⟩
      have h1 := hB_lip _ hp1I _ hp2I u ⟨hs.1.trans hs.2, huP⟩
        (sqrtMix_le hs0.le hs.2) (sqrtMix_le hs0.le hs.2)
      have h2 : |sqrtMix s u α' - sqrtMix s u α| < δ / (LB + 1) := by
        simpa [Real.dist_eq] using hη hα'
      rw [Real.dist_eq]
      calc |betaKern q (sqrtMix s u α') u - betaKern q (sqrtMix s u α) u|
          ≤ LB * |sqrtMix s u α' - sqrtMix s u α| := h1
        _ ≤ LB * (δ / (LB + 1)) := mul_le_mul_of_nonneg_left h2.le hLB
        _ < (LB + 1) * (δ / (LB + 1)) := mul_lt_mul_of_pos_right (by linarith)
            (div_pos hδ (by linarith))
        _ = δ := mul_div_cancel₀ δ (by linarith)
    refine Real.continuous_cos.continuousOn.comp
      ((continuousOn_const.mul Real.continuous_cos.continuousOn).mul hB_cont) (mapsTo_univ _ _)
  have hi1 :=
    (hcont_s s₁ ⟨hs₁, hs₁₂.trans hs₂u⟩).intervalIntegrable_of_Icc (μ := volume) (by positivity)
  have hi2 :=
    (hcont_s s₂ ⟨hs₁.trans hs₁₂, hs₂u⟩).intervalIntegrable_of_Icc (μ := volume) (by positivity)
  unfold abelCosKern
  rw [← mul_sub, ← intervalIntegral.integral_sub hi1 hi2, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 / π)]
  refine (mul_le_mul_of_nonneg_left
    (intervalIntegral.abs_integral_le_integral_abs (μ := volume) (by positivity))
    (by positivity)).trans ?_
  have hmono := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ π / 2)
    (((hcont_s s₁ ⟨hs₁, hs₁₂.trans hs₂u⟩).sub
      (hcont_s s₂ ⟨hs₁.trans hs₁₂, hs₂u⟩)).abs.intervalIntegrable_of_Icc (by positivity))
    (intervalIntegrable_const (μ := volume) (c := Mk * (s₂ - s₁))) fun α _ => by
      set p₁ := sqrtMix s₁ u α
      set p₂ := sqrtMix s₂ u α
      set B₁ := betaKern q p₁ u
      set B₂ := betaKern q p₂ u
      have hs₁_pos : 0 < s₁ := hε.trans_le hs₁
      have hs₂_pos : 0 < s₂ := hε.trans_le (hs₁.trans hs₁₂)
      have hp₁I : p₁ ∈ Icc ε P :=
        ⟨hs₁.trans (le_sqrtMix hs₁_pos.le (hs₁₂.trans hs₂u)),
          (sqrtMix_le hs₁_pos.le (hs₁₂.trans hs₂u)).trans huP⟩
      have hp₂I : p₂ ∈ Icc ε P :=
        ⟨(hs₁.trans hs₁₂).trans (le_sqrtMix hs₂_pos.le hs₂u),
          (sqrtMix_le hs₂_pos.le hs₂u).trans huP⟩
      have huI : u ∈ Icc ε P := ⟨(hs₁.trans hs₁₂).trans hs₂u, huP⟩
      have hB₁_bd : |B₁| ≤ CB := hB_bd p₁ hp₁I u huI (sqrtMix_le hs₁_pos.le (hs₁₂.trans hs₂u))
      have hB₂_bd : |B₂| ≤ CB := hB_bd p₂ hp₂I u huI (sqrtMix_le hs₂_pos.le hs₂u)
      have hdp : |p₁ - p₂| ≤ s₂ - s₁ := by
        have h := abs_sqrtMix_sub_le hs₁_pos hs₂_pos (hs₁₂.trans hs₂u) hs₂u (θ := α)
        rwa [abs_sub_comm s₁ s₂, abs_of_nonneg (sub_nonneg.2 hs₁₂)] at h
      have hdB : |B₁ - B₂| ≤ LB * (s₂ - s₁) :=
        (hB_lip p₁ hp₁I p₂ hp₂I u huI (sqrtMix_le hs₁_pos.le (hs₁₂.trans hs₂u))
          (sqrtMix_le hs₂_pos.le hs₂u)).trans (mul_le_mul_of_nonneg_left hdp hLB)
      have hcos := abs_cos_sub_cos_le_half_sq
        ((k : ℝ) * √(u ^ 2 - s₁ ^ 2) * Real.cos α * B₁)
        ((k : ℝ) * √(u ^ 2 - s₂ ^ 2) * Real.cos α * B₂)
      refine hcos.trans ?_
      have hsq1 : ((k : ℝ) * √(u ^ 2 - s₁ ^ 2) * Real.cos α * B₁) ^ 2 =
          (k : ℝ) ^ 2 * Real.cos α ^ 2 * ((u ^ 2 - s₁ ^ 2) * B₁ ^ 2) := by
        have hnn : 0 ≤ u ^ 2 - s₁ ^ 2 := by nlinarith [hs₁_pos]
        have h := sq_sqrt hnn
        calc ((k : ℝ) * √(u ^ 2 - s₁ ^ 2) * Real.cos α * B₁) ^ 2
            = (k : ℝ) ^ 2 * Real.cos α ^ 2 * (√(u ^ 2 - s₁ ^ 2) ^ 2 * B₁ ^ 2) := by ring
          _ = (k : ℝ) ^ 2 * Real.cos α ^ 2 * ((u ^ 2 - s₁ ^ 2) * B₁ ^ 2) := by rw [h]
      have hsq2 : ((k : ℝ) * √(u ^ 2 - s₂ ^ 2) * Real.cos α * B₂) ^ 2 =
          (k : ℝ) ^ 2 * Real.cos α ^ 2 * ((u ^ 2 - s₂ ^ 2) * B₂ ^ 2) := by
        have hnn : 0 ≤ u ^ 2 - s₂ ^ 2 := by nlinarith [hs₂_pos]
        have h := sq_sqrt hnn
        calc ((k : ℝ) * √(u ^ 2 - s₂ ^ 2) * Real.cos α * B₂) ^ 2
            = (k : ℝ) ^ 2 * Real.cos α ^ 2 * (√(u ^ 2 - s₂ ^ 2) ^ 2 * B₂ ^ 2) := by ring
          _ = (k : ℝ) ^ 2 * Real.cos α ^ 2 * ((u ^ 2 - s₂ ^ 2) * B₂ ^ 2) := by rw [h]
      rw [hsq1, hsq2, ← mul_sub, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) ^ 2 * Real.cos α ^ 2)]
      have hc_le : Real.cos α ^ 2 ≤ 1 := by
        have := Real.sin_sq_add_cos_sq α; nlinarith [sq_nonneg (Real.sin α)]
      have hcore : |(u ^ 2 - s₁ ^ 2) * B₁ ^ 2 - (u ^ 2 - s₂ ^ 2) * B₂ ^ 2| ≤
          (2 * P * CB ^ 2 + 2 * P ^ 2 * CB * LB) * (s₂ - s₁) := by
        have hsp : (u ^ 2 - s₁ ^ 2) * B₁ ^ 2 - (u ^ 2 - s₂ ^ 2) * B₂ ^ 2 =
            (s₂ ^ 2 - s₁ ^ 2) * B₁ ^ 2 + (u ^ 2 - s₂ ^ 2) * ((B₁ - B₂) * (B₁ + B₂)) := by ring
        rw [hsp]
        refine (abs_add_le _ _).trans ?_
        have h1 : |(s₂ ^ 2 - s₁ ^ 2) * B₁ ^ 2| ≤ 2 * P * CB ^ 2 * (s₂ - s₁) := by
          rw [abs_mul, show s₂ ^ 2 - s₁ ^ 2 = (s₂ + s₁) * (s₂ - s₁) by ring, abs_mul,
            abs_of_pos (by linarith), abs_of_nonneg (sub_nonneg.2 hs₁₂),
            abs_of_nonneg (sq_nonneg _)]
          have hB1sq : B₁ ^ 2 ≤ CB ^ 2 := by
            rw [← sq_abs B₁]; exact pow_le_pow_left₀ (abs_nonneg _) hB₁_bd 2
          have hs_sum : s₂ + s₁ ≤ 2 * P := by linarith
          have hm1 : (s₂ + s₁) * B₁ ^ 2 ≤ 2 * P * CB ^ 2 :=
            mul_le_mul hs_sum hB1sq (sq_nonneg _) (by linarith)
          nlinarith [sub_nonneg.2 hs₁₂]
        have h2 : |(u ^ 2 - s₂ ^ 2) * ((B₁ - B₂) * (B₁ + B₂))| ≤
            2 * P ^ 2 * CB * LB * (s₂ - s₁) := by
          have hu_nn : 0 ≤ u ^ 2 - s₂ ^ 2 := by nlinarith [hs₂_pos]
          have hu_le : u ^ 2 - s₂ ^ 2 ≤ P ^ 2 := by nlinarith [sq_nonneg s₂]
          rw [abs_mul, abs_mul, abs_of_nonneg hu_nn]
          have hsumB : |B₁ + B₂| ≤ 2 * CB := by
            calc |B₁ + B₂| ≤ |B₁| + |B₂| := abs_add_le _ _
              _ ≤ CB + CB := add_le_add hB₁_bd hB₂_bd
              _ = 2 * CB := by ring
          have hmul1 : |B₁ - B₂| * |B₁ + B₂| ≤ (LB * (s₂ - s₁)) * (2 * CB) :=
            mul_le_mul hdB hsumB (abs_nonneg _) (by positivity)
          have hmul2 : (u ^ 2 - s₂ ^ 2) * (|B₁ - B₂| * |B₁ + B₂|) ≤
              P ^ 2 * ((LB * (s₂ - s₁)) * (2 * CB)) :=
            mul_le_mul hu_le hmul1 (by positivity) (sq_nonneg P)
          linarith
        linarith
      have hfin : (1 / 2 : ℝ) * ((k : ℝ) ^ 2 * Real.cos α ^ 2 *
            |(u ^ 2 - s₁ ^ 2) * B₁ ^ 2 - (u ^ 2 - s₂ ^ 2) * B₂ ^ 2|) ≤
          (1 / 2 : ℝ) * ((k : ℝ) ^ 2 * 1 *
            ((2 * P * CB ^ 2 + 2 * P ^ 2 * CB * LB) * (s₂ - s₁))) := by
        have hm1 : (k : ℝ) ^ 2 * Real.cos α ^ 2 ≤ (k : ℝ) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hc_le (sq_nonneg _)
        have hm2 := mul_le_mul hm1 hcore (abs_nonneg _) (by positivity)
        linarith
      calc (1 / 2 : ℝ) * ((k : ℝ) ^ 2 * Real.cos α ^ 2 *
              |(u ^ 2 - s₁ ^ 2) * B₁ ^ 2 - (u ^ 2 - s₂ ^ 2) * B₂ ^ 2|)
          ≤ (1 / 2 : ℝ) * ((k : ℝ) ^ 2 * 1 *
              ((2 * P * CB ^ 2 + 2 * P ^ 2 * CB * LB) * (s₂ - s₁))) := hfin
        _ = Mk * (s₂ - s₁) := by dsimp only [Mk]; ring
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  calc (2 / π) * ∫ α in (0 : ℝ)..π / 2,
          |Real.cos ((k : ℝ) * √(u ^ 2 - s₁ ^ 2) * Real.cos α * betaKern q (sqrtMix s₁ u α) u) -
            Real.cos ((k : ℝ) * √(u ^ 2 - s₂ ^ 2) * Real.cos α * betaKern q (sqrtMix s₂ u α) u)|
      ≤ (2 / π) * ((π / 2) * (Mk * (s₂ - s₁))) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = Mk * (s₂ - s₁) := by field_simp [pi_ne_zero]



/-- `volterra_abel_cos_stability` for a given Lipschitz constant `Mk` of the kernel. -/
theorem volterra_abel_cos_stability_of_lip {q : ℝ → ℝ} {ε P Lq : ℝ} (k : ℕ)
    (hε : 0 < ε) (hεP : ε < P) (hLq : 0 ≤ Lq)
    (hq_cont : ContinuousOn q (Icc ε P)) (hq_pos : ∀ w ∈ Icc ε P, 0 < q w)
    (hq_lip : ∀ w₁ ∈ Icc ε P, ∀ w₂ ∈ Icc ε P, |q w₁ - q w₂| ≤ Lq * |w₁ - w₂|)
    {Mk : ℝ} (hMk : 0 ≤ Mk) (hA_lip : ∀ s₁ s₂ u : ℝ, ε ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ u → u ≤ P →
      |abelCosKern q k s₁ u - abelCosKern q k s₂ u| ≤ Mk * (s₂ - s₁)) :
    ∀ (H : ℝ → ℝ) (G L η h : ℝ), ContinuousOn H (Icc ε P) →
      (∀ u ∈ Icc ε P, |H u| ≤ G) →
      (∀ u ∈ Icc ε P, ∀ v ∈ Icc ε P, |H u - H v| ≤ L * |u - v|) →
      (∀ p ∈ Ioo ε P,
        |∫ u in Ioo p P, (Real.cos ((k : ℝ) * psiKern q p u) / √(u ^ 2 - p ^ 2)) * H u| ≤ η) →
      0 < h → h ≤ P - ε →
      ∀ s ∈ Icc ε P, |H s| ≤
        (4 * η * P / (π * h) + (Mk * G + L) * h) * Real.exp ((Mk + 1) * (P - ε)) := by
  intro H G L η h hH hG hL hdata hh hhP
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

/-- The bookkeeping of the per-mode constants: `K e^{(k² A₀ + 1) c} · 4P` and
`K e^{(k² A₀ + 1) c} · 2π max X (k² A₀ Y + Lw)` are both at most
`K e^c (4P + 2π (X + A₀ Y + Lw)) e^{(A₀ c + 1) k²}`. -/
theorem mode_const_le {K P X Y Lw A₀ c : ℝ} (k : ℕ) (hK : 0 ≤ K) (hP : 0 ≤ P) (hX : 0 ≤ X)
    (hY : 0 ≤ Y) (hLw : 0 ≤ Lw) (hA₀ : 0 ≤ A₀) :
    K * Real.exp (((k : ℝ) ^ 2 * A₀ + 1) * c) * (4 * P) ≤
        K * Real.exp c * (4 * P + 2 * π * (X + A₀ * Y + Lw)) *
          Real.exp ((A₀ * c + 1) * (k : ℝ) ^ 2) ∧
      K * Real.exp (((k : ℝ) ^ 2 * A₀ + 1) * c) * (2 * π * max X ((k : ℝ) ^ 2 * A₀ * Y + Lw)) ≤
        K * Real.exp c * (4 * P + 2 * π * (X + A₀ * Y + Lw)) *
          Real.exp ((A₀ * c + 1) * (k : ℝ) ^ 2) := by
  set W := X + A₀ * Y + Lw with hW
  have hW0 : 0 ≤ W := by positivity
  have hk2 := sq_nonneg (k : ℝ)
  have hpi := pi_pos
  have hEx : Real.exp (((k : ℝ) ^ 2 * A₀ + 1) * c) =
      Real.exp c * Real.exp (A₀ * c * (k : ℝ) ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hE₁D : Real.exp (A₀ * c * (k : ℝ) ^ 2) ≤ Real.exp ((A₀ * c + 1) * (k : ℝ) ^ 2) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hED' : Real.exp (A₀ * c * (k : ℝ) ^ 2) * Real.exp ((k : ℝ) ^ 2) =
      Real.exp ((A₀ * c + 1) * (k : ℝ) ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hk1 : (k : ℝ) ^ 2 + 1 ≤ Real.exp ((k : ℝ) ^ 2) := by
    linarith [Real.add_one_le_exp ((k : ℝ) ^ 2)]
  have hmax : max X ((k : ℝ) ^ 2 * A₀ * Y + Lw) ≤ W * Real.exp ((k : ℝ) ^ 2) := by
    have h1 : A₀ * Y ≤ W := by rw [hW]; linarith
    have h3 : Lw ≤ W := by rw [hW]; linarith [mul_nonneg hA₀ hY]
    have h4 : X ≤ W := by rw [hW]; linarith [mul_nonneg hA₀ hY]
    have h6 : W * ((k : ℝ) ^ 2 + 1) ≤ W * Real.exp ((k : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hk1 hW0
    refine max_le ?_ ?_
    · have h5 : 0 ≤ W * (k : ℝ) ^ 2 := mul_nonneg hW0 hk2
      nlinarith
    · have h2 := mul_le_mul_of_nonneg_left h1 hk2
      nlinarith
  have hea := (Real.exp_pos c).le
  have hE₁0 := (Real.exp_pos (A₀ * c * (k : ℝ) ^ 2)).le
  rw [hEx]
  constructor
  · calc K * (Real.exp c * Real.exp (A₀ * c * (k : ℝ) ^ 2)) * (4 * P) ≤
          K * (Real.exp c * Real.exp ((A₀ * c + 1) * (k : ℝ) ^ 2)) * (4 * P + 2 * π * W) := by
          gcongr; nlinarith
      _ = _ := by ring
  · rw [← hED']
    calc K * (Real.exp c * Real.exp (A₀ * c * (k : ℝ) ^ 2)) * (2 * π * max X
          ((k : ℝ) ^ 2 * A₀ * Y + Lw)) ≤ K * (Real.exp c * Real.exp (A₀ * c * (k : ℝ) ^ 2)) *
          (2 * π * (W * Real.exp ((k : ℝ) ^ 2))) := by gcongr
      _ ≤ K * (Real.exp c * Real.exp (A₀ * c * (k : ℝ) ^ 2)) *
          ((4 * P + 2 * π * W) * Real.exp ((k : ℝ) ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have := mul_nonneg hP (Real.exp_pos ((k : ℝ) ^ 2)).le
          nlinarith
      _ = _ := by ring

/-! ## Per-mode stability with the `k`-dependence of the constants explicit -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- **Per-mode stability, constants explicit in `k`.** As `curved_herglotz_xray_mode_stability`,
but with constants `B ≥ 0`, `D ≥ 0`, `h₀ > 0` chosen before the mode `k` and the plane: the
`k`-th mode satisfies `|planeMode f e₁ e₂ k isSin r| ≤ B e^{D k²} (δ/η + (L + G) η)`. -/
theorem curved_herglotz_xray_mode_stability_uniform {n : ℝ → ℝ} {R r₀ : ℝ} (hR : 0 < R)
    (h : IsC2SimpleHerglotzRadial n R) (hr₀ : r₀ ∈ Ioo 0 R) :
    ∃ B D h₀ : ℝ, 0 ≤ B ∧ 0 ≤ D ∧ 0 < h₀ ∧ ∀ (k : ℕ) (isSin : Bool),
      ∀ (e₁ e₂ : V), ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
      ∀ (f : V → ℝ) (G L δ : ℝ), ContinuousOn f (Metric.closedBall 0 R) →
        (∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → |f x| ≤ G) →
        (∀ x y : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R → |f x - f y| ≤ L * ‖x - y‖) →
        (∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
          ∀ c : AdmissibleRadialCurve R x y, radialLen n c.γ c.γ' = radialBdryDist n R x y →
            |geodesicXRayIntegral n f c.γ c.γ'| ≤ δ) → 0 ≤ δ →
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
  obtain ⟨A₀, hA₀, hAlip⟩ := abelCosKern_lipschitz_fst_sq ha0 haP.le hLq hqc hq_pos hq_lip'
  set K := Qmax / a ^ 2
  have hQmax0 : 0 < Qmax := hqmin.trans_le (hq_lo umax humax)
  have hK0 : 0 ≤ K := by positivity
  have hP0 : 0 < P := ha0.trans haP
  have hX0 : 0 ≤ P ^ 2 / qmin * m⁻¹ :=
    mul_nonneg (div_nonneg (sq_nonneg _) hqmin.le) (inv_nonneg.2 hm0.le)
  have hY0 : 0 ≤ P ^ 2 / qmin := div_nonneg (sq_nonneg _) hqmin.le
  have hLw0 : 0 ≤ Lw := by positivity
  have hW0 : 0 ≤ P ^ 2 / qmin * m⁻¹ + A₀ * (P ^ 2 / qmin) + Lw := by positivity
  refine ⟨K * Real.exp (P - a) *
      (4 * P + 2 * π * (P ^ 2 / qmin * m⁻¹ + A₀ * (P ^ 2 / qmin) + Lw)),
    A₀ * (P - a) + 1, P - a, by positivity,
    add_nonneg (mul_nonneg hA₀ (by linarith)) zero_le_one, by linarith, ?_⟩
  intro k isSin e₁ e₂ he₁ he₂ he₁₂ f G L δ hf hG hL hdata hδ0 η hη r hr
  set Mk : ℝ := (k : ℝ) ^ 2 * A₀ with hMkdef
  have hMk : 0 ≤ Mk := by positivity
  have hvolt := volterra_abel_cos_stability_of_lip k ha0 haP hLq hqc hq_pos hq_lip' hMk (hAlip k)
  set Ex := Real.exp ((Mk + 1) * (P - a))
  set M := 2 * π * max (P ^ 2 / qmin * m⁻¹) (Mk * (P ^ 2 / qmin) + Lw)
  have hEx0 : 0 ≤ Ex := (Real.exp_pos _).le
  have hM0 : 0 ≤ M := mul_nonneg (by positivity) (le_max_of_le_left hX0)
  have hfinal : 0 ≤ L + G ∧ |planeMode f e₁ e₂ k isSin r| ≤
      K * Ex * (4 * P) * δ / η + K * Ex * M * (L + G) * η := by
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
  obtain ⟨hS0, hfin⟩ := hfinal
  obtain ⟨hC1, hC2⟩ := mode_const_le (c := P - a) k hK0 hP0.le hX0 hY0 hLw0 hA₀
  refine hfin.trans (add_le_add ?_ ?_)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC1 hδ0) hη.1.le
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2 hS0) hη.1.le


/-- **Hölder-`1/2` per-mode estimate, constants explicit in `k`.** With `S = L + G > 0` and
`0 ≤ δ ≤ h₀² S`: `|planeMode f e₁ e₂ k isSin r| ≤ 2 B e^{D k²} √(δ S)` on `[r₀, R]`, with `B`,
`D`, `h₀` chosen before `k` and the plane. -/
theorem curved_herglotz_xray_mode_holder_uniform {n : ℝ → ℝ} {R r₀ : ℝ} (hR : 0 < R)
    (h : IsC2SimpleHerglotzRadial n R) (hr₀ : r₀ ∈ Ioo 0 R) :
    ∃ B D h₀ : ℝ, 0 ≤ B ∧ 0 ≤ D ∧ 0 < h₀ ∧ ∀ (k : ℕ) (isSin : Bool),
      ∀ (e₁ e₂ : V), ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
      ∀ (f : V → ℝ) (G L δ : ℝ), ContinuousOn f (Metric.closedBall 0 R) →
        (∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → |f x| ≤ G) →
        (∀ x y : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R → |f x - f y| ≤ L * ‖x - y‖) →
        (∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
          ∀ c : AdmissibleRadialCurve R x y, radialLen n c.γ c.γ' = radialBdryDist n R x y →
            |geodesicXRayIntegral n f c.γ c.γ'| ≤ δ) →
        0 < L + G → 0 ≤ δ → δ ≤ h₀ ^ 2 * (L + G) →
        ∀ r ∈ Icc r₀ R, |planeMode f e₁ e₂ k isSin r| ≤
          2 * B * Real.exp (D * (k : ℝ) ^ 2) * √(δ * (L + G)) := by
  obtain ⟨B, D, h₀, hB, hD, hh₀, hmain0⟩ :=
    curved_herglotz_xray_mode_stability_uniform (V := V) hR h hr₀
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


/-! ## Sources of angular approximation order `σ` -/

omit [CompleteSpace V] in
/-- Integrals of a trigonometric polynomial of degree `≤ K` against `cos (k ·)` and `sin (k ·)`
over `[0, 2π]`, `k ≤ K`. -/
theorem integral_trigPoly_mul {K k : ℕ} (a b : ℕ → ℝ) (hk : k ≤ K) :
    (∫ x in (0 : ℝ)..2 * π, (∑ j ∈ range (K + 1),
        (a j * Real.cos ((j : ℝ) * x) + b j * Real.sin ((j : ℝ) * x))) * Real.cos ((k : ℝ) * x)) =
      (if k = 0 then 2 * π else π) * a k ∧
    (∫ x in (0 : ℝ)..2 * π, (∑ j ∈ range (K + 1),
        (a j * Real.cos ((j : ℝ) * x) + b j * Real.sin ((j : ℝ) * x))) * Real.sin ((k : ℝ) * x)) =
      (if k = 0 then 0 else π) * b k := by
  have hkm : k ∈ range (K + 1) := mem_range.2 (by omega)
  have hint : ∀ (g : ℝ → ℝ), Continuous g → ∀ j : ℕ, IntervalIntegrable
      (fun x => (a j * Real.cos ((j : ℝ) * x) + b j * Real.sin ((j : ℝ) * x)) * g x)
      volume 0 (2 * π) := fun g hg j => by
    apply Continuous.intervalIntegrable; fun_prop
  constructor
  · have hterm : ∀ j : ℕ, ∫ x in (0 : ℝ)..2 * π,
        (a j * Real.cos ((j : ℝ) * x) + b j * Real.sin ((j : ℝ) * x)) * Real.cos ((k : ℝ) * x) =
        if j = k then a j * (if k = 0 then 2 * π else π) else 0 := fun j => by
      simp_rw [add_mul, mul_assoc]
      rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_cos_mul_cos_nat, integral_sin_mul_cos_nat]
      split_ifs <;> ring
    simp_rw [Finset.sum_mul]
    rw [intervalIntegral.integral_finsetSum fun j _ => hint _ (by fun_prop) j]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' _ _ _, ite_eq_left_iff.mpr (fun h => absurd hkm h), mul_comm]
  · have hterm : ∀ j : ℕ, ∫ x in (0 : ℝ)..2 * π,
        (a j * Real.cos ((j : ℝ) * x) + b j * Real.sin ((j : ℝ) * x)) * Real.sin ((k : ℝ) * x) =
        if j = k then b j * (if k = 0 then 0 else π) else 0 := fun j => by
      simp_rw [add_mul, mul_assoc]
      have hcs : ∫ x in (0 : ℝ)..2 * π, Real.cos ((j : ℝ) * x) * Real.sin ((k : ℝ) * x) = 0 := by
        simp_rw [mul_comm (Real.cos _)]; exact integral_sin_mul_cos_nat k j
      rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, hcs, integral_sin_mul_sin_nat]
      split_ifs <;> ring
    simp_rw [Finset.sum_mul]
    rw [intervalIntegral.integral_finsetSum fun j _ => hint _ (by fun_prop) j]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' _ _ _, ite_eq_left_iff.mpr (fun h => absurd hkm h), mul_comm]

omit [CompleteSpace V] in
/-- If, on a circle, `f` is within `e` of a trigonometric polynomial of degree `≤ K`, then
`|f| ≤ Σ_{k ≤ K} (|cos-mode k| + |sin-mode k|)/π + (4K + 5) e` there. -/
theorem abs_le_of_trig_approx {f : V → ℝ} {e₁ e₂ : V} {r e : ℝ} {K : ℕ} {a b : ℕ → ℝ}
    (hcont : Continuous fun φ : ℝ => f (r • (Real.cos φ • e₁ + Real.sin φ • e₂)))
    (happ : ∀ φ : ℝ, |f (r • (Real.cos φ • e₁ + Real.sin φ • e₂)) -
      ∑ j ∈ range (K + 1), (a j * Real.cos ((j : ℝ) * φ) + b j * Real.sin ((j : ℝ) * φ))| ≤ e)
    (φ : ℝ) :
    |f (r • (Real.cos φ • e₁ + Real.sin φ • e₂))| ≤
      ∑ j ∈ range (K + 1), (|planeMode f e₁ e₂ j false r| + |planeMode f e₁ e₂ j true r|) / π +
        (4 * K + 5) * e := by
  set T : ℝ → ℝ := fun x => ∑ j ∈ range (K + 1),
    (a j * Real.cos ((j : ℝ) * x) + b j * Real.sin ((j : ℝ) * x)) with hT
  set g : ℝ → ℝ := fun x => f (r • (Real.cos x • e₁ + Real.sin x • e₂)) with hg
  have he : 0 ≤ e := (abs_nonneg _).trans (happ 0)
  have hpi := pi_pos
  have hTc : Continuous T := by rw [hT]; fun_prop
  -- each mode of `f` is the mode of `T` up to `2π e`
  have hsplit : ∀ (w : ℝ → ℝ), Continuous w → (∀ x, |w x| ≤ 1) →
      |(∫ x in (0 : ℝ)..2 * π, g x * w x) - ∫ x in (0 : ℝ)..2 * π, T x * w x| ≤ 2 * π * e := by
    intro w hw hw1
    rw [← intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    have hb : ∀ x ∈ Set.uIoc (0 : ℝ) (2 * π), ‖g x * w x - T x * w x‖ ≤ e := by
      intro x _
      rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hw1 x)).trans (happ x)
    have := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at this
    linarith
  have hcoef : ∀ j ∈ range (K + 1), |a j| + |b j * Real.sin ((j : ℝ) * φ)| ≤
      (|planeMode f e₁ e₂ j false r| + |planeMode f e₁ e₂ j true r|) / π + 4 * e := by
    intro j hj
    have hjK : j ≤ K := by have := mem_range.1 hj; omega
    obtain ⟨hc, hs⟩ := integral_trigPoly_mul a b hjK
    have h1 := hsplit (fun x => Real.cos ((j : ℝ) * x)) (by fun_prop)
      (fun x => Real.abs_cos_le_one _)
    have h2 := hsplit (fun x => Real.sin ((j : ℝ) * x)) (by fun_prop)
      (fun x => Real.abs_sin_le_one _)
    have hmc : planeMode f e₁ e₂ j false r = ∫ x in (0 : ℝ)..2 * π, g x * Real.cos ((j : ℝ) * x) :=
      by simp [planeMode, hg]
    have hms : planeMode f e₁ e₂ j true r = ∫ x in (0 : ℝ)..2 * π, g x * Real.sin ((j : ℝ) * x) :=
      by simp [planeMode, hg]
    rw [← hmc, hT, hc] at h1
    rw [← hms, hT, hs] at h2
    have ha : |a j| ≤ (|planeMode f e₁ e₂ j false r| + 2 * π * e) / π := by
      rw [le_div_iff₀ hpi]
      have h3 := abs_sub_abs_le_abs_sub (planeMode f e₁ e₂ j false r)
        ((if j = 0 then 2 * π else π) * a j)
      rw [abs_sub_comm] at h3
      have h4 : π * |a j| ≤ |(if j = 0 then 2 * π else π) * a j| := by
        rw [abs_mul]
        split_ifs
        · rw [abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]; nlinarith [abs_nonneg (a j)]
        · rw [abs_of_pos hpi]
      have h5 := abs_sub_abs_le_abs_sub ((if j = 0 then 2 * π else π) * a j)
        (planeMode f e₁ e₂ j false r)
      rw [abs_sub_comm] at h5
      nlinarith [abs_nonneg (a j)]
    have hb' : |b j * Real.sin ((j : ℝ) * φ)| ≤ (|planeMode f e₁ e₂ j true r| + 2 * π * e) / π := by
      rcases Nat.eq_zero_or_pos j with hj0 | hj0
      · subst hj0
        simp only [CharP.cast_eq_zero, zero_mul, Real.sin_zero, mul_zero, abs_zero]
        positivity
      · have hj0' : j ≠ 0 := hj0.ne'
        simp only [hj0', ↓reduceIte] at h2
        rw [le_div_iff₀ hpi, abs_mul]
        have h5 := abs_sub_abs_le_abs_sub (π * b j) (planeMode f e₁ e₂ j true r)
        rw [abs_sub_comm] at h5
        have h6 : |b j| * |Real.sin ((j : ℝ) * φ)| ≤ |b j| :=
          mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
        rw [abs_mul, abs_of_pos hpi] at h5
        nlinarith [abs_nonneg (b j)]
    have e4 : (|planeMode f e₁ e₂ j false r| + 2 * π * e) / π +
        (|planeMode f e₁ e₂ j true r| + 2 * π * e) / π =
        (|planeMode f e₁ e₂ j false r| + |planeMode f e₁ e₂ j true r|) / π + 4 * e := by
      field_simp; ring
    linarith
  have hTφ : |T φ| ≤ ∑ j ∈ range (K + 1),
      ((|planeMode f e₁ e₂ j false r| + |planeMode f e₁ e₂ j true r|) / π + 4 * e) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    refine (abs_add_le _ _).trans ((add_le_add ?_ le_rfl).trans (hcoef j hj))
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  rw [Finset.sum_add_distrib, Finset.sum_const, card_range, nsmul_eq_mul] at hTφ
  have hfT := happ φ
  have : |g φ| ≤ |T φ| + e := by
    have := abs_sub_abs_le_abs_sub (g φ) (T φ); simp only [hg, hT] at this ⊢; linarith
  simp only [hg] at this
  push_cast at hTφ
  nlinarith


/-- `f` has angular approximation order `σ` with constant `A` on the shell `r₀ ≤ ‖x‖ ≤ R`: on every
circle of radius `r ∈ [r₀, R]` in every plane through the origin and for every `K`, `f` is within
`A (K + 1)^{-σ}` (sup norm in the angle) of some trigonometric polynomial of degree `≤ K`. This is
the Jackson-type smoothness class in the angle. (By Jackson's theorem it holds for sources that
are `C^m` in the angle, uniformly over the circles of the shell, with `m > σ`; that implication is
not formalized here.) -/
def HasAngularJacksonBound (f : V → ℝ) (A σ r₀ R : ℝ) : Prop :=
  ∀ e₁ e₂ : V, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 → ∀ r ∈ Icc r₀ R, ∀ K : ℕ,
    ∃ a b : ℕ → ℝ, ∀ φ : ℝ, |f (r • (Real.cos φ • e₁ + Real.sin φ • e₂)) -
      ∑ j ∈ range (K + 1), (a j * Real.cos ((j : ℝ) * φ) + b j * Real.sin ((j : ℝ) * φ))| ≤
        A * ((K : ℝ) + 1) ^ (-σ)

/-- **Truncation estimate.** For a simple Herglotz radial medium and `0 < r₀ < R` there are
`C, D ≥ 0`, `h₀ > 0` depending only on `n`, `R`, `r₀` such that every source `f` continuous on
the ball, bounded by `G` and `L`-Lipschitz on the shell, with angular approximation order
`A (K + 1)^{-σ}` and X-ray data at most `δ` on all minimizing curves (`S = L + G > 0`,
`0 ≤ δ ≤ h₀² S`), satisfies, on every circle of radius `r ∈ [r₀, R]` in every plane through the
origin and for EVERY cut-off `K`,
`|f| ≤ C (K + 1) e^{D K²} √(δ S) + 5 A (K + 1)^{1 - σ}`. -/
theorem curved_herglotz_xray_angular_approx_bound {n : ℝ → ℝ} {R r₀ : ℝ} (hR : 0 < R)
    (h : IsC2SimpleHerglotzRadial n R) (hr₀ : r₀ ∈ Ioo 0 R) :
    ∃ C D h₀ : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ 0 < h₀ ∧
      ∀ (f : V → ℝ) (G L A σ δ : ℝ), ContinuousOn f (Metric.closedBall 0 R) →
        (∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → |f x| ≤ G) →
        (∀ x y : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R → |f x - f y| ≤ L * ‖x - y‖) →
        HasAngularJacksonBound f A σ r₀ R →
        (∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
          ∀ c : AdmissibleRadialCurve R x y, radialLen n c.γ c.γ' = radialBdryDist n R x y →
            |geodesicXRayIntegral n f c.γ c.γ'| ≤ δ) →
        0 < L + G → 0 ≤ δ → δ ≤ h₀ ^ 2 * (L + G) →
        ∀ (e₁ e₂ : V), ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
        ∀ r ∈ Icc r₀ R, ∀ (φ : ℝ) (K : ℕ),
          |f (r • (Real.cos φ • e₁ + Real.sin φ • e₂))| ≤
            C * ((K : ℝ) + 1) * Real.exp (D * (K : ℝ) ^ 2) * √(δ * (L + G)) +
              5 * A * ((K : ℝ) + 1) ^ (1 - σ) := by
  obtain ⟨B, D, h₀, hB, hD, hh₀, hmain⟩ :=
    curved_herglotz_xray_mode_holder_uniform (V := V) hR h hr₀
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


/-- **Uniform stability for sources of angular approximation order `σ > 1`.** For a simple
Herglotz radial medium, `0 < r₀ < R`, bounds `G`, `L` (`L + G > 0`), a tail constant `A` and
`σ > 1`: for every `ε > 0` there is `δ₀ > 0` such that every source `f` continuous on the ball,
bounded by `G` and `L`-Lipschitz on the shell, with angular approximation error `A (K + 1)^{-σ}` and
X-ray data at most `δ ≤ δ₀` on all minimizing curves satisfies `|f| ≤ ε` on every circle of
radius `r ∈ [r₀, R]` in every plane through the origin. (From the truncation estimate the
modulus is only logarithmic in `δ`; no explicit rate is stated. The restriction `σ > 1`, rather
than `σ > 0`, comes from this argument: `abs_le_of_trig_approx` loses a factor `4K + 5`.) -/
theorem curved_herglotz_xray_angular_approx_stability {n : ℝ → ℝ} {R r₀ : ℝ} (hR : 0 < R)
    (h : IsC2SimpleHerglotzRadial n R) (hr₀ : r₀ ∈ Ioo 0 R) (G L A σ : ℝ) (hσ : 1 < σ)
    (hS : 0 < L + G) :
    ∀ ε > 0, ∃ δ₀ > 0, ∀ (f : V → ℝ) (δ : ℝ), ContinuousOn f (Metric.closedBall 0 R) →
        (∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → |f x| ≤ G) →
        (∀ x y : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R → |f x - f y| ≤ L * ‖x - y‖) →
        HasAngularJacksonBound f A σ r₀ R →
        (∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
          ∀ c : AdmissibleRadialCurve R x y, radialLen n c.γ c.γ' = radialBdryDist n R x y →
            |geodesicXRayIntegral n f c.γ c.γ'| ≤ δ) →
        0 ≤ δ → δ ≤ δ₀ →
        ∀ (e₁ e₂ : V), ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
        ∀ r ∈ Icc r₀ R, ∀ φ : ℝ, |f (r • (Real.cos φ • e₁ + Real.sin φ • e₂))| ≤ ε := by
  obtain ⟨C, D, h₀, hC, hD, hh₀, hmain⟩ :=
    curved_herglotz_xray_angular_approx_bound (V := V) hR h hr₀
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
hypotheses of `curved_herglotz_xray_angular_approx_stability`, `|f x| ≤ ε` for every `x` in the
shell `r₀ ≤ ‖x‖ ≤ R`. -/
theorem curved_herglotz_xray_angular_approx_stability_shell [FiniteDimensional ℝ V]
    (hV : 2 ≤ Module.finrank ℝ V) {n : ℝ → ℝ} {R r₀ : ℝ} (hR : 0 < R)
    (h : IsC2SimpleHerglotzRadial n R) (hr₀ : r₀ ∈ Ioo 0 R) (G L A σ : ℝ) (hσ : 1 < σ)
    (hS : 0 < L + G) :
    ∀ ε > 0, ∃ δ₀ > 0, ∀ (f : V → ℝ) (δ : ℝ), ContinuousOn f (Metric.closedBall 0 R) →
        (∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → |f x| ≤ G) →
        (∀ x y : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R → |f x - f y| ≤ L * ‖x - y‖) →
        HasAngularJacksonBound f A σ r₀ R →
        (∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
          ∀ c : AdmissibleRadialCurve R x y, radialLen n c.γ c.γ' = radialBdryDist n R x y →
            |geodesicXRayIntegral n f c.γ c.γ'| ≤ δ) →
        0 ≤ δ → δ ≤ δ₀ → ∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → |f x| ≤ ε := by
  intro ε hε
  obtain ⟨δ₀, hδ₀, hmain⟩ :=
    curved_herglotz_xray_angular_approx_stability (V := V) hR h hr₀ G L A σ hσ hS ε hε
  refine ⟨δ₀, hδ₀, ?_⟩
  intro f δ hfc hG hL htail hdata hδ hδδ x hx1 hx2
  have hx0 : ‖x‖ ≠ 0 := (hr₀.1.trans_le hx1).ne'
  have he₁ : ‖‖x‖⁻¹ • x‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0]
  obtain ⟨e₂, he₂, he₁₂⟩ := exists_orthonormal_partner hV he₁
  have hb := hmain f δ hfc hG hL htail hdata hδ hδδ _ e₂ he₁ he₂ he₁₂ ‖x‖ ⟨hx1, hx2⟩ 0
  rwa [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, smul_smul,
    mul_inv_cancel₀ hx0, one_smul] at hb


omit [CompleteSpace V] in
/-- **The class is not empty: every source of finite angular degree is in it.** A source of
angular degree `≤ D` bounded by `G` on the shell has angular approximation error
`G (D + 1)^σ (K + 1)^{-σ}` for every `σ ≥ 0` (take the source itself for `K ≥ D` and `0` for
`K < D`). -/
theorem hasAngularJacksonBound_of_degree {f : V → ℝ} {D : ℕ} {r₀ R G σ : ℝ} (hr₀ : 0 ≤ r₀)
    (hσ : 0 ≤ σ) (hdeg : HasAngularDegreeLE f D r₀ R)
    (hG : ∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → |f x| ≤ G) :
    HasAngularJacksonBound f (G * ((D : ℝ) + 1) ^ σ) σ r₀ R := by
  intro e₁ e₂ he₁ he₂ he₁₂ r hr K
  obtain ⟨a, b, hab⟩ := hdeg e₁ e₂ he₁ he₂ he₁₂ r hr
  have hnorm : ∀ φ : ℝ, ‖r • (Real.cos φ • e₁ + Real.sin φ • e₂)‖ = r := fun φ => by
    rw [norm_smul, norm_cos_smul_add_sin_smul he₁ he₂ he₁₂, mul_one,
      Real.norm_of_nonneg (hr₀.trans hr.1)]
  have hGφ : ∀ φ : ℝ, |f (r • (Real.cos φ • e₁ + Real.sin φ • e₂))| ≤ G := fun φ =>
    hG _ (by rw [hnorm]; exact hr.1) (by rw [hnorm]; exact hr.2)
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hGφ 0)
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hrp : 0 < ((K : ℝ) + 1) ^ (-σ) := Real.rpow_pos_of_pos hK1 _
  by_cases hDK : D ≤ K
  · refine ⟨fun j => if j ≤ D then a j else 0, fun j => if j ≤ D then b j else 0,
      fun φ => ?_⟩
    have hsum : ∑ j ∈ range (K + 1), ((if j ≤ D then a j else 0) * Real.cos ((j : ℝ) * φ) +
        (if j ≤ D then b j else 0) * Real.sin ((j : ℝ) * φ)) =
        ∑ j ∈ range (D + 1), (a j * Real.cos ((j : ℝ) * φ) + b j * Real.sin ((j : ℝ) * φ)) := by
      have e1 : ∀ j, ((if j ≤ D then a j else 0) * Real.cos ((j : ℝ) * φ) +
          (if j ≤ D then b j else 0) * Real.sin ((j : ℝ) * φ)) =
          if j ≤ D then a j * Real.cos ((j : ℝ) * φ) + b j * Real.sin ((j : ℝ) * φ) else 0 :=
        fun j => by split_ifs <;> ring
      simp_rw [e1]
      rw [← Finset.sum_filter]
      congr 1
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hsum, ← hab φ, sub_self, abs_zero]
    positivity
  · refine ⟨fun _ => 0, fun _ => 0, fun φ => ?_⟩
    simp only [zero_mul, add_zero, sum_const_zero, sub_zero]
    have hKD : (K : ℝ) + 1 ≤ (D : ℝ) + 1 := by
      have : K ≤ D := by omega
      exact_mod_cast Nat.succ_le_succ this
    have h1 : ((K : ℝ) + 1) ^ σ ≤ ((D : ℝ) + 1) ^ σ :=
      Real.rpow_le_rpow hK1.le hKD hσ
    have h2 : ((D : ℝ) + 1) ^ σ * ((K : ℝ) + 1) ^ (-σ) ≥ 1 := by
      rw [Real.rpow_neg hK1.le, ge_iff_le, ← div_eq_mul_inv,
        le_div_iff₀ (Real.rpow_pos_of_pos hK1 _), one_mul]
      exact h1
    calc |f (r • (Real.cos φ • e₁ + Real.sin φ • e₂))| ≤ G := hGφ φ
      _ ≤ G * (((D : ℝ) + 1) ^ σ * ((K : ℝ) + 1) ^ (-σ)) := le_mul_of_one_le_right hG0 h2
      _ = G * ((D : ℝ) + 1) ^ σ * ((K : ℝ) + 1) ^ (-σ) := by ring

/-- **Concrete strongly curved instance in `ℝ³`**: `n(r) = 1 + 10 r²`, sources with angular
approximation order `σ > 1`, uniform stability on the whole shell. -/
theorem quadIndex_xray_angular_approx_stability_example {R r₀ : ℝ} (hR : 0 < R)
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
            |geodesicXRayIntegral (quadIndex 1 10) f c.γ c.γ'| ≤ δ) →
        0 ≤ δ → δ ≤ δ₀ →
        ∀ x : EuclideanSpace ℝ (Fin 3), r₀ ≤ ‖x‖ → ‖x‖ ≤ R → |f x| ≤ ε :=
  curved_herglotz_xray_angular_approx_stability_shell (by simp) hR
    (quadIndex_isC2SimpleHerglotzRadial (c₀ := 1) (c₁ := 10) hR one_pos (by norm_num)) hr₀
    G L A σ hσ hS


/-! ## A source of infinite angular degree in the class: `x ↦ exp ⟪x, v⟫` -/

/-- The functions `φ ↦ cos (j φ)`, `φ ↦ sin (j φ)` with `j ≤ K`. -/
def trigGen (K : ℕ) : Set (ℝ → ℝ) :=
  {g | ∃ j ≤ K, g = (fun φ => Real.cos ((j : ℝ) * φ)) ∨ g = (fun φ => Real.sin ((j : ℝ) * φ))}

/-- Trigonometric polynomials of degree `≤ K`, as a subspace of `ℝ → ℝ`. -/
def trigSpan (K : ℕ) : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ (trigGen K)

theorem trigSpan_mono {K K' : ℕ} (h : K ≤ K') : trigSpan K ≤ trigSpan K' :=
  Submodule.span_mono fun _ ⟨j, hj, hg⟩ => ⟨j, hj.trans h, hg⟩

theorem cos_mem_trigSpan {j K : ℕ} (h : j ≤ K) :
    (fun φ : ℝ => Real.cos ((j : ℝ) * φ)) ∈ trigSpan K :=
  Submodule.subset_span ⟨j, h, Or.inl rfl⟩

theorem sin_mem_trigSpan {j K : ℕ} (h : j ≤ K) :
    (fun φ : ℝ => Real.sin ((j : ℝ) * φ)) ∈ trigSpan K :=
  Submodule.subset_span ⟨j, h, Or.inr rfl⟩

/-- A member of `trigSpan K` is `Σ_{j ≤ K} (a_j cos (j φ) + b_j sin (j φ))`. -/
theorem exists_coeffs_of_mem_trigSpan {K : ℕ} {T : ℝ → ℝ} (hT : T ∈ trigSpan K) :
    ∃ a b : ℕ → ℝ, ∀ φ : ℝ, T φ =
      ∑ j ∈ range (K + 1), (a j * Real.cos ((j : ℝ) * φ) + b j * Real.sin ((j : ℝ) * φ)) := by
  induction hT using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨j, hj, rfl | rfl⟩ := hg
    · refine ⟨fun i => if i = j then 1 else 0, fun _ => 0, fun φ => ?_⟩
      have hjm : j ∈ range (K + 1) := mem_range.2 (by omega)
      simp only [ite_mul, one_mul, zero_mul, add_zero]
      rw [Finset.sum_ite_eq' _ _ _, ite_eq_left hjm]
    · refine ⟨fun _ => 0, fun i => if i = j then 1 else 0, fun φ => ?_⟩
      have hjm : j ∈ range (K + 1) := mem_range.2 (by omega)
      simp only [ite_mul, one_mul, zero_mul, zero_add]
      rw [Finset.sum_ite_eq' _ _ _, ite_eq_left hjm]
  | zero => exact ⟨fun _ => 0, fun _ => 0, fun φ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, hab⟩ := hx
    obtain ⟨a', b', hab'⟩ := hy
    refine ⟨a + a', b + b', fun φ => ?_⟩
    rw [Pi.add_apply, hab, hab', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply]; ring
  | smul t x _ hx =>
    obtain ⟨a, b, hab⟩ := hx
    refine ⟨t • a, t • b, fun φ => ?_⟩
    rw [Pi.smul_apply, hab, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem cos_sub_mem_trigSpan (p q : ℕ) :
    (fun φ : ℝ => Real.cos (((p : ℝ) - q) * φ)) ∈ trigSpan (p + q) := by
  rcases le_total p q with h | h
  · convert cos_mem_trigSpan (K := p + q) (j := q - p) (by omega) using 1
    funext φ
    rw [Nat.cast_sub h, show ((p : ℝ) - q) * φ = -(((q : ℝ) - p) * φ) by ring, Real.cos_neg]
  · convert cos_mem_trigSpan (K := p + q) (j := p - q) (by omega) using 1
    funext φ
    rw [Nat.cast_sub h]

theorem sin_sub_mem_trigSpan (p q : ℕ) :
    (fun φ : ℝ => Real.sin (((p : ℝ) - q) * φ)) ∈ trigSpan (p + q) := by
  rcases le_total p q with h | h
  · have hm := Submodule.neg_mem _ (sin_mem_trigSpan (K := p + q) (j := q - p) (by omega))
    convert hm using 1
    funext φ
    rw [Pi.neg_apply, Nat.cast_sub h,
      show ((p : ℝ) - q) * φ = -(((q : ℝ) - p) * φ) by ring, Real.sin_neg]
  · convert sin_mem_trigSpan (K := p + q) (j := p - q) (by omega) using 1
    funext φ
    rw [Nat.cast_sub h]

open Pointwise in
/-- The product of trigonometric polynomials of degrees `≤ j` and `≤ m` has degree `≤ j + m`. -/
theorem mul_mem_trigSpan {j m : ℕ} {T₁ T₂ : ℝ → ℝ} (h₁ : T₁ ∈ trigSpan j)
    (h₂ : T₂ ∈ trigSpan m) : T₁ * T₂ ∈ trigSpan (j + m) := by
  have hm : T₁ * T₂ ∈ trigSpan j * trigSpan m := Submodule.mul_mem_mul h₁ h₂
  rw [trigSpan, trigSpan, Submodule.span_mul_span] at hm
  refine (Submodule.span_le.2 ?_) hm
  rintro _ ⟨g₁, ⟨p, hp, hg₁⟩, g₂, ⟨q, hq, hg₂⟩, rfl⟩
  have hpq : p + q ≤ j + m := by omega
  have hc := trigSpan_mono hpq (cos_mem_trigSpan (j := p + q) (K := p + q) le_rfl)
  have hs := trigSpan_mono hpq (sin_mem_trigSpan (j := p + q) (K := p + q) le_rfl)
  have hcd := trigSpan_mono hpq (cos_sub_mem_trigSpan p q)
  have hsd := trigSpan_mono hpq (sin_sub_mem_trigSpan p q)
  rw [SetLike.mem_coe]
  beta_reduce
  rcases hg₁ with rfl | rfl <;> rcases hg₂ with rfl | rfl
  · -- cos · cos
    convert add_mem (Submodule.smul_mem _ (1 / 2 : ℝ) hc) (Submodule.smul_mem _ (1 / 2 : ℝ) hcd)
      using 1
    funext φ
    simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub]; ring
  · -- cos · sin
    convert sub_mem (Submodule.smul_mem _ (1 / 2 : ℝ) hs) (Submodule.smul_mem _ (1 / 2 : ℝ) hsd)
      using 1
    funext φ
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [add_mul, sub_mul, Real.sin_add, Real.sin_sub]; ring
  · -- sin · cos
    convert add_mem (Submodule.smul_mem _ (1 / 2 : ℝ) hs) (Submodule.smul_mem _ (1 / 2 : ℝ) hsd)
      using 1
    funext φ
    simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [add_mul, sub_mul, Real.sin_add, Real.sin_sub]; ring
  · -- sin · sin
    convert sub_mem (Submodule.smul_mem _ (1 / 2 : ℝ) hcd) (Submodule.smul_mem _ (1 / 2 : ℝ) hc)
      using 1
    funext φ
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub]; ring

/-- Powers of `c₁ cos + c₂ sin` and their Taylor sums. -/
theorem pow_mem_trigSpan (c₁ c₂ : ℝ) (m : ℕ) :
    (fun φ : ℝ => (c₁ * Real.cos φ + c₂ * Real.sin φ) ^ m) ∈ trigSpan m := by
  have hu : (fun φ : ℝ => c₁ * Real.cos φ + c₂ * Real.sin φ) ∈ trigSpan 1 := by
    convert add_mem (Submodule.smul_mem _ c₁ (cos_mem_trigSpan (j := 1) (K := 1) le_rfl))
      (Submodule.smul_mem _ c₂ (sin_mem_trigSpan (j := 1) (K := 1) le_rfl)) using 1
    funext φ
    simp
  induction m with
  | zero =>
    convert cos_mem_trigSpan (j := 0) (K := 0) le_rfl using 1
    funext φ; simp
  | succ m ih =>
    convert mul_mem_trigSpan ih hu using 1
    funext φ
    simp only [Pi.mul_apply]; ring

theorem taylor_mem_trigSpan (c₁ c₂ : ℝ) (K : ℕ) :
    (fun φ : ℝ => ∑ m ∈ range (K + 1),
      (c₁ * Real.cos φ + c₂ * Real.sin φ) ^ m / (m.factorial : ℝ)) ∈ trigSpan K := by
  have hmem : ∑ m ∈ range (K + 1), ((m.factorial : ℝ)⁻¹ •
      (fun φ : ℝ => (c₁ * Real.cos φ + c₂ * Real.sin φ) ^ m)) ∈ trigSpan K :=
    Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _
      (trigSpan_mono (by have := mem_range.1 hm; omega) (pow_mem_trigSpan c₁ c₂ m))
  convert hmem using 1
  funext φ
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- The factorial bound used for the Taylor remainder. -/
theorem taylor_rem_le (K : ℕ) :
    (((K + 1).succ : ℕ) : ℝ) / (((K + 1).factorial : ℕ) * ((K + 1 : ℕ) : ℝ)) ≤
      3 * ((K : ℝ) + 1) ^ (-(2 : ℝ)) := by
  have h1 : K + 2 ≤ 3 * K.factorial := by
    rcases K with _ | K
    · simp
    · have := Nat.self_le_factorial (K + 1); have := Nat.factorial_pos (K + 1); omega
  have hN : (K + 2) * (K + 1) ^ 2 ≤ 3 * ((K + 1).factorial * (K + 1)) := by
    rw [Nat.factorial_succ]
    calc (K + 2) * (K + 1) ^ 2 ≤ 3 * K.factorial * (K + 1) ^ 2 := Nat.mul_le_mul_right _ h1
      _ = 3 * ((K + 1) * K.factorial * (K + 1)) := by ring
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hf : (0 : ℝ) < ((K + 1).factorial : ℕ) := by exact_mod_cast Nat.factorial_pos _
  have hN' : ((K : ℝ) + 2) * ((K : ℝ) + 1) ^ 2 ≤
      3 * (((K + 1).factorial : ℕ) * ((K : ℝ) + 1)) := by exact_mod_cast hN
  have hsq : (0 : ℝ) < ((K : ℝ) + 1) ^ 2 := by positivity
  have e : 3 * ((K : ℝ) + 1) ^ (-(2 : ℝ)) = 3 / ((K : ℝ) + 1) ^ 2 := by
    rw [Real.rpow_neg hK1.le, Real.rpow_two, div_eq_mul_inv]
  rw [e, div_le_div_iff₀ (by positivity) hsq]
  push_cast
  linarith

omit [CompleteSpace V] in
/-- **`x ↦ exp ⟪x, v⟫` is in the class** with `A = 3`, `σ = 2`, when `R ‖v‖ ≤ 1` (Taylor
truncation). -/
theorem hasAngularJacksonBound_exp_inner (v : V) {r₀ R : ℝ} (hr₀ : 0 ≤ r₀)
    (hv : R * ‖v‖ ≤ 1) :
    HasAngularJacksonBound (fun x : V => Real.exp (inner ℝ x v)) 3 2 r₀ R := by
  intro e₁ e₂ he₁ he₂ he₁₂ r hr K
  obtain ⟨a, b, hab⟩ := exists_coeffs_of_mem_trigSpan
    (taylor_mem_trigSpan (r * inner ℝ e₁ v) (r * inner ℝ e₂ v) K)
  refine ⟨a, b, fun φ => ?_⟩
  rw [← hab φ]
  have hin : inner ℝ (r • (Real.cos φ • e₁ + Real.sin φ • e₂)) v =
      r * inner ℝ e₁ v * Real.cos φ + r * inner ℝ e₂ v * Real.sin φ := by
    rw [inner_smul_left, inner_add_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial]; ring
  have hnorm : ‖r • (Real.cos φ • e₁ + Real.sin φ • e₂)‖ = r := by
    rw [norm_smul, norm_cos_smul_add_sin_smul he₁ he₂ he₁₂, mul_one,
      Real.norm_of_nonneg (hr₀.trans hr.1)]
  have ht : |r * inner ℝ e₁ v * Real.cos φ + r * inner ℝ e₂ v * Real.sin φ| ≤ 1 := by
    rw [← hin]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hnorm]
    exact (mul_le_mul_of_nonneg_right hr.2 (norm_nonneg v)).trans hv
  have hb := Real.exp_bound ht (n := K + 1) (Nat.succ_pos K)
  simp only [hin]
  have hpow : |r * inner ℝ e₁ v * Real.cos φ + r * inner ℝ e₂ v * Real.sin φ| ^ (K + 1) ≤ 1 :=
    pow_le_one₀ (abs_nonneg _) ht
  have hfac : (0 : ℝ) ≤ (((K + 1).succ : ℕ) : ℝ) / (((K + 1).factorial : ℕ) * ((K + 1 : ℕ) : ℝ)) :=
    by positivity
  calc _ ≤ _ := hb
    _ ≤ 1 * ((((K + 1).succ : ℕ) : ℝ) / (((K + 1).factorial : ℕ) * ((K + 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_right hpow hfac
    _ ≤ 3 * ((K : ℝ) + 1) ^ (-(2 : ℝ)) := by rw [one_mul]; exact taylor_rem_le K


/-! ### `exp (c cos φ)` is not a trigonometric polynomial -/

theorem integral_sin_mul_cos_mul_cos {j k : ℕ} (hjk : j < k) :
    ∫ φ in (0 : ℝ)..2 * π, Real.sin φ * (Real.cos ((j : ℝ) * φ) * Real.cos ((k : ℝ) * φ)) = 0 := by
  have h : ∀ φ : ℝ, Real.sin φ * (Real.cos ((j : ℝ) * φ) * Real.cos ((k : ℝ) * φ)) =
      (1 / 2) * (Real.sin (((1 : ℕ) : ℝ) * φ) * Real.cos (((k + j : ℕ) : ℝ) * φ)) +
        (1 / 2) * (Real.sin (((1 : ℕ) : ℝ) * φ) * Real.cos (((k - j : ℕ) : ℝ) * φ)) := by
    intro φ
    push_cast [Nat.cast_sub hjk.le, one_mul]
    rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub]; ring
  simp_rw [h]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_sin_mul_cos_nat, integral_sin_mul_cos_nat]
  ring

theorem integral_sin_mul_sin_mul_sin {j k : ℕ} (hjk : j < k) :
    ∫ φ in (0 : ℝ)..2 * π, Real.sin φ * (Real.sin ((j : ℝ) * φ) * Real.sin ((k : ℝ) * φ)) = 0 := by
  have h : ∀ φ : ℝ, Real.sin φ * (Real.sin ((j : ℝ) * φ) * Real.sin ((k : ℝ) * φ)) =
      (1 / 2) * (Real.sin (((1 : ℕ) : ℝ) * φ) * Real.cos (((k - j : ℕ) : ℝ) * φ)) -
        (1 / 2) * (Real.sin (((1 : ℕ) : ℝ) * φ) * Real.cos (((k + j : ℕ) : ℝ) * φ)) := by
    intro φ
    push_cast [Nat.cast_sub hjk.le, one_mul]
    rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub]; ring
  simp_rw [h]
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_sin_mul_cos_nat, integral_sin_mul_cos_nat]
  ring

theorem integral_sin_mul_sin_mul_cos {j k : ℕ} (hjk : j < k) (hk : 2 ≤ k) :
    ∫ φ in (0 : ℝ)..2 * π, Real.sin φ * (Real.sin ((j : ℝ) * φ) * Real.cos ((k : ℝ) * φ)) =
      if j + 1 = k then -(π / 2) else 0 := by
  have h : ∀ φ : ℝ, Real.sin φ * (Real.sin ((j : ℝ) * φ) * Real.cos ((k : ℝ) * φ)) =
      (1 / 2) * (Real.sin (((1 : ℕ) : ℝ) * φ) * Real.sin (((k + j : ℕ) : ℝ) * φ)) -
        (1 / 2) * (Real.sin (((1 : ℕ) : ℝ) * φ) * Real.sin (((k - j : ℕ) : ℝ) * φ)) := by
    intro φ
    push_cast [Nat.cast_sub hjk.le, one_mul]
    rw [add_mul, sub_mul, Real.sin_add, Real.sin_sub]; ring
  simp_rw [h]
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_sin_mul_sin_nat, integral_sin_mul_sin_nat]
  have h1 : ¬ (1 = k + j) := by omega
  simp only [h1, ↓reduceIte]
  by_cases h2 : j + 1 = k
  · subst h2
    have h3 : j + 1 - j = 1 := by omega
    simp only [h3, ↓reduceIte, one_ne_zero]
    ring
  · have h3 : ¬ (1 = k - j) := by omega
    simp only [h2, h3, ↓reduceIte]; ring

theorem integral_sin_mul_cos_mul_sin {j k : ℕ} (hjk : j < k) (hk : 2 ≤ k) :
    ∫ φ in (0 : ℝ)..2 * π, Real.sin φ * (Real.cos ((j : ℝ) * φ) * Real.sin ((k : ℝ) * φ)) =
      if j + 1 = k then π / 2 else 0 := by
  have h : ∀ φ : ℝ, Real.sin φ * (Real.cos ((j : ℝ) * φ) * Real.sin ((k : ℝ) * φ)) =
      (1 / 2) * (Real.sin (((1 : ℕ) : ℝ) * φ) * Real.sin (((k + j : ℕ) : ℝ) * φ)) +
        (1 / 2) * (Real.sin (((1 : ℕ) : ℝ) * φ) * Real.sin (((k - j : ℕ) : ℝ) * φ)) := by
    intro φ
    push_cast [Nat.cast_sub hjk.le, one_mul]
    rw [add_mul, sub_mul, Real.sin_add, Real.sin_sub]; ring
  simp_rw [h]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_sin_mul_sin_nat, integral_sin_mul_sin_nat]
  have h1 : ¬ (1 = k + j) := by omega
  simp only [h1, ↓reduceIte]
  by_cases h2 : j + 1 = k
  · subst h2
    have h3 : j + 1 - j = 1 := by omega
    simp only [h3, ↓reduceIte, one_ne_zero]
    ring
  · have h3 : ¬ (1 = k - j) := by omega
    simp only [h2, h3, ↓reduceIte]; ring

/-- **`φ ↦ exp (c cos φ)`, `c ≠ 0`, is not a trigonometric polynomial of any degree.** If it
were one of degree `D + 1`, comparing the `(D + 2)`-th modes of both sides of
`T' = -c sin · T` would kill the top coefficients, and degree `0` is impossible because
`exp c ≠ exp (-c)`. -/
theorem not_trigPoly_exp_cos {c : ℝ} (hc : c ≠ 0) (D : ℕ) :
    ¬ ∃ a b : ℕ → ℝ, ∀ φ : ℝ, Real.exp (c * Real.cos φ) =
      ∑ j ∈ range (D + 1), (a j * Real.cos ((j : ℝ) * φ) + b j * Real.sin ((j : ℝ) * φ)) := by
  induction D with
  | zero =>
    rintro ⟨a, b, h⟩
    have h0 := h 0
    have hπ := h π
    simp only [zero_add, range_one, sum_singleton, CharP.cast_eq_zero, zero_mul, Real.cos_zero,
      Real.sin_zero, mul_zero, add_zero, mul_one, Real.cos_pi, mul_neg] at h0 hπ
    have := Real.exp_injective (h0.trans hπ.symm)
    exact hc (by linarith)
  | succ D ih =>
    rintro ⟨a, b, h⟩
    set N := D + 1 with hN
    have hk2 : 2 ≤ N + 1 := by omega
    set T : ℝ → ℝ := fun x => ∑ j ∈ range (N + 1),
      (a j * Real.cos ((j : ℝ) * x) + b j * Real.sin ((j : ℝ) * x)) with hT
    set T' : ℝ → ℝ := fun x => ∑ j ∈ range (N + 1),
      (a j * (-Real.sin ((j : ℝ) * x) * ((j : ℝ) * 1)) +
        b j * (Real.cos ((j : ℝ) * x) * ((j : ℝ) * 1))) with hT'
    have hd : ∀ φ : ℝ, T' φ = T φ * (c * -Real.sin φ) := by
      intro φ
      have h1 : HasDerivAt T (T' φ) φ := by
        refine HasDerivAt.fun_sum fun j _ => ?_
        exact ((((hasDerivAt_id' φ).const_mul (j : ℝ)).cos).const_mul (a j)).add
          ((((hasDerivAt_id' φ).const_mul (j : ℝ)).sin).const_mul (b j))
      have h2 : HasDerivAt (fun x => Real.exp (c * Real.cos x))
          (Real.exp (c * Real.cos φ) * (c * -Real.sin φ)) φ :=
        ((Real.hasDerivAt_cos φ).const_mul c).exp
      have hf : (fun x => Real.exp (c * Real.cos x)) = T := funext h
      rw [hf] at h2
      rw [h1.unique h2, h φ]
    have hint : ∀ (g : ℝ → ℝ), Continuous g → IntervalIntegrable g volume 0 (2 * π) :=
      fun g hg => hg.intervalIntegrable _ _
    -- modes of `T'` at `N + 1` vanish
    have hTc : ∫ φ in (0 : ℝ)..2 * π, T' φ * Real.cos (((N + 1 : ℕ) : ℝ) * φ) = 0 := by
      simp only [hT', Finset.sum_mul]
      rw [intervalIntegral.integral_finsetSum fun j _ => hint _ (by fun_prop)]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjk : j ≠ N + 1 := by have := mem_range.1 hj; omega
      have e : ∀ φ : ℝ, (a j * (-Real.sin ((j : ℝ) * φ) * ((j : ℝ) * 1)) +
          b j * (Real.cos ((j : ℝ) * φ) * ((j : ℝ) * 1))) * Real.cos (((N + 1 : ℕ) : ℝ) * φ) =
          (-(a j * j)) * (Real.sin ((j : ℝ) * φ) * Real.cos (((N + 1 : ℕ) : ℝ) * φ)) +
            (b j * j) * (Real.cos ((j : ℝ) * φ) * Real.cos (((N + 1 : ℕ) : ℝ) * φ)) :=
        fun φ => by ring
      simp_rw [e]
      rw [intervalIntegral.integral_add (hint _ (by fun_prop)) (hint _ (by fun_prop)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_sin_mul_cos_nat, integral_cos_mul_cos_nat]
      simp [hjk]
    have hTs : ∫ φ in (0 : ℝ)..2 * π, T' φ * Real.sin (((N + 1 : ℕ) : ℝ) * φ) = 0 := by
      simp only [hT', Finset.sum_mul]
      rw [intervalIntegral.integral_finsetSum fun j _ => hint _ (by fun_prop)]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjk : j ≠ N + 1 := by have := mem_range.1 hj; omega
      have e : ∀ φ : ℝ, (a j * (-Real.sin ((j : ℝ) * φ) * ((j : ℝ) * 1)) +
          b j * (Real.cos ((j : ℝ) * φ) * ((j : ℝ) * 1))) * Real.sin (((N + 1 : ℕ) : ℝ) * φ) =
          (-(a j * j)) * (Real.sin ((j : ℝ) * φ) * Real.sin (((N + 1 : ℕ) : ℝ) * φ)) +
            (b j * j) * (Real.sin (((N + 1 : ℕ) : ℝ) * φ) * Real.cos ((j : ℝ) * φ)) :=
        fun φ => by ring
      simp_rw [e]
      rw [intervalIntegral.integral_add (hint _ (by fun_prop)) (hint _ (by fun_prop)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_sin_mul_sin_nat, integral_sin_mul_cos_nat]
      simp [hjk]
    -- the same modes of `T · (c · -sin)` are `c π b_N / 2` and `-c π a_N / 2`
    have hRc : ∫ φ in (0 : ℝ)..2 * π, T' φ * Real.cos (((N + 1 : ℕ) : ℝ) * φ) =
        c * (π / 2) * b N := by
      simp_rw [hd]
      have e : ∀ φ : ℝ, T φ * (c * -Real.sin φ) * Real.cos (((N + 1 : ℕ) : ℝ) * φ) =
          ∑ j ∈ range (N + 1), ((-c * a j) * (Real.sin φ * (Real.cos ((j : ℝ) * φ) *
            Real.cos (((N + 1 : ℕ) : ℝ) * φ))) + (-c * b j) * (Real.sin φ *
            (Real.sin ((j : ℝ) * φ) * Real.cos (((N + 1 : ℕ) : ℝ) * φ)))) := by
        intro φ
        simp only [hT, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      simp_rw [e]
      rw [intervalIntegral.integral_finsetSum fun j _ => hint _ (by fun_prop)]
      have e2 : ∀ j ∈ range (N + 1), (∫ φ in (0 : ℝ)..2 * π,
          ((-c * a j) * (Real.sin φ * (Real.cos ((j : ℝ) * φ) *
            Real.cos (((N + 1 : ℕ) : ℝ) * φ))) + (-c * b j) * (Real.sin φ *
            (Real.sin ((j : ℝ) * φ) * Real.cos (((N + 1 : ℕ) : ℝ) * φ))))) =
          if j = N then c * (π / 2) * b N else 0 := by
        intro j hj
        have hjk : j < N + 1 := mem_range.1 hj
        rw [intervalIntegral.integral_add (hint _ (by fun_prop)) (hint _ (by fun_prop)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_sin_mul_cos_mul_cos hjk, integral_sin_mul_sin_mul_cos hjk hk2]
        by_cases hjN : j = N
        · subst hjN; simp; ring
        · have : ¬ (j + 1 = N + 1) := by omega
          simp [hjN]
      rw [Finset.sum_congr rfl e2, Finset.sum_ite_eq' _ _ _]
      simp
    have hRs : ∫ φ in (0 : ℝ)..2 * π, T' φ * Real.sin (((N + 1 : ℕ) : ℝ) * φ) =
        -(c * (π / 2) * a N) := by
      simp_rw [hd]
      have e : ∀ φ : ℝ, T φ * (c * -Real.sin φ) * Real.sin (((N + 1 : ℕ) : ℝ) * φ) =
          ∑ j ∈ range (N + 1), ((-c * a j) * (Real.sin φ * (Real.cos ((j : ℝ) * φ) *
            Real.sin (((N + 1 : ℕ) : ℝ) * φ))) + (-c * b j) * (Real.sin φ *
            (Real.sin ((j : ℝ) * φ) * Real.sin (((N + 1 : ℕ) : ℝ) * φ)))) := by
        intro φ
        simp only [hT, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      simp_rw [e]
      rw [intervalIntegral.integral_finsetSum fun j _ => hint _ (by fun_prop)]
      have e2 : ∀ j ∈ range (N + 1), (∫ φ in (0 : ℝ)..2 * π,
          ((-c * a j) * (Real.sin φ * (Real.cos ((j : ℝ) * φ) *
            Real.sin (((N + 1 : ℕ) : ℝ) * φ))) + (-c * b j) * (Real.sin φ *
            (Real.sin ((j : ℝ) * φ) * Real.sin (((N + 1 : ℕ) : ℝ) * φ))))) =
          if j = N then -(c * (π / 2) * a N) else 0 := by
        intro j hj
        have hjk : j < N + 1 := mem_range.1 hj
        rw [intervalIntegral.integral_add (hint _ (by fun_prop)) (hint _ (by fun_prop)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_sin_mul_cos_mul_sin hjk hk2, integral_sin_mul_sin_mul_sin hjk]
        by_cases hjN : j = N
        · subst hjN; simp; ring
        · have : ¬ (j + 1 = N + 1) := by omega
          simp [hjN]
      rw [Finset.sum_congr rfl e2, Finset.sum_ite_eq' _ _ _]
      simp
    have hpi := pi_pos
    have hbN : b N = 0 := by
      have := hRc.symm.trans hTc
      rcases mul_eq_zero.1 this with h1 | h1
      · exfalso; rcases mul_eq_zero.1 h1 with h2 | h2
        · exact hc h2
        · linarith
      · exact h1
    have haN : a N = 0 := by
      have := hRs.symm.trans hTs
      have h1 : c * (π / 2) * a N = 0 := by linarith
      rcases mul_eq_zero.1 h1 with h1 | h1
      · exfalso; rcases mul_eq_zero.1 h1 with h2 | h2
        · exact hc h2
        · linarith
      · exact h1
    refine ih ⟨a, b, fun φ => ?_⟩
    rw [h φ, Finset.sum_range_succ (n := N), haN, hbN]
    simp

omit [CompleteSpace V] in
/-- **`x ↦ exp ⟪x, v⟫` has infinite angular degree** (`v ≠ 0`, dimension `≥ 2`, `0 < R`,
`r₀ ≤ R`): it has angular degree `≤ D` for no `D`, so it lies outside the scope of D16b. -/
theorem not_hasAngularDegreeLE_exp_inner [FiniteDimensional ℝ V]
    (hV : 2 ≤ Module.finrank ℝ V) {v : V} (hv : v ≠ 0) {r₀ R : ℝ} (hR : 0 < R) (hr₀R : r₀ ≤ R)
    (D : ℕ) : ¬ HasAngularDegreeLE (fun x : V => Real.exp (inner ℝ x v)) D r₀ R := by
  intro hdeg
  have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have he₁ : ‖‖v‖⁻¹ • v‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv0]
  obtain ⟨e₂, he₂, he₁₂⟩ := exists_orthonormal_partner hV he₁
  obtain ⟨a, b, hab⟩ := hdeg _ e₂ he₁ he₂ he₁₂ R ⟨hr₀R, le_rfl⟩
  have he₂v : inner ℝ e₂ v = 0 := by
    have : v = ‖v‖ • (‖v‖⁻¹ • v) := by rw [smul_smul, mul_inv_cancel₀ hv0, one_smul]
    rw [this, inner_smul_right, real_inner_comm, he₁₂, mul_zero]
  refine not_trigPoly_exp_cos (c := R * ‖v‖) (mul_ne_zero hR.ne' hv0) D ⟨a, b, fun φ => ?_⟩
  rw [← hab φ]
  congr 1
  simp only [inner_smul_left, inner_add_left, he₂v, real_inner_self_eq_norm_sq, conj_trivial,
    mul_zero, add_zero]
  field_simp

end MathlibExt.Analysis.Scattering.CurvedHerglotzInfiniteModeXRayStability3D
