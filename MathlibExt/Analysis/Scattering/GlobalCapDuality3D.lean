/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FlatCapCoercivity3D
public import MathlibExt.Analysis.Scattering.FourierPlancherelL1L2
public import MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D

/-!
# The duality bound for the half-derivative norm in the global cap chart (BR-11d-3c)

`GlobalCapBoxPatching3D` (#1597) sums single-box bounds into `LensCapCoercivity` for an abstract
norm `N`, under five hypotheses. This file fixes the norm the box bounds are planned in and proves
one of the five, the duality bound `hdual`.

The norm is `capHalfNorm`: the `H^{-1/2}` form `∫ |𝓕 u|² / √(lam + π²|ξ|²)` of `u = e^{D/h} F / p₂`
written in the coordinates `ζ = (p₀/√h, p₁/√h, D/h)`, where `p = O (z + d x₀)` for one frame `O`
for the whole cap and `D` is the depth.

## Main results

* `sq_pairing_le`: `|∫ Ḡ v|² ≤ (∫ |𝓕 v|² / √(lam + π²|ξ|²)) · (1 + lam) ‖G‖²_{H¹}` for
  `v ∈ L¹ ∩ L²` and `G` Schwartz.
* `exists_chart_test`: a test function on the part `p₂ ≥ ρ₁`, `|p| ≤ T` of the chart domain is the
  pullback of a smooth compactly supported function `G` of `ζ`, with
  `‖G‖²_{H¹} ≤ C h⁻² ‖Φ‖²_{H¹}` and `C` independent of `h`.
* `exists_cap_duality`: `(∫ e^{D/h} F φ)² ≤ K h² ‖φ‖²_{H¹} N_h(F)`, with `K` independent of `h`.
* `lens_third_coord`: on a lens with `d > 0`, `p₂ ≥ (c² - (1 - d²) r²) / (2 d r)`,
  `c = (1 + d) r - η`.
* `exists_hdual`: the hypothesis `hdual` with exponent `k = 0`.
* `lensCapCoercivity_of_boxes_capHalfNorm`: the patching theorem with this norm and four
  hypotheses.

## What is not proved

* The box bound, the defect bound, the summing bound and the integrability of #1597 remain
  hypotheses.
* The lens needs `d > 0` and `(1 - d²) r² < c²`. For `d = 0` the cap is a full spherical shell, and
  the chart does not cover it.
* The factor `1 + lam` in `sq_pairing_le` is not sharp, and the `H¹` norm of the test function is
  used where its `H^{1/2}` norm would do.

## References

No mathematical novelty is claimed. The duality of `H^{1/2}` and `H^{-1/2}` is standard; the chart
is that of `FlatCapRescalingToLaunchOp3D`. The route is that of A. Vasy, *A semiclassical approach
to geometric X-ray transforms in the presence of convexity*, arXiv:2012.14307.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Real
open scoped Topology ENNReal ComplexConjugate FourierTransform SchwartzMap ContDiff
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.FrozenLaunchCoercivityH1Dual3D
open MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D
open MathlibExt.Analysis.Scattering.FlatCapCoercivity3D
open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2
open MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.GlobalCapDuality3D

/-! ## Pairing with a weight of order `1/2` -/

/-- **Duality of `H^{1/2}` and `H^{-1/2}`**, with the first bounded by `H¹`. -/
theorem sq_pairing_le {lam : ℝ} (hl : 0 < lam) {v : E3 → ℂ} (h1 : Integrable v) (h2 : MemLp v 2)
    (G : 𝓢(E3, ℂ)) : ‖∫ x, conj (G x) * v x‖ ^ 2 ≤
      (∫ ξ, ‖𝓕 v ξ‖ ^ 2 / √(lam + π ^ 2 * ‖ξ‖ ^ 2)) *
        ((1 + lam) * ((∫ x, ‖G x‖ ^ 2) + ∫ x, ‖fderiv ℝ G x‖ ^ 2)) := by
  set W : E3 → ℝ := fun ξ => √(lam + π ^ 2 * ‖ξ‖ ^ 2) with hW
  have hWc : Continuous W := by fun_prop
  have hW0 : ∀ ξ, 0 < W ξ := fun ξ => Real.sqrt_pos.2 (by positivity)
  have hWl : ∀ ξ, √lam ≤ W ξ := fun ξ => Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (π * ‖ξ‖)])
  have hWu : ∀ ξ, W ξ ≤ (1 + lam) * 1 + π ^ 2 * ‖ξ‖ ^ 2 := fun ξ => by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [sq_nonneg (lam + π ^ 2 * ‖ξ‖ ^ 2), sq_nonneg (π * ‖ξ‖)]
  have hv2 : Integrable fun ξ => ‖𝓕 v ξ‖ ^ 2 :=
    (memLp_two_fourier h1 h2).integrable_norm_pow two_ne_zero
  have hi1 : Integrable fun ξ => ‖𝓕 v ξ‖ ^ 2 / W ξ := by
    refine (hv2.div_const √lam).mono' (hv2.aestronglyMeasurable.aemeasurable.div
      hWc.measurable.aemeasurable).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    have := Real.sqrt_pos.2 hl
    have := hW0 ξ
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    exact hWl ξ
  have hdom : Integrable fun ξ => (1 + lam) * ‖𝓕 G ξ‖ ^ 2 + π ^ 2 * (‖ξ‖ ^ 2 * ‖𝓕 G ξ‖ ^ 2) :=
    ((integrable_norm_sq (𝓕 G)).const_mul _).add ((integrable_norm_sq_mul_sq (𝓕 G)).const_mul _)
  have hpt : ∀ ξ, W ξ * ‖𝓕 G ξ‖ ^ 2 ≤
      (1 + lam) * ‖𝓕 G ξ‖ ^ 2 + π ^ 2 * (‖ξ‖ ^ 2 * ‖𝓕 G ξ‖ ^ 2) := fun ξ => by
    nlinarith [mul_le_mul_of_nonneg_right (hWu ξ) (sq_nonneg ‖𝓕 G ξ‖)]
  have hi2 : Integrable fun ξ => W ξ * ‖𝓕 G ξ‖ ^ 2 := by
    refine hdom.mono' ((hWc.mul ((𝓕 G).continuous.norm.pow 2)).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hW0 ξ).le (sq_nonneg _))]
    exact hpt ξ
  have hJ : ∫ ξ, W ξ * ‖𝓕 G ξ‖ ^ 2 ≤
      (1 + lam) * ((∫ x, ‖G x‖ ^ 2) + ∫ x, ‖fderiv ℝ G x‖ ^ 2) := by
    have h3 := integral_norm_sq_mul_fourier_le G
    have h4 : 0 ≤ ∫ x, ‖fderiv ℝ G x‖ ^ 2 := integral_nonneg fun x => by positivity
    calc _ ≤ ∫ ξ, ((1 + lam) * ‖𝓕 G ξ‖ ^ 2 + π ^ 2 * (‖ξ‖ ^ 2 * ‖𝓕 G ξ‖ ^ 2)) :=
          integral_mono hi2 hdom hpt
      _ = (1 + lam) * (∫ x, ‖G x‖ ^ 2) + π ^ 2 * ∫ ξ, ‖ξ‖ ^ 2 * ‖𝓕 G ξ‖ ^ 2 := by
          rw [integral_add ((integrable_norm_sq (𝓕 G)).const_mul _)
            ((integrable_norm_sq_mul_sq (𝓕 G)).const_mul _), integral_const_mul,
            integral_const_mul, SchwartzMap.integral_norm_sq_fourier]
      _ ≤ (1 + lam) * (∫ x, ‖G x‖ ^ 2) +
            π ^ 2 * (3 / (4 * π ^ 2) * ∫ x, ‖fderiv ℝ G x‖ ^ 2) := by gcongr
      _ ≤ _ := by
          rw [← mul_assoc, show π ^ 2 * (3 / (4 * π ^ 2)) = 3 / 4 by field_simp]
          nlinarith [mul_nonneg hl.le h4]
  have hP : ∫ x, conj (G x) * v x = ∫ ξ, conj (𝓕 G ξ) * 𝓕 v ξ := by
    rw [← integral_conj_mul_fourier_eq G.integrable (G.memLp 2) h1 h2]; rfl
  have hle : ‖∫ x, conj (G x) * v x‖ ≤ ∫ ξ, ‖𝓕 G ξ‖ * ‖𝓕 v ξ‖ := by
    rw [hP]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp
  calc _ ≤ (∫ ξ, ‖𝓕 G ξ‖ * ‖𝓕 v ξ‖) ^ 2 := by gcongr
    _ ≤ (∫ ξ, ‖𝓕 v ξ‖ ^ 2 / W ξ) * ∫ ξ, W ξ * ‖𝓕 G ξ‖ ^ 2 :=
      weighted_cauchy_schwarz (fun ξ => norm_nonneg _) (fun ξ => norm_nonneg _) hW0 hi1 hi2
    _ ≤ _ := by gcongr

/-! ## Test functions in the chart -/

section Chart

variable {h c T ρ₁ : ℝ}

theorem continuous_unchart : Continuous (unchart h c) := by
  have := continuous_tanSq
  unfold unchart
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;>
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> fun_prop

theorem continuous_chart : Continuous (chart h c) := by
  unfold chart
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;>
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> fun_prop

theorem contDiffAt_unchart {ζ : E3} (hζ : unchart h c ζ ∈ upper) :
    ContDiffAt ℝ ∞ (unchart h c) ζ := by
  have h0 : 0 < 2 * h * ζ 2 + c ^ 2 - h * tanSq ζ :=
    Real.sqrt_pos.1 (by simpa [unchart] using hζ)
  have hc : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun x : E3 => x i) ζ := fun i => by fun_prop
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · simpa [unchart] using contDiffAt_const.mul (hc 0)
  · simpa [unchart] using contDiffAt_const.mul (hc 1)
  · have h1 : ContDiffAt ℝ ∞ (fun ζ : E3 => 2 * h * ζ 2 + c ^ 2 - h * tanSq ζ) ζ := by
      unfold tanSq; fun_prop
    simpa [unchart] using h1.sqrt h0.ne'

/-- The derivative of the chart is inverted with a gain `√h`. -/
theorem exists_chartD_eq (hh : 0 < h) (h1 : h ≤ 1) (hT : 0 ≤ T) (hρ₁ : 0 < ρ₁) {p : E3}
    (hp : ρ₁ ≤ p 2) (hpT : ‖p‖ ≤ T) (v : E3) :
    ∃ w, chartD h p w = v ∧ ‖w‖ ≤ (2 + (1 + 2 * T) / ρ₁) * √h * ‖v‖ := by
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have hs2 := Real.sq_sqrt hh.le
  have hs1 : √h ≤ 1 := Real.sqrt_le_one.2 h1
  have hhs : h ≤ √h := by nlinarith
  have hp2 : 0 < p 2 := hρ₁.trans_le hp
  have hv : ∀ i, |v i| ≤ ‖v‖ := fun i => by simpa using PiLp.norm_apply_le v i
  have hpi : ∀ i, |p i| ≤ T := fun i => (by simpa using PiLp.norm_apply_le p i : _ ≤ ‖p‖).trans hpT
  refine ⟨!₂[√h * v 0, √h * v 1, (h * v 2 - p 0 * (√h * v 0) - p 1 * (√h * v 1)) / p 2], ?_, ?_⟩
  · rw [chartD_apply]
    ext i
    fin_cases i
    · simp [hs.ne']
    · simp [hs.ne']
    · simp only [inner_eq_tan]
      simp
      field_simp
      ring
  · set w : E3 := !₂[√h * v 0, √h * v 1, (h * v 2 - p 0 * (√h * v 0) - p 1 * (√h * v 1)) / p 2]
    have hw : ‖w‖ ≤ |w 0| + |w 1| + |w 2| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      simp only [Real.norm_eq_abs]
      nlinarith [mul_nonneg (abs_nonneg (w 0)) (abs_nonneg (w 1)),
        mul_nonneg (abs_nonneg (w 0)) (abs_nonneg (w 2)),
        mul_nonneg (abs_nonneg (w 1)) (abs_nonneg (w 2))]
    have w0 : |w 0| ≤ √h * ‖v‖ := by
      simp only [w, Fin.isValue, Matrix.cons_val_zero, abs_mul, abs_of_pos hs]
      gcongr; exact hv 0
    have w1 : |w 1| ≤ √h * ‖v‖ := by
      simp only [w, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, abs_mul, abs_of_pos hs]
      gcongr; exact hv 1
    have w2 : |w 2| ≤ (1 + 2 * T) / ρ₁ * (√h * ‖v‖) := by
      simp only [w, Fin.isValue, Matrix.cons_val, abs_div, abs_of_pos hp2]
      have e : |h * v 2 - p 0 * (√h * v 0) - p 1 * (√h * v 1)| ≤ (1 + 2 * T) * (√h * ‖v‖) := by
        have a0 : |h * v 2| ≤ √h * ‖v‖ := by
          rw [abs_mul, abs_of_pos hh]; gcongr; exact hv 2
        have a1 : ∀ i, |p i * (√h * v i)| ≤ T * (√h * ‖v‖) := fun i => by
          rw [abs_mul, abs_mul, abs_of_pos hs]
          have := hpi i; have := hv i
          gcongr
        have b1 := abs_sub (h * v 2 - p 0 * (√h * v 0)) (p 1 * (√h * v 1))
        have b2 := abs_sub (h * v 2) (p 0 * (√h * v 0))
        have := a1 0; have := a1 1
        linarith
      calc _ ≤ (1 + 2 * T) * (√h * ‖v‖) / ρ₁ := by gcongr
        _ = _ := by ring
    calc _ ≤ √h * ‖v‖ + √h * ‖v‖ + (1 + 2 * T) / ρ₁ * (√h * ‖v‖) := by linarith
      _ = _ := by ring

/-- **A test function in the chart.** A smooth `Φ` on the part `p₂ ≥ ρ₁`, `|p| ≤ T` is the pullback
of a smooth compactly supported `G`, with `‖G‖²_{H¹} ≤ C h⁻² ‖Φ‖²_{H¹}`. -/
theorem exists_chart_test (hT : 0 < T) (hρ₁ : 0 < ρ₁) : ∃ C : ℝ, 0 < C ∧ ∀ h c : ℝ, 0 < h → h ≤ 1 →
    ∀ Φ : E3 → ℝ, ContDiff ℝ ∞ Φ → HasCompactSupport Φ → ∃ G : E3 → ℝ, ContDiff ℝ ∞ G ∧
      HasCompactSupport G ∧ (∀ p, ρ₁ ≤ p 2 → ‖p‖ ≤ T → G (chart h c p) = Φ p) ∧
      (∫ ζ, G ζ ^ 2) + (∫ ζ, ‖fderiv ℝ G ζ‖ ^ 2) ≤
        C / h ^ 2 * ((∫ p, Φ p ^ 2) + ∫ p, ‖fderiv ℝ Φ p‖ ^ 2) := by
  let B : ContDiffBump (0 : E3) := ⟨T, T + 1, hT, by linarith⟩
  set θ : E3 → ℝ := fun p => smoothTransition (2 * p 2 / ρ₁ - 1) * B p with hθ
  have hθd : ContDiff ℝ ∞ θ := by
    refine ContDiff.mul (smoothTransition.contDiff.comp ?_) B.contDiff
    fun_prop
  have hθc : HasCompactSupport θ := B.hasCompactSupport.mul_left
  have hθ1 : ∀ p, ρ₁ ≤ p 2 → ‖p‖ ≤ T → θ p = 1 := fun p h1 h2 => by
    rw [hθ]
    simp only
    rw [B.one_of_mem_closedBall (by simpa using h2), mul_one]
    refine smoothTransition.one_of_one_le ?_
    rw [le_sub_iff_add_le, le_div_iff₀ hρ₁]; linarith
  have hθ0 : ∀ p, p 2 ≤ ρ₁ / 2 → θ p = 0 := fun p h1 => by
    rw [hθ]
    simp only
    rw [smoothTransition.zero_of_nonpos, zero_mul]
    rw [sub_nonpos, div_le_iff₀ hρ₁]; linarith
  have hθT : ∀ p, T + 1 ≤ ‖p‖ → θ p = 0 := fun p h1 => by
    rw [hθ]
    simp only
    rw [B.zero_of_le_dist (by simpa using h1), mul_zero]
  have hθle : ∀ p, |θ p| ≤ 1 := fun p => by
    rw [hθ]
    simp only
    rw [abs_mul, abs_of_nonneg (smoothTransition.nonneg _), abs_of_nonneg B.nonneg]
    exact (mul_le_of_le_one_left B.nonneg (smoothTransition.le_one _)).trans B.le_one
  obtain ⟨L, hL⟩ := (hθc.fderiv ℝ).exists_bound_of_continuous (hθd.continuous_fderiv (by simp))
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  set A := 2 + (1 + 2 * (T + 1)) / (ρ₁ / 2) with hA
  have hA0 : 0 < A := by positivity
  refine ⟨(T + 1) * (1 + A ^ 2 * (2 * (1 + L ^ 2))), by positivity,
    fun h c hh h1 Φ hΦ hΦc => ?_⟩
  set g : E3 → ℝ := fun p => θ p * Φ p with hg
  have hgd : ContDiff ℝ ∞ g := hθd.mul hΦ
  have hgc : HasCompactSupport g := hΦc.mul_left
  set G : E3 → ℝ := fun ζ => g (unchart h c ζ) with hG
  have hu0 : ∀ ζ, 0 ≤ unchart h c ζ 2 := fun ζ => by simp [unchart]
  -- off the image of the chart `G` vanishes near the point
  have hoff : ∀ ζ, unchart h c ζ ∉ upper → G =ᶠ[𝓝 ζ] fun _ => 0 := by
    intro ζ hζ
    have h2 : unchart h c ζ 2 < ρ₁ / 2 := by
      have : unchart h c ζ 2 ≤ 0 := not_lt.1 hζ
      linarith
    have hc2 : Continuous fun ζ => unchart h c ζ 2 := by
      have := continuous_unchart (h := h) (c := c)
      fun_prop
    filter_upwards [(isOpen_lt hc2 continuous_const).mem_nhds h2] with y hy
    simp only [hG, hg, hθ0 _ (le_of_lt hy), zero_mul]
  have hGd : ContDiff ℝ ∞ G := by
    refine contDiff_iff_contDiffAt.2 fun ζ => ?_
    by_cases hζ : unchart h c ζ ∈ upper
    · exact hgd.contDiffAt.comp ζ (contDiffAt_unchart hζ)
    · exact contDiffAt_const.congr_of_eventuallyEq (hoff ζ hζ)
  have hup : ∀ ζ, ζ ∉ chart h c '' upper → unchart h c ζ ∉ upper := fun ζ hζ hc =>
    hζ ⟨_, hc, chart_unchart hh hc⟩
  have hGc : HasCompactSupport G := by
    refine HasCompactSupport.intro ((isCompact_closedBall (0 : E3) (T + 1)).image
      (continuous_chart (h := h) (c := c))) fun ζ hζ => ?_
    by_contra hne
    have hθne : θ (unchart h c ζ) ≠ 0 := fun h0 => hne (by simp [hG, hg, h0])
    have hU : unchart h c ζ ∈ upper := by
      by_contra hc
      exact hne (hoff ζ hc).self_of_nhds
    refine hζ ⟨unchart h c ζ, ?_, chart_unchart hh hU⟩
    rw [mem_closedBall_zero_iff]
    by_contra hc
    exact hθne (hθT _ (not_le.1 hc).le)
  have hGg : ∀ p ∈ upper, G (chart h c p) = g p := fun p hp => by
    simp only [hG, unchart_chart hh hp]
  have hDg : ∀ p, fderiv ℝ g p ≠ 0 → ρ₁ / 2 ≤ p 2 ∧ ‖p‖ ≤ T + 1 := by
    intro p hp
    constructor
    · by_contra hc
      refine hp ?_
      have : g =ᶠ[𝓝 p] fun _ => 0 := by
        have hc2 : Continuous fun p : E3 => p 2 := by fun_prop
        filter_upwards [(isOpen_lt hc2 continuous_const).mem_nhds (not_le.1 hc)] with y hy
        simp only [hg, hθ0 _ (le_of_lt hy), zero_mul]
      rw [this.fderiv_eq, fderiv_fun_const]; rfl
    · by_contra hc
      refine hp ?_
      have : g =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.1 hc)]
          with y hy
        simp only [hg, hθT _ (le_of_lt hy), zero_mul]
      rw [this.fderiv_eq, fderiv_fun_const]; rfl
  have hDG : ∀ p ∈ upper, ‖fderiv ℝ G (chart h c p)‖ ≤ A * √h * ‖fderiv ℝ g p‖ := by
    intro p hp
    have hchain : ∀ w, fderiv ℝ g p w = fderiv ℝ G (chart h c p) (chartD h p w) := fun w => by
      have e : g =ᶠ[𝓝 p] fun p => G (chart h c p) := by
        have hc2 : Continuous fun p : E3 => p 2 := by fun_prop
        filter_upwards [(isOpen_lt continuous_const hc2).mem_nhds hp] with y hy
        exact (hGg y hy).symm
      have d : HasFDerivAt (fun p => G (chart h c p)) (fderiv ℝ G (chart h c p) ∘L chartD h p) p :=
        (hGd.differentiable (by simp) _).hasFDerivAt.comp p (hasFDerivAt_chart hh p)
      rw [e.fderiv_eq, d.fderiv]; rfl
    have hsurj : ∀ v, ∃ w, chartD h p w = v := fun v => by
      obtain ⟨w, hw, -⟩ := exists_chartD_eq hh h1 (norm_nonneg p) hp le_rfl le_rfl v
      exact ⟨w, hw⟩
    by_cases h0 : fderiv ℝ g p = 0
    · have : fderiv ℝ G (chart h c p) = 0 := by
        ext v
        obtain ⟨w, rfl⟩ := hsurj v
        rw [← hchain, h0]; rfl
      simp [this, h0]
    · obtain ⟨h2, h3⟩ := hDg p h0
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      obtain ⟨w, rfl, hw⟩ := exists_chartD_eq hh h1 (by positivity) (by positivity) h2 h3 v
      rw [← hchain]
      calc _ ≤ ‖fderiv ℝ g p‖ * ‖w‖ := (fderiv ℝ g p).le_opNorm w
        _ ≤ ‖fderiv ℝ g p‖ * (A * √h * ‖chartD h p w‖) := by gcongr
        _ = _ := by ring
  refine ⟨G, hGd, hGc, fun p h2 h3 => ?_, ?_⟩
  · rw [hGg p (hρ₁.trans_le h2)]
    simp only [hg, hθ1 p h2 h3, one_mul]
  obtain ⟨i1, i2⟩ := integrable_test hΦ hΦc
  obtain ⟨j1, j2⟩ := integrable_test hgd hgc
  have hp2 : ∀ p : E3, p 2 ≤ ‖p‖ := fun p =>
    (le_abs_self _).trans (by simpa using PiLp.norm_apply_le p 2)
  have e1 : ∫ ζ, G ζ ^ 2 ≤ (h ^ 2)⁻¹ * ((T + 1) * ∫ p, g p ^ 2) := by
    rw [integral_chart (c := c) hh fun ζ hζ => by
      rw [(hoff ζ (hup ζ hζ)).self_of_nhds]; ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← integral_const_mul]
    refine (integral_mono_of_nonneg (g := fun p => (T + 1) * g p ^ 2) ?_
      (j1.const_mul _).integrableOn ?_).trans
      (setIntegral_le_integral (j1.const_mul _) (Eventually.of_forall fun p => by positivity))
    · filter_upwards [ae_restrict_mem measurableSet_upper] with p hp
      exact mul_nonneg (le_of_lt hp) (sq_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_upper] with p hp
      rw [hGg p hp]
      by_cases hT1 : T + 1 ≤ ‖p‖
      · simp [hg, hθT p hT1]
      · exact mul_le_mul_of_nonneg_right ((hp2 p).trans (not_le.1 hT1).le) (sq_nonneg _)
  have e2 : ∫ ζ, ‖fderiv ℝ G ζ‖ ^ 2 ≤ (h ^ 2)⁻¹ * ((T + 1) * (A ^ 2 *
      ∫ p, ‖fderiv ℝ g p‖ ^ 2)) := by
    rw [integral_chart (c := c) hh fun ζ hζ => by
      rw [(hoff ζ (hup ζ hζ)).fderiv_eq, fderiv_fun_const]; simp]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← integral_const_mul, ← integral_const_mul]
    refine (integral_mono_of_nonneg (g := fun p => (T + 1) * (A ^ 2 * ‖fderiv ℝ g p‖ ^ 2)) ?_
      ((j2.const_mul _).const_mul _).integrableOn ?_).trans
      (setIntegral_le_integral ((j2.const_mul _).const_mul _)
        (Eventually.of_forall fun p => by positivity))
    · filter_upwards [ae_restrict_mem measurableSet_upper] with p hp
      exact mul_nonneg (le_of_lt hp) (sq_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_upper] with p hp
      have hp0 : 0 < p 2 := hp
      have k1 : ‖fderiv ℝ G (chart h c p)‖ ^ 2 ≤ A ^ 2 * ‖fderiv ℝ g p‖ ^ 2 := by
        calc _ ≤ (A * √h * ‖fderiv ℝ g p‖) ^ 2 := by gcongr; exact hDG p hp
          _ = h * (A ^ 2 * ‖fderiv ℝ g p‖ ^ 2) := by rw [mul_pow, mul_pow, Real.sq_sqrt hh.le]; ring
          _ ≤ _ := mul_le_of_le_one_left (by positivity) h1
      by_cases h0 : fderiv ℝ g p = 0
      · rw [h0, norm_zero] at k1 ⊢
        have : ‖fderiv ℝ G (chart h c p)‖ ^ 2 = 0 :=
          le_antisymm (by simpa using k1) (sq_nonneg _)
        rw [this]; simp
      · have := (hp2 p).trans (hDg p h0).2
        gcongr
  have f1 : ∫ p, g p ^ 2 ≤ ∫ p, Φ p ^ 2 := integral_mono j1 i1 fun p => by
    simp only [hg, mul_pow]
    have : θ p ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (hθle p)
    exact mul_le_of_le_one_left (sq_nonneg _) this
  have f2 : ∫ p, ‖fderiv ℝ g p‖ ^ 2 ≤
      2 * (1 + L ^ 2) * ((∫ p, Φ p ^ 2) + ∫ p, ‖fderiv ℝ Φ p‖ ^ 2) := by
    rw [← integral_add i1 i2, ← integral_const_mul]
    refine integral_mono j2 ((i1.add i2).const_mul _) fun p => ?_
    have k : ‖fderiv ℝ g p‖ ≤ ‖fderiv ℝ Φ p‖ + L * |Φ p| := by
      have e : fderiv ℝ g p = θ p • fderiv ℝ Φ p + Φ p • fderiv ℝ θ p :=
        ((hθd.differentiable (by simp) p).hasFDerivAt.mul
          (hΦ.differentiable (by simp) p).hasFDerivAt).fderiv
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (hθle p)
      · rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hL p) (abs_nonneg _)
    calc _ ≤ (‖fderiv ℝ Φ p‖ + L * |Φ p|) ^ 2 := by gcongr
      _ ≤ _ := by
        rw [← sq_abs (Φ p)]
        nlinarith [sq_nonneg (‖fderiv ℝ Φ p‖ - L * |Φ p|), sq_nonneg (L * ‖fderiv ℝ Φ p‖),
          sq_nonneg |Φ p|]
  set N := (∫ p, Φ p ^ 2) + ∫ p, ‖fderiv ℝ Φ p‖ ^ 2 with hN
  have f3 : ∫ p, Φ p ^ 2 ≤ N := le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)
  calc _ ≤ (h ^ 2)⁻¹ * ((T + 1) * N) +
        (h ^ 2)⁻¹ * ((T + 1) * (A ^ 2 * (2 * (1 + L ^ 2) * N))) := by
        refine add_le_add (e1.trans ?_) (e2.trans ?_)
        · gcongr; exact f1.trans f3
        · gcongr
    _ = _ := by ring

end Chart

/-! ## The norm and the duality bound -/

/-- **The half-derivative norm in the global cap chart**: `N_h(F) = ∫ |𝓕 u|² / √(lam + π²|ξ|²)`,
where `u` is `scaled h c (framed O x₀ d F)`, that is `e^{D/h} F / p₂` in the coordinates
`(p₀/√h, p₁/√h, D/h)`, `p = O (z + d x₀)`. The weight is `halfWeight lam` of
`HalfSobolevDomainWiring3D`. -/
def capHalfNorm (lam : ℝ) (O : E3 ≃ₗᵢ[ℝ] E3) (x₀ : E3) (d c h : ℝ) (F : E3 → ℝ) : ℝ :=
  ∫ ξ, ‖𝓕 (fun ζ => (scaled h c (framed O x₀ d F) ζ : ℂ)) ξ‖ ^ 2 / √(lam + π ^ 2 * ‖ξ‖ ^ 2)

theorem capHalfNorm_nonneg (lam : ℝ) (O : E3 ≃ₗᵢ[ℝ] E3) (x₀ : E3) (d c h : ℝ) (F : E3 → ℝ) :
    0 ≤ capHalfNorm lam O x₀ d c h F :=
  integral_nonneg fun _ => div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)

section Main

variable {h d r η ρ₁ lam : ℝ} {x₀ : E3} {O : E3 ≃ₗᵢ[ℝ] E3}

/-- A bounded function on a lens is bounded with compact support in the chart. -/
theorem scaled_cap_mem {F : E3 → ℝ} (hF : CapFn x₀ d r η F) (hh : 0 < h) (hρ₁ : 0 < ρ₁)
    (hx : ‖x₀‖ = r) (hd : 0 ≤ d) (hlens : ∀ z ∈ lensCap x₀ d r η, ρ₁ ≤ O (z + d • x₀) 2) (c : ℝ) :
    Integrable (fun ζ => (scaled h c (framed O x₀ d F) ζ : ℂ)) ∧
      MemLp (fun ζ => (scaled h c (framed O x₀ d F) ζ : ℂ)) 2 := by
  obtain ⟨hFm, ⟨m, hm⟩, hF0⟩ := hF
  have hr : 0 ≤ r := hx ▸ norm_nonneg _
  have hcap : ∀ z, F z ≠ 0 → z ∈ lensCap x₀ d r η := fun z hz => by
    by_contra hc; exact hz (hF0 z hc)
  have hb : InBox O x₀ d h ((1 + d) * r / √h) ρ₁ F := by
    intro z hz
    refine ⟨?_, hlens z (hcap z hz)⟩
    rw [div_pow, Real.sq_sqrt hh.le, div_mul_cancel₀ _ hh.ne']
    have h1 : ‖O (z + d • x₀)‖ ≤ (1 + d) * r := by
      rw [O.norm_map]
      have h2 := norm_add_le z (d • x₀)
      rw [norm_smul, hx, Real.norm_of_nonneg hd] at h2
      linarith [(hcap z hz).1]
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [norm_sq_eq_tanSq] at h2
    nlinarith [sq_nonneg (O (z + d • x₀) 2)]
  have hM : 0 ≤ (1 + d) * r / √h := by positivity
  have hFr : ∀ z, r < ‖z‖ → F z = 0 := fun z hz => hF0 z fun hc => absurd hc.1 (not_le.2 hz)
  obtain ⟨b, B, h1, h2⟩ := scaled_bound (c := c) hh hρ₁ hM hb hFr hx hd hm
  have hcs : HasCompactSupport fun ζ => (scaled h c (framed O x₀ d F) ζ : ℂ) :=
    HasCompactSupport.intro (isCompact_closedBall 0 B) fun ζ hζ => by
      rw [h2 ζ hζ, Complex.ofReal_zero]
  have hbd : ∀ p, MemLp (fun ζ => (scaled h c (framed O x₀ d F) ζ : ℂ)) p := fun p =>
    hcs.memLp_of_bound (Complex.measurable_ofReal.comp (measurable_scaled
      (measurable_framed hFm))).aestronglyMeasurable b (Eventually.of_forall fun ζ => by
        rw [Complex.norm_real]; exact h1 ζ)
  exact ⟨memLp_one_iff_integrable.1 (hbd 1), hbd 2⟩

/-- **The duality bound**, with its gain in `h`:
`(∫ e^{D/h} F φ)² ≤ K h² ‖φ‖²_{H¹} N_h(F)` for bounded `F` on a lens on which `p₂ ≥ ρ₁`. -/
theorem exists_cap_duality (hl : 0 < lam) (hr : 0 < r) (hρ₁ : 0 < ρ₁) (hx : ‖x₀‖ = r) (hd : 0 ≤ d)
    (hlens : ∀ z ∈ lensCap x₀ d r η, ρ₁ ≤ O (z + d • x₀) 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ F, CapFn x₀ d r η F → ∀ φ : E3 → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∫ z, Real.exp (capDepth x₀ d r η z / h) * F z * φ z) ^ 2 ≤
          K * h ^ 2 * ((∫ z, φ z ^ 2) + ∫ z, ‖fderiv ℝ φ z‖ ^ 2) *
            capHalfNorm lam O x₀ d ((1 + d) * r - η) h F := by
  obtain ⟨C, hC, htest⟩ := exists_chart_test (T := (1 + d) * r) (by positivity) hρ₁
  refine ⟨(1 + lam) * C, by positivity, fun h hh h1 F hF φ hφ hφc => ?_⟩
  set c := (1 + d) * r - η with hc
  obtain ⟨hu1, hu2⟩ := scaled_cap_mem hF hh hρ₁ hx hd hlens c
  set u := scaled h c (framed O x₀ d F) with hu
  -- the test function in the rotated coordinates
  set e : E3 → E3 := fun p => O.symm p - d • x₀ with he
  have hep : MeasurePreserving e volume volume :=
    (measurePreserving_sub_right volume (d • x₀)).comp O.symm.measurePreserving
  have heq : ∀ H : E3 → ℝ, ∫ p, H (e p) = ∫ z, H z := fun H => by
    calc ∫ p, H (e p) = ∫ p, (fun z => H (z - d • x₀)) (O.symm p) := rfl
      _ = ∫ z, H (z - d • x₀) :=
        O.symm.measurePreserving.integral_comp O.symm.toHomeomorph.measurableEmbedding
          fun z => H (z - d • x₀)
      _ = _ := integral_sub_right_eq_self _ _
  have hed : ContDiff ℝ ∞ e := O.symm.contDiff.sub contDiff_const
  set Φ : E3 → ℝ := fun p => φ (e p) with hΦ
  have hΦd : ContDiff ℝ ∞ Φ := hφ.comp hed
  have hΦc : HasCompactSupport Φ := hφc.comp_homeomorph
    (O.symm.toHomeomorph.trans (Homeomorph.subRight (d • x₀)))
  have hDΦ : ∀ p, ‖fderiv ℝ Φ p‖ ≤ ‖fderiv ℝ φ (e p)‖ := fun p => by
    have d1 : HasFDerivAt e (O.symm.toContinuousLinearEquiv : E3 →L[ℝ] E3) p :=
      (O.symm.toContinuousLinearEquiv.hasFDerivAt (x := p)).sub_const _
    have d2 : HasFDerivAt Φ (fderiv ℝ φ (e p) ∘L
        (O.symm.toContinuousLinearEquiv : E3 →L[ℝ] E3)) p :=
      (hφ.differentiable (by simp) (e p)).hasFDerivAt.comp p d1
    rw [d2.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    refine ((fderiv ℝ φ (e p)).le_opNorm _).trans_eq ?_
    congr 1
    exact O.symm.norm_map v
  obtain ⟨G, hGd, hGc, hGΦ, hGn⟩ := htest h c hh h1 Φ hΦd hΦc
  -- the pairing in the chart
  have hsupp : ∀ p, framed O x₀ d F p ≠ 0 → ρ₁ ≤ p 2 ∧ ‖p‖ ≤ (1 + d) * r := by
    intro p hp
    have h2 : O.symm p - d • x₀ ∈ lensCap x₀ d r η := by
      by_contra hc; exact hp (hF.2.2 _ hc)
    refine ⟨by simpa using hlens _ h2, ?_⟩
    exact framed_norm_le (fun z hz => hF.2.2 z fun hc => absurd hc.1 (not_le.2 hz)) hx hd hp
  have hI : ∫ ζ, u ζ * G ζ =
      (h ^ 2)⁻¹ * ∫ z, Real.exp (capDepth x₀ d r η z / h) * F z * φ z := by
    rw [hu, integral_scaled hh fun p hp => hρ₁.trans_le (hsupp p hp).1,
      ← heq fun z => Real.exp (capDepth x₀ d r η z / h) * F z * φ z]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only
    by_cases hp : framed O x₀ d F p = 0
    · have : F (e p) = 0 := hp
      rw [hp, this]; simp
    · rw [hGΦ p (hsupp p hp).1 (hsupp p hp).2]
      have e1 : capDepth x₀ d r η (e p) / h = chart h c p 2 := by
        simp only [capDepth, he, sub_add_cancel, O.symm.norm_map, chart_two, hc]
        field_simp
      rw [e1]; rfl
  set I := ∫ z, Real.exp (capDepth x₀ d r η z / h) * F z * φ z with hId
  -- the test function as a Schwartz function
  have hGCd : ContDiff ℝ ∞ fun ζ => (G ζ : ℂ) := Complex.ofRealCLM.contDiff.comp hGd
  have hGCc : HasCompactSupport fun ζ => (G ζ : ℂ) :=
    hGc.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero
  set Gs : 𝓢(E3, ℂ) := hGCc.toSchwartzMap hGCd with hGs
  have hGsv : ∀ ζ, Gs ζ = (G ζ : ℂ) := fun ζ => rfl
  have hdu := sq_pairing_le hl hu1 hu2 Gs
  have hP : ∫ ζ, conj (Gs ζ) * (u ζ : ℂ) = (((h ^ 2)⁻¹ * I : ℝ) : ℂ) := by
    rw [← hI, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    simp only [hGsv, Complex.conj_ofReal]
    push_cast; ring
  rw [hP, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hdu
  obtain ⟨i1, i2⟩ := integrable_test hGd hGc
  have n1 : ∫ ζ, ‖Gs ζ‖ ^ 2 = ∫ ζ, G ζ ^ 2 := by simp [hGsv]
  have n2 : ∫ ζ, ‖fderiv ℝ Gs ζ‖ ^ 2 ≤ ∫ ζ, ‖fderiv ℝ G ζ‖ ^ 2 := by
    refine integral_mono (integrable_norm_fderiv_sq Gs) i2 fun ζ => ?_
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_fderiv_ofReal_le (hGd.differentiable (by simp) ζ)) 2
  obtain ⟨j1, j2⟩ := integrable_test hφ hφc
  have m1 : ∫ p, Φ p ^ 2 = ∫ z, φ z ^ 2 := heq fun z => φ z ^ 2
  have m2 : ∫ p, ‖fderiv ℝ Φ p‖ ^ 2 ≤ ∫ z, ‖fderiv ℝ φ z‖ ^ 2 := by
    rw [← heq fun z => ‖fderiv ℝ φ z‖ ^ 2]
    exact integral_mono (integrable_test hΦd hΦc).2 (hep.integrable_comp_of_integrable j2)
      fun p => pow_le_pow_left₀ (norm_nonneg _) (hDΦ p) 2
  set P := (∫ z, φ z ^ 2) + ∫ z, ‖fderiv ℝ φ z‖ ^ 2 with hPd
  set N := capHalfNorm lam O x₀ d c h F with hN
  have hN0 : 0 ≤ N := capHalfNorm_nonneg _ _ _ _ _ _ _
  have key : ((h ^ 2)⁻¹ * I) ^ 2 ≤ N * ((1 + lam) * (C / h ^ 2 * P)) := by
    refine hdu.trans (mul_le_mul_of_nonneg_left ?_ hN0)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [n1]
    refine (add_le_add le_rfl n2).trans (hGn.trans ?_)
    rw [m1]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl m2) (by positivity)
  calc I ^ 2 = h ^ 4 * ((h ^ 2)⁻¹ * I) ^ 2 := by field_simp
    _ ≤ h ^ 4 * (N * ((1 + lam) * (C / h ^ 2 * P))) := by gcongr
    _ = _ := by field_simp

/-- The part of a lens with `d > 0` seen from its axis: `p₂` is bounded below. With `O x₀ = r e₂`
and `c = (1 + d) r - η`, `p₂ ≥ (c² - (1 - d²) r²) / (2 d r)` on the lens. -/
theorem lens_third_coord (hr : 0 < r) (hx : ‖x₀‖ = r) (hd : 0 < d) (hc : 0 ≤ (1 + d) * r - η)
    (hO : O x₀ = r • EuclideanSpace.single 2 1) {z : E3} (hz : z ∈ lensCap x₀ d r η) :
    (((1 + d) * r - η) ^ 2 - (1 - d ^ 2) * r ^ 2) / (2 * d * r) ≤ O (z + d • x₀) 2 := by
  have h1 : O (z + d • x₀) 2 = inner ℝ z x₀ / r + d * r := by
    have h2 : inner ℝ (O z) (O x₀) = r * O z 2 := by
      rw [hO, inner_smul_right, EuclideanSpace.inner_single_right]; simp
    rw [O.inner_map_map] at h2
    rw [map_add, map_smul, hO, h2]
    simp
    field_simp
  have h3 : ‖z + d • x₀‖ ^ 2 = ‖z‖ ^ 2 + 2 * d * inner ℝ z x₀ + d ^ 2 * r ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, hx, Real.norm_of_nonneg hd.le]; ring
  have h4 := pow_le_pow_left₀ hc hz.2.le 2
  have h5 := pow_le_pow_left₀ (norm_nonneg _) hz.1 2
  rw [h1, div_le_iff₀ (by positivity)]
  field_simp
  nlinarith

/-- **The hypothesis `hdual` of `lensCapCoercivity_of_boxes`** for `N = capHalfNorm`, with exponent
`k = 0`, on every lens with `d > 0` and `(1 - d²) r² < ((1 + d) r - η)²`. -/
theorem exists_hdual (hl : 0 < lam) (hr : 0 < r) (hx : ‖x₀‖ = r) (hd : 0 < d)
    (hc : 0 ≤ (1 + d) * r - η) (hlens : (1 - d ^ 2) * r ^ 2 < ((1 + d) * r - η) ^ 2)
    (hO : O x₀ = r • EuclideanSpace.single 2 1) :
    ∃ cd : ℝ, 0 < cd ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ F, CapFn x₀ d r η F → ∀ φ : E3 → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
        cd * h ^ 0 * (∫ z, Real.exp (capDepth x₀ d r η z / h) * F z * φ z) ^ 2 ≤
          ((∫ z, φ z ^ 2) + ∫ z, ‖fderiv ℝ φ z‖ ^ 2) *
            capHalfNorm lam O x₀ d ((1 + d) * r - η) h F := by
  obtain ⟨K, hK, hdu⟩ := exists_cap_duality (lam := lam) hl hr
    (div_pos (sub_pos.2 hlens) (by positivity : 0 < 2 * d * r)) hx hd.le
    fun z hz => lens_third_coord hr hx hd hc hO hz
  refine ⟨K⁻¹, inv_pos.2 hK, fun h hh h1 F hF φ hφ hφc => ?_⟩
  have key := hdu h hh h1 F hF φ hφ hφc
  set I := ∫ z, Real.exp (capDepth x₀ d r η z / h) * F z * φ z
  set P := (∫ z, φ z ^ 2) + ∫ z, ‖fderiv ℝ φ z‖ ^ 2
  set N := capHalfNorm lam O x₀ d ((1 + d) * r - η) h F
  have hP : 0 ≤ P := add_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _)
  have hN : 0 ≤ N := capHalfNorm_nonneg _ _ _ _ _ _ _
  rw [pow_zero, mul_one, inv_mul_le_iff₀ hK]
  calc I ^ 2 ≤ K * h ^ 2 * P * N := key
    _ ≤ K * 1 * P * N := by gcongr; exact pow_le_one₀ hh.le h1
    _ = _ := by ring

end Main

/-! ## The patching theorem with this norm -/

section Patch

variable {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R r d η c₀ C M K lam : ℝ} {x₀ : E3}
  {O : E3 ≃ₗᵢ[ℝ] E3}

/-- **`lensCapCoercivity_of_boxes` in the global chart norm.** The duality bound and the sign of the
norm are discharged. The box bound, the defect bound, the summing bound and the integrability remain
hypotheses, all for `N = capHalfNorm`. -/
theorem lensCapCoercivity_of_boxes_capHalfNorm (hR : 0 < R) (hc₀ : 0 < c₀) (hC : 0 < C)
    (hM : 0 ≤ M) (hK0 : 0 ≤ K) (hconv : 3 / (2 * c₀) * M * R < 1)
    (hg : CollarMetricBounds g Dg r₀ R c₀ C M) (hK : DerivLipschitz Dg R K)
    (hl : 0 < lam) (hr : 0 < r) (hx : ‖x₀‖ = r) (hd : 0 < d) (hcη : 0 ≤ (1 + d) * r - η)
    (hlens : (1 - d ^ 2) * r ^ 2 < ((1 + d) * r - η) ^ 2)
    (hO : O x₀ = r • EuclideanSpace.single 2 1)
    {S B h₀ : ℝ} {W : ℝ → E3 → Dir → ℝ} (hh₀ : 0 < h₀) (hh₁ : h₀ ≤ 1)
    (hWB : ∀ h z w, |W h z w| ≤ B)
    (hWS : ∀ h ∈ Ioo 0 h₀, ∀ z ∈ lensCap x₀ d r η, ∀ w, W h z w ≠ 0 →
      inner ℝ (z + d • x₀) (launch g z w) ^ 2 ≤ S ^ 2 * h)
    {ι : Type*} (s : ℝ → Finset ι) (χ : ℝ → ι → E3 → ℝ) (hχm : ∀ h j, Measurable (χ h j))
    (hχ1 : ∀ h x, ∑ j ∈ s h, χ h j x ^ 2 ≤ 1)
    (hχcap : ∀ h, ∀ x ∈ lensCap x₀ d r η, ∑ j ∈ s h, χ h j x ^ 2 = 1)
    {c Cov ε : ℝ} (hc : 0 < c) (hCov : 0 < Cov) (hε : ε ≤ c / Cov)
    (hbox : ∀ h ∈ Ioo 0 h₀, ∀ F, CapFn x₀ d r η F → ∀ j ∈ s h,
      c * capHalfNorm lam O x₀ d ((1 + d) * r - η) h (fun y => χ h j y * F y) ≤
        (h ^ 3)⁻¹ * capForm g Dg r₀ R x₀ d r η W h (fun y => χ h j y * F y))
    (hdef : ∀ h ∈ Ioo 0 h₀, ∀ F, CapFn x₀ d r η F →
      (h ^ 3)⁻¹ * |capDefect g Dg r₀ R x₀ d r η W h (s h) (χ h) F| ≤
        ε * capHalfNorm lam O x₀ d ((1 + d) * r - η) h F)
    (hsum : ∀ h ∈ Ioo 0 h₀, ∀ F, CapFn x₀ d r η F →
      capHalfNorm lam O x₀ d ((1 + d) * r - η) h F ≤
        Cov * ∑ j ∈ s h, capHalfNorm lam O x₀ d ((1 + d) * r - η) h (fun y => χ h j y * F y))
    (hint : ∀ h ∈ Ioo 0 h₀, ∀ F, CapFn x₀ d r η F →
      PatchIntegrable g Dg r₀ R x₀ d r η W h (s h) (χ h) F) :
    LensCapCoercivity g Dg r₀ R x₀ d r η := by
  obtain ⟨cd, hcd, hdual⟩ := exists_hdual (lam := lam) hl hr hx hd hcη hlens hO
  exact lensCapCoercivity_of_boxes hR hc₀ hC hM hK0 hconv hg hK hh₀ hWB hWS s χ hχm hχ1 hχcap
    (capHalfNorm lam O x₀ d ((1 + d) * r - η)) (k := 0) hc hCov hcd hε
    (fun h _ F _ => capHalfNorm_nonneg _ _ _ _ _ h F) hbox hdef hsum
    (fun h hh F hF φ hφ hφc => hdual h hh.1 (hh.2.le.trans hh₁) F hF φ hφ hφc) hint

end Patch

end MathlibExt.Analysis.Scattering.GlobalCapDuality3D
