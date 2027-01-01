/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CollarSlabPoincare3D
public import MathlibExt.Analysis.Scattering.CollarChristoffelBounds3D

/-!
# `OuterPoincareDsF K` for every chart class (tensor rigidity, collar constants CC3)

Discharges #1742's named hypothesis `CollarDecayDsF3D.OuterPoincareDsF K` from the slab
estimate `CollarSlabPoincare3D.slab_poincare_graph` with class-uniform constants:

* `hc_of_le`, `ynorm_lt_of_mem_region`: for `η ≤ η₁(K)` the chart region (the lens) lies in
  `{0 < x < (1 + λ₂) η, |y| < Y_max}` and the condition `hc` of `polar_aligned` holds (from the
  class field `hc_margin`);
* `aligned_class`: every chart of height `η ≤ η₁` is `Aligned` with one `G` (from
  `CollarChristoffelBounds3D.chr_bounds_class_at`, the metric bounds taken at the chart's own
  points, which lie in `Ucol` by K6 `cap_sub`) and one `D` (from `polarD`);
* `outerPoincareDsF`: `OuterPoincareDsF K` with `CP = 100 / F₀²`, and so `ctInstanceDsF`:
  #1742's `CTInstanceDsF K` with no hypothesis.
-/

@[expose] public section

noncomputable section

/-- Instance search does not reach the norms on the iterated spaces of continuous linear maps on
its own; these local instances (the standard ones) let it. -/
noncomputable local instance instNACGBilOP :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
  inferInstance

noncomputable local instance instNSBilOP :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
  inferInstance

noncomputable local instance instNACGTriOP :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
  inferInstance

noncomputable local instance instNSTriOP :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
  inferInstance

noncomputable local instance instNACGVecOP :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3)) :=
  inferInstance

noncomputable local instance instNSVecOP :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3)) :=
  inferInstance


open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal

namespace MathlibExt.Analysis.Scattering.CollarOuterPoincareClass3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D
open MathlibExt.Analysis.Scattering.PolarCapCollarGeom3D (norm_Ψ_sq ynorm)

/-! ## The lens -/

/-- **`hc` at small height** from its `η → 0` limit: if `m ≤ hcLim r d` and
`η (2 (1 + d) r + 2 r λ₂ + λ₂²) ≤ m / 2` with `0 ≤ η ≤ 1`, then
`s₀² + d² r² - (r + λ₂ η)² ≥ m / 2`. -/
theorem hc_margin_of_le {rr d η l₂ m : ℝ}
    (hm : m ≤ TensorChartClass3D.ChartClass.hcLim rr d) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hsmall : η * (2 * (1 + d) * rr + 2 * rr * l₂ + l₂ ^ 2) ≤ m / 2) :
    m / 2 ≤ s₀ rr d η ^ 2 + d ^ 2 * rr ^ 2 - (rr + l₂ * η) ^ 2 := by
  unfold TensorChartClass3D.ChartClass.hcLim at hm
  simp only [s₀]
  have h1 : l₂ ^ 2 * η ^ 2 ≤ l₂ ^ 2 * η := by
    have := mul_le_mul_of_nonneg_left hη1 (mul_nonneg (sq_nonneg l₂) hη0)
    nlinarith
  nlinarith [sq_nonneg η]

/-- **The lens is bounded in `y`**: on the region, `|y| < 2 d r ρ / m` whenever
`0 < m ≤ s₀² + d² r² - (r + η₂)²`. -/
theorem ynorm_lt_of_mem_region {O : E3 ≃ₗᵢ[ℝ] E3} {rr d η η₂ m : ℝ} (hs : 0 < s₀ rr d η)
    (hm : 0 < m)
    (hmar : m ≤ s₀ rr d η ^ 2 + d ^ 2 * rr ^ 2 - (rr + η₂) ^ 2) {w : E3}
    (hw : w ∈ region O rr d η η₂) : ynorm w < 2 * d * rr * ρc rr d η w / m := by
  obtain ⟨hx, hΨ⟩ := hw
  have hsq := norm_Ψ_sq (O := O) hs w
  have hρ := ρc_pos hs w
  have hρs : s₀ rr d η ≤ ρc rr d η w := by rw [ρc_eq]; linarith
  set q := √(1 + w 1 ^ 2 + w 2 ^ 2)
  have hq : 0 < q := Real.sqrt_pos.2 (by positivity)
  have hΨ2 : ‖Ψ O rr d η w‖ ^ 2 < (rr + η₂) ^ 2 :=
    pow_lt_pow_left₀ hΨ (norm_nonneg _) two_ne_zero
  have hs2 : s₀ rr d η ^ 2 ≤ ρc rr d η w ^ 2 := pow_le_pow_left₀ hs.le hρs 2
  have hlt : m < 2 * d * rr * ρc rr d η w / q := by
    rw [hsq] at hΨ2; linarith
  have hyq : ynorm w ≤ q := Real.sqrt_le_sqrt (by linarith)
  have hqm : q < 2 * d * rr * ρc rr d η w / m := by
    rw [lt_div_iff₀ hm]
    rw [lt_div_iff₀ hq] at hlt
    linarith
  exact hyq.trans_lt hqm

/-! ## The metric bounds at a cap point -/

theorem abs_apply2_le {L : E3 →L[ℝ] E3 →L[ℝ] ℝ} {B : ℝ} (hL : ‖L‖ ≤ B) (x y : E3) :
    |L x y| ≤ B * ‖x‖ * ‖y‖ := by
  rw [← Real.norm_eq_abs]
  refine (L.le_opNorm₂ x y).trans ?_
  gcongr

theorem abs_apply3_le {L : E3 →L[ℝ] E3 →L[ℝ] E3 →L[ℝ] ℝ} {B : ℝ} (hL : ‖L‖ ≤ B)
    (v x y : E3) : |L v x y| ≤ B * ‖v‖ * ‖x‖ * ‖y‖ := by
  rw [← Real.norm_eq_abs]
  refine ((L v).le_opNorm₂ x y).trans ?_
  have := (L.le_opNorm v).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg v))
  gcongr

theorem abs_apply4_le {L : E3 →L[ℝ] E3 →L[ℝ] E3 →L[ℝ] E3 →L[ℝ] ℝ} {B : ℝ} (hL : ‖L‖ ≤ B)
    (v' v x y : E3) : |L v' v x y| ≤ B * ‖v'‖ * ‖v‖ * ‖x‖ * ‖y‖ := by
  rw [← Real.norm_eq_abs]
  refine ((L v' v).le_opNorm₂ x y).trans ?_
  have h1 := (L.le_opNorm v').trans (mul_le_mul_of_nonneg_right hL (norm_nonneg v'))
  have h2 := ((L v').le_opNorm v).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg v))
  gcongr

/-! ## The class constants -/

open MathlibExt.Analysis.Scattering.ScatPoincare3D (Aligned polar_aligned polarD)
open MathlibExt.Analysis.Scattering.SmallEtaChartFamily3D (abs_Γs_le)
open MathlibExt.Analysis.Scattering.CollarChristoffelBounds3D (chr_bounds_class_at X0)
open MathlibExt.Analysis.Scattering.LocalInjectivity3D (ChartAt)

/-- The `Aligned` structure of a class chart, from a `Γs` bound and a `polarD` bound. -/
theorem aligned_of_bounds {K : LocalInjectivity3D.ChartClass} (c : ChartAt K) {G D : ℝ}
    (hG0 : 0 ≤ G) (hD0 : 0 ≤ D)
    (hcc : (c.rr + K.l₂ * c.η) ^ 2 < s₀ c.rr c.d c.η ^ 2 + c.d ^ 2 * c.rr ^ 2)
    (hΓ : ∀ z ∈ c.ch.region, ∀ k i j, |c.ch.Γs z k i j| ≤ G)
    (hD : polarD c.O c.rr c.d (K.l₂ * c.η) K.r ≤ D) : Aligned c.ch K.r G D := by
  have hl₂ : 0 < K.l₂ := by have := K.lateral_room; linarith [K.lt_pos, K.lw_pos]
  obtain ⟨G', hA⟩ := polar_aligned (O := c.O) (Gm := c.G) (hGm := c.mem.metric) c.s₀_pos
    c.mem.d_pos c.mem.rr_pos (mul_nonneg hl₂.le c.η_pos.le) hcc K.r
  exact ⟨hG0, hD0, hA.frame_x_zero, hA.frame_x_ne, hΓ, fun z hz i => (hA.divW_le z hz i).trans hD⟩

/-- The metric bounds of the class at a chart point (K6), in the form of `chr_bounds_class_at`. -/
theorem metric_bounds_at {K : LocalInjectivity3D.ChartClass} (c : ChartAt K)
    (hηbar : c.η ∈ Ioc 0 K.ηbar) {z : E3} (hz : z ∈ c.ch.region) :
    (∀ x y, |c.G (Ψ c.O c.rr c.d c.η z) x y| ≤ K.B * ‖x‖ * ‖y‖) ∧
    (∀ u x y, |fderiv ℝ c.G (Ψ c.O c.rr c.d c.η z) u x y| ≤ K.B * ‖u‖ * ‖x‖ * ‖y‖) ∧
    (∀ u' u x y, |fderiv ℝ (fderiv ℝ c.G) (Ψ c.O c.rr c.d c.η z) u' u x y| ≤
      K.B * ‖u'‖ * ‖u‖ * ‖x‖ * ‖y‖) ∧
    (∀ x, K.cG * ‖x‖ ^ 2 ≤ c.G (Ψ c.O c.rr c.d c.η z) x x) := by
  have hz' : z ∈ region c.O c.rr c.d c.η (K.l₂ * c.η) := hz
  refine ⟨abs_apply2_le ?_, abs_apply3_le ?_, abs_apply4_le ?_, c.mem.coercive_cap hηbar hz'⟩
  · rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
    exact c.mem.c4_cap hηbar hz' (by norm_num)
  · rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
    exact c.mem.c4_cap hηbar hz' (by norm_num)
  · rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
    exact c.mem.c4_cap hηbar hz' (by norm_num)

/-- The lens facts of a class chart of height `η ≤ η₁`: `x < X`, `ρ ≤ (1 + d₊) r₊ + X`,
`|y| ≤ Y_max`, given the hc margin `m₄ / 2`. -/
theorem lens_of_class {K : LocalInjectivity3D.ChartClass} (c : ChartAt K) {η₁ : ℝ}
    (hc : c.η ≤ η₁)
    (hmar : K.m₄ / 2 ≤ s₀ c.rr c.d c.η ^ 2 + c.d ^ 2 * c.rr ^ 2 - (c.rr + K.l₂ * c.η) ^ 2)
    {z : E3} (hz : z ∈ c.ch.region) :
    0 ≤ xc c.rr c.d c.η z ∧ xc c.rr c.d c.η z ≤ (1 + K.l₂) * η₁ ∧
      ρc c.rr c.d c.η z ≤ (1 + K.dhi) * K.rhi + (1 + K.l₂) * η₁ ∧
      ynorm z ≤ 2 * K.dhi * K.rhi * ((1 + K.dhi) * K.rhi + (1 + K.l₂) * η₁) / (K.m₄ / 2) := by
  have hl₂ : 0 < K.l₂ := by have := K.lateral_room; linarith [K.lt_pos, K.lw_pos]
  have hr := c.mem.rr_mem
  have hd := c.mem.d_mem
  have hrr0 : 0 < c.rr := c.mem.rr_pos
  have hd0 : 0 ≤ c.d := c.mem.d_pos.le
  have hdhi : 0 ≤ K.dhi := hd0.trans hd.2
  have hrhi : 0 ≤ K.rhi := hrr0.le.trans hr.2
  have hz' : z ∈ region c.O c.rr c.d c.η (K.l₂ * c.η) := hz
  have hx0 : 0 ≤ xc c.rr c.d c.η z := hz'.1.le
  have hxX : xc c.rr c.d c.η z ≤ (1 + K.l₂) * η₁ := by
    have := (CollarDecayDsF3D.chart_x_lt_of_mem_region c hz).2
    have h2 : (1 + K.l₂) * c.η ≤ (1 + K.l₂) * η₁ := mul_le_mul_of_nonneg_left hc (by positivity)
    exact (this.trans_le h2).le
  have hρ : ρc c.rr c.d c.η z ≤ (1 + K.dhi) * K.rhi + (1 + K.l₂) * η₁ := by
    rw [ρc_eq]; simp only [s₀]
    have := mul_le_mul (by linarith [hd.2] : 1 + c.d ≤ 1 + K.dhi) hr.2 hrr0.le (by linarith)
    linarith [c.η_pos]
  refine ⟨hx0, hxX, hρ, ?_⟩
  have h1 := ynorm_lt_of_mem_region (m := K.m₄ / 2) c.s₀_pos (by linarith [K.m₄_pos]) hmar hz'
  refine h1.le.trans (div_le_div_of_nonneg_right ?_ (by linarith [K.m₄_pos]))
  have hρ0 := ρc_pos c.s₀_pos z
  have e1 : c.d * c.rr ≤ K.dhi * K.rhi := mul_le_mul hd.2 hr.2 hrr0.le hdhi
  have e2 := mul_le_mul e1 hρ hρ0.le (mul_nonneg hdhi hrhi)
  linarith

/-- **`OuterPoincareDsF K` holds for every chart class** (#1742's named hypothesis), with
`CP = 100 / F₀²` and `F₀ = 1 + 8 D + 19 G` for the class constants `G` (Christoffel, via
`chr_bounds_class_at` at the chart's own points) and `D` (`polarD`). -/
theorem outerPoincareDsF (K : LocalInjectivity3D.ChartClass) :
    CollarDecayDsF3D.OuterPoincareDsF K := by
  have hl₂ : 0 < K.l₂ := by have := K.lateral_room; linarith [K.lt_pos, K.lw_pos]
  have hrlo := K.rlo_pos
  have hdlo := K.dlo_pos
  have hm₄ := K.m₄_pos
  have hrhi : 0 < K.rhi := hrlo.trans_le K.rlo_le
  have hdhi : 0 < K.dhi := hdlo.trans_le K.dlo_le
  obtain ⟨Cm, hCm⟩ : ∃ Cm, Cm = 2 * (1 + K.dhi) * K.rhi + 2 * K.rhi * K.l₂ + K.l₂ ^ 2 :=
    ⟨_, rfl⟩
  have hCm0 : 0 ≤ Cm := by rw [hCm]; positivity
  obtain ⟨η₁, hη₁⟩ : ∃ η₁, η₁ = min K.ηbar (min (1 / 2) (min ((1 + K.dlo) * K.rlo / 2)
      (K.m₄ / (2 * (Cm + 1))))) := ⟨_, rfl⟩
  have hη1 : 0 < η₁ := by
    rw [hη₁]
    exact lt_min K.ηbar_pos (lt_min (by norm_num) (lt_min (by positivity) (by positivity)))
  have hη1b : η₁ ≤ K.ηbar := hη₁ ▸ min_le_left _ _
  have hη1h : η₁ ≤ 1 / 2 := hη₁ ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hη1r : η₁ ≤ (1 + K.dlo) * K.rlo / 2 :=
    hη₁ ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη1m : η₁ ≤ K.m₄ / (2 * (Cm + 1)) :=
    hη₁ ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hη1lt : η₁ < (1 + K.dlo) * K.rlo := by
    have : 0 < (1 + K.dlo) * K.rlo := by positivity
    linarith
  have hX : 0 ≤ (1 + K.l₂) * η₁ := by positivity
  obtain ⟨D1, D2, D3, σ, hD1, hD2, hD3, hσ, hcb⟩ := chr_bounds_class_at (rlo := K.rlo)
    (rhi := K.rhi) (dlo := K.dlo) (dhi := K.dhi) (η₀ := η₁) (X := (1 + K.l₂) * η₁)
    (Ymax := 2 * K.dhi * K.rhi * ((1 + K.dhi) * K.rhi + (1 + K.l₂) * η₁) / (K.m₄ / 2))
    hrlo hdlo.le hη1.le hη1lt hX
  obtain ⟨Cref, hCref⟩ : ∃ Cref, Cref = X0 K.B K.cG D1 D2 σ := ⟨_, rfl⟩
  have hCref0 : 0 ≤ Cref := by
    have := K.B_nonneg; have := K.cG_pos
    rw [hCref]; simp only [X0]; positivity
  obtain ⟨G, hGdef⟩ : ∃ G, G = 2 * ((1 + K.l₂) * η₁) +
      ((1 + K.dhi) * K.rhi + (1 + K.l₂) * η₁) * Cref := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by rw [hGdef]; positivity
  obtain ⟨D, hDdef⟩ : ∃ D, D = (3 + |2 * K.r - 4|) * (K.rhi + K.l₂ * η₁ + K.dhi * K.rhi) :=
    ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hDdef]; positivity
  obtain ⟨F₀, hF₀⟩ : ∃ F₀, F₀ = 1 + 8 * D + 19 * G := ⟨_, rfl⟩
  have hF₀0 : 0 < F₀ := by rw [hF₀]; positivity
  refine ⟨η₁, hη1, F₀, 100 / F₀ ^ 2, by positivity, fun F hF c hc w v q hw hwv hwq => ?_⟩
  have hηp := c.η_pos
  have hηbar : c.η ∈ Ioc 0 K.ηbar := ⟨hηp, hc.trans hη1b⟩
  have hr := c.mem.rr_mem
  have hd := c.mem.d_mem
  have hrr0 : 0 < c.rr := c.mem.rr_pos
  have hsmall : c.η * (2 * (1 + c.d) * c.rr + 2 * c.rr * K.l₂ + K.l₂ ^ 2) ≤ K.m₄ / 2 := by
    have h1 : 2 * (1 + c.d) * c.rr + 2 * c.rr * K.l₂ + K.l₂ ^ 2 ≤ Cm := by
      have e1 : (1 + c.d) * c.rr ≤ (1 + K.dhi) * K.rhi :=
        mul_le_mul (by linarith [hd.2]) hr.2 hrr0.le (by linarith)
      have e2 : c.rr * K.l₂ ≤ K.rhi * K.l₂ := mul_le_mul_of_nonneg_right hr.2 hl₂.le
      rw [hCm]; linarith
    have h2 : c.η * (2 * (Cm + 1)) ≤ K.m₄ :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (Cm + 1))).1 (hc.trans hη1m)
    calc _ ≤ c.η * Cm := mul_le_mul_of_nonneg_left h1 hηp.le
      _ ≤ K.m₄ / 2 := by linarith
  have hmar := hc_margin_of_le (rr := c.rr) (d := c.d) (η := c.η) (l₂ := K.l₂)
    c.mem.hc_margin hηp.le (by linarith) hsmall
  have hcc : (c.rr + K.l₂ * c.η) ^ 2 < s₀ c.rr c.d c.η ^ 2 + c.d ^ 2 * c.rr ^ 2 := by linarith
  have hΓ : ∀ z ∈ c.ch.region, ∀ k i j, |c.ch.Γs z k i j| ≤ G := by
    intro z hz k i j
    obtain ⟨hx0, hxX, hρ, hy⟩ := lens_of_class c hc hmar hz
    obtain ⟨hB0, hB1, hB2, hBc⟩ := metric_bounds_at c hηbar hz
    have hC : ∀ m a b, |chr (pullMetric c.O c.rr c.d c.η c.G) z m a b| ≤ Cref := fun m a b =>
      hCref ▸ (hcb K.B_nonneg K.cG_pos c.O c.rr c.d hr hd c.G (c.mem.smooth.of_le (by norm_num))
        c.mem.metric.coercive c.η hηp.le hc z hx0 hxX hy hB0 hB1 hB2 hBc m a b).1
    have hΓ := abs_Γs_le c.s₀_pos hx0 hC k i j
    change |(Γp c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) z k i j +
      Γp c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) z k j i) / 2| ≤ G
    refine hΓ.trans ?_
    have := mul_le_mul_of_nonneg_right hρ hCref0
    rw [hGdef]; linarith
  have hDle : polarD c.O c.rr c.d (K.l₂ * c.η) K.r ≤ D := by
    unfold polarD
    rw [CollarDecayDsF3D.chart_norm_dx₀ c, hDdef]
    have e1 : c.d * c.rr ≤ K.dhi * K.rhi := mul_le_mul hd.2 hr.2 hrr0.le hdhi.le
    have e2 : K.l₂ * c.η ≤ K.l₂ * η₁ := mul_le_mul_of_nonneg_left hc hl₂.le
    exact mul_le_mul_of_nonneg_left (by linarith [hr.2]) (by positivity)
  have hAl := aligned_of_bounds c hG0 hD0 hcc hΓ hDle
  have hFpos : 0 < F := hF₀0.trans_le hF
  have hFD : 8 * D ≤ F := by linarith
  have hFG : 348 * G ^ 2 ≤ F ^ 2 := by
    have h19 : 19 * G ≤ F := by linarith
    have := mul_le_mul h19 h19 (by positivity) hFpos.le
    have hg : 0 ≤ G * G := mul_nonneg hG0 hG0
    rw [sq, sq]; linarith
  refine (CollarSlabPoincare3D.slab_poincare_graph
    (CollarDecayDsF3D.chart_continuous_x c).measurable hAl hFpos hFD hFG c.η hw hwv hwq).trans ?_
  gcongr

/-- **`CTInstanceDsF K` holds for every chart class**: #1742's slab bound, now unconditional. -/
theorem ctInstanceDsF (K : LocalInjectivity3D.ChartClass) : LocalInjectivity3D.CTInstanceDsF K :=
  CollarDecayDsF3D.ctInstanceDsF_of_outerPoincare (outerPoincareDsF K)

end MathlibExt.Analysis.Scattering.CollarOuterPoincareClass3D
