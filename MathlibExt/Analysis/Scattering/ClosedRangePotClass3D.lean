/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CollarOuterPoincareClass3D
public import MathlibExt.Analysis.Scattering.ClosedRangePot3D
public import MathlibExt.Analysis.Scattering.TensorChartClassWitness3D

/-!
# `ClosedRangePot K` for every chart class (tensor rigidity 5d, input 2)

Discharges input 2 of the 5d headline (`LocalInjectivity3D.ClosedRangePot`, W1 form) for EVERY
`LocalInjectivity3D.ChartClass`, with no hypothesis:

* `aligned_class`: one `η₁ > 0` and one pair `G, D ≥ 0` such that every chart of the class of
  height `η ≤ η₁` is `ScatPoincare3D.Aligned` with constants `G, D`. The proof is the first half of
  #1753's `CollarOuterPoincareClass3D.outerPoincareDsF` (class Christoffel bounds at the chart's own
  points, `polarD` bounded by class constants), stated here as a lemma of its own.
* `poincare_class`: for `F ≥ F₀ = 1 + 8 D + 19 G`, #1712's `PoincareHyp` with `C = 10 / F` on
  every such chart (3b's `scat_poincare`).
* `closedRangePot`: `ClosedRangePot K`. For `u ∈ L2F`, `u - solProj u = P_pot u` (#1712
  `solProj_eq`), and `(Q (P_pot u), P_pot u) ∈ Dom` (`potProj_eq_dsF_Q`) with
  `‖Q (P_pot u)‖ ≤ (10 / F) ‖u‖`. `Dom` is the closure of the graph of `dsF` on test one-forms, so
  a sequence of graph points converges to it; their test fields are the `w n`, and `v` is a
  representative of `Q (P_pot u)`. `C_Q = 10 / F`.
* `closedRangePot_K₁`: the flat witness class `TensorChartClassWitness3D.K₁`, as an instance.
  for every weight `r` and launch cutoff `χ`.

No mathematical novelty is claimed: the closed-range argument is #1712's (Stefanov, Uhlmann, Vasy,
J. Anal. Math. 136 (2018), §3–4); this file only makes its constants uniform on the class.
-/

@[expose] public section

noncomputable section

/-- Instance search does not reach the norms on the iterated spaces of continuous linear maps on
its own; these local instances (the standard ones) let it. -/
noncomputable local instance instNACGBilOPCRP :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
  inferInstance

noncomputable local instance instNSBilOPCRP :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
  inferInstance

noncomputable local instance instNACGTriOPCRP :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
  inferInstance

noncomputable local instance instNSTriOPCRP :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
  inferInstance

noncomputable local instance instNACGVecOPCRP :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3)) :=
  inferInstance

noncomputable local instance instNSVecOPCRP :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3)) :=
  inferInstance


open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal

namespace MathlibExt.Analysis.Scattering.ClosedRangePotClass3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D
open MathlibExt.Analysis.Scattering.PolarCapCollarGeom3D (norm_Ψ_sq ynorm)
open MathlibExt.Analysis.Scattering.ScatPoincare3D (Aligned polar_aligned polarD scat_poincare)
open MathlibExt.Analysis.Scattering.SmallEtaChartFamily3D (abs_Γs_le)
open MathlibExt.Analysis.Scattering.CollarChristoffelBounds3D (chr_bounds_class_at X0)
open MathlibExt.Analysis.Scattering.LocalInjectivity3D (ChartAt)
open MathlibExt.Analysis.Scattering.CollarOuterPoincareClass3D (hc_margin_of_le aligned_of_bounds
  metric_bounds_at lens_of_class)
open MathlibExt.Analysis.Scattering.ClosedRangePot3D (PoincareHyp graph Dom potProj Q Q_mem
  norm_Q_le potProj_eq_dsF_Q solProj_eq)

/-! ## Class-uniform `Aligned` constants -/

/-- **One `Aligned` pair for the class.** There are `η₁ > 0` and `G, D ≥ 0`, with
`F₀ := 1 + 8 D + 19 G` recorded, such that every chart of the class of height `η ≤ η₁` is
`Aligned` with `G, D` (the first half of #1753's `outerPoincareDsF`). -/
theorem aligned_class (K : LocalInjectivity3D.ChartClass) :
    ∃ η₁ > 0, ∃ G D : ℝ, 0 ≤ G ∧ 0 ≤ D ∧ ∃ F₀ : ℝ, F₀ = 1 + 8 * D + 19 * G ∧
      ∀ c : ChartAt K, c.η ≤ η₁ → Aligned c.ch K.r G D := by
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
  refine ⟨η₁, hη1, G, D, hG0, hD0, F₀, hF₀, fun c hc => ?_⟩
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
  exact aligned_of_bounds c hG0 hD0 hcc hΓ hDle

/-- **3b on the class.** For `F ≥ F₀` every chart of height `η ≤ η₁` satisfies #1712's
`PoincareHyp` with `C = 10 / F`. -/
theorem poincare_class (K : LocalInjectivity3D.ChartClass) :
    ∃ η₁ > 0, ∃ F₀ > 0, ∀ F ≥ F₀, ∀ c : ChartAt K, c.η ≤ η₁ →
      PoincareHyp c.ch F K.r (10 / F) := by
  obtain ⟨η₁, hη₁, G, D, hG0, hD0, F₀, hF₀, hAl⟩ := aligned_class K
  refine ⟨η₁, hη₁, F₀, by rw [hF₀]; positivity, fun F hF c hc v hv => ?_⟩
  have hF₀0 : 0 < F₀ := by rw [hF₀]; positivity
  have hFpos : 0 < F := hF₀0.trans_le hF
  have hFD : 8 * D ≤ F := by linarith
  have hFG : 348 * G ^ 2 ≤ F ^ 2 := by
    have h19 : 19 * G ≤ F := by linarith
    have := mul_le_mul h19 h19 (by positivity) hFpos.le
    have hg : 0 ≤ G * G := mul_nonneg hG0 hG0
    rw [sq, sq]; linarith
  rw [div_pow, show (10 : ℝ) ^ 2 = 100 by norm_num]
  exact scat_poincare (hAl c hc) hFpos hFD hFG hv

/-! ## Input 2 -/

/-- **A point of `Dom` is a graph-norm limit of test fields**, in the `eLpNorm` form of
`ClosedRangePot`. -/
theorem dom_seq {ch : ScatChart} {F r : ℝ} {x : ch.L2F1 r × ch.L2F r} (hx : x ∈ Dom ch F r) :
    ∃ w : ℕ → E3 → Vec3C, (∀ n, ch.IsTestField (w n)) ∧
      Tendsto (fun n => eLpNorm (w n - (x.1 : E3 → Vec3C)) 2 (ch.measureF r)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (ch.dsF F (w n) - (x.2 : E3 → Sym6)) 2 (ch.measureF r))
        atTop (𝓝 0) := by
  have hcl : x ∈ closure (graph ch F r : Set (ch.L2F1 r × ch.L2F r)) := hx
  obtain ⟨y, hy, hyx⟩ := mem_closure_iff_seq_limit.1 hcl
  choose w hw h1 h2 using hy
  refine ⟨w, hw, ?_, ?_⟩
  · have ht : Tendsto (fun n => (y n).1) atTop (𝓝 x.1) := (continuous_fst.tendsto _).comp hyx
    have ht' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (f := fun n => (y n).1) (f_lim := x.1)).1 ht
    refine ht'.congr fun n => eLpNorm_congr_ae ?_
    filter_upwards [h1 n] with z hz'
    rw [Pi.sub_apply, Pi.sub_apply, hz']
  · have ht : Tendsto (fun n => (y n).2) atTop (𝓝 x.2) := (continuous_snd.tendsto _).comp hyx
    have ht' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (f := fun n => (y n).2) (f_lim := x.2)).1 ht
    refine ht'.congr fun n => eLpNorm_congr_ae ?_
    filter_upwards [h2 n] with z hz'
    rw [Pi.sub_apply, Pi.sub_apply, hz']

/-- **`ClosedRangePot K` for every chart class** (input 2 of the 5d headline), with
`C_Q = 10 / F` and the class thresholds of `poincare_class`. -/
theorem closedRangePot (K : LocalInjectivity3D.ChartClass) :
    LocalInjectivity3D.ClosedRangePot K := by
  obtain ⟨η₁, hη₁, F₀, hF₀, hP⟩ := poincare_class K
  refine ⟨F₀, fun F hF => ⟨η₁, hη₁, 10 / F, fun c hc u => ?_⟩⟩
  have hFpos : 0 < F := hF₀.trans_le hF
  have hC : (0 : ℝ) ≤ 10 / F := by positivity
  have hPc := hP F hF c hc
  obtain ⟨hmem, hnorm⟩ := potProj_eq_dsF_Q hC hPc u
  set p : c.ch.potSpace F K.r := ⟨potProj c.ch F K.r u, Submodule.starProjection_apply_mem _ u⟩
  obtain ⟨w, hw, hw1, hw2⟩ := dom_seq hmem
  refine ⟨w, (Q hC hPc p : E3 → Vec3C), hw, hw1, ?_, ?_⟩
  · have he : u - c.ch.solProj F K.r u = potProj c.ch F K.r u := by
      rw [solProj_eq]; abel
    simpa only [he] using hw2
  · have he : eLpNorm (Q hC hPc p : E3 → Vec3C) 2 (c.ch.measureF K.r) =
        ENNReal.ofReal ‖Q hC hPc p‖ := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    rw [he, ← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal hnorm

/-- **Input 2 on the flat witness class** `K₁` (`TensorChartClassWitness3D.K₁`), for every weight
`r` and launch cutoff `χ` (with support in `[-Λχ, Λχ]`). -/
theorem closedRangePot_K₁ (r : ℝ) (χ : ℝ → ℝ) (hχ : ∃ ε > 0, ∀ lam ∈ Ioo (-ε) ε, χ lam ≠ 0)
    (Lχ : ℝ) (hsupp : ∀ lam, χ lam ≠ 0 → |lam| ≤ Lχ) :
    LocalInjectivity3D.ClosedRangePot
      { TensorChartClassWitness3D.K₁ with
        r := r, χ := χ, χ_ne_zero := hχ, Λχ := Lχ, χ_supp := hsupp,
        G := TensorChartClassWitness3D.G₁, G_smooth := TensorChartClassWitness3D.mem₁.smooth,
        G_metric := TensorChartClassWitness3D.mem₁.metric } :=
  closedRangePot _

end MathlibExt.Analysis.Scattering.ClosedRangePotClass3D
