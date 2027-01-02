/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CapCoverNForm3D
public import MathlibExt.Analysis.Scattering.ChartLaunchPsiCap3D
public import MathlibExt.Analysis.Scattering.LaunchKernelCoV3D
public import MathlibExt.Analysis.Scattering.PolarBoxRadius3D
public import MathlibExt.Analysis.Scattering.NormalOpPsiCut3D
public import MathlibExt.Analysis.Scattering.ScatCutKernelFourier3D
public import MathlibExt.Analysis.Scattering.PolarBoxLargeScale3D

/-!
# Canonical Geodesic Flow, Bend Floor, and Global Launch Kernel (`P3-C1`)

Establishes the geometric and dynamical foundation for closing `SingleClassRung K` on every
`ChartClass K` carrying `CapCoverComplete3D.CurvedClassData K` (`K.r = 0`, `K.χ = χ₁`,
`K.Λχ = 1/2`, and `D : MetricTrueFamData K`):

* **Data-driven bend floor (`bend_floor_of_data`):** produces a uniform positive lower bound
  `0 < famMD D ≤ bendForm (a1C ...) (a2C ...) (bC ...) w (cos θ) (sin θ)` for EVERY chart
  `c : ChartAt K` with `c.η ≤ etaBend D` and EVERY `w ∈ c.ch.region`, with ZERO `c.xt = ‖·‖`
  hypothesis (using `D.hhess` and `BendPositivity3D.bend_lower` directly).
* **Cap diameter collapse (`cap_diam_small`):** on `c.ch.region`, `‖w‖ = O(√c.η) → 0`, so for
  `c.η ≤ etaDiam K ρ` every pair `(z, y) ∈ c.ch.region × c.ch.region` satisfies `‖y - z‖ ≤ ρ`
  and lies inside a single normal ball `ball z ρψ` of `ChartLaunchPsiCap3D.exists_capLaunchPsi`
  (eliminating far-beyond-`ρψ` geodesic splitting completely).
* **Ruled `ψ`-cut weight (`wtPsi`) & `NormalKernelCoVAE`:** concrete weight
  `psiCutWeight F (chiScaleRadius F) (chiScale F) zetaCut (psiCut (1/2)) (xc ...) (ownBendAt c)`
  whose support lies in `(-1/4, 1/4) ⊂ support χ₁`, immediately discharging
  `NormalKernelCoVAE K (ntPsi K (wtPsi K))` via `NormalOpPsiCut3D.normalKernelCoVAE_ntPsi_body`,
  and collapsing `zetaCut ≡ 1` identically on `support (psiCut (1/2))` once `c.η ≤ etaZeta D`.
* **Frame-to-ambient geodesic ODE (`ambient_ode_of_frame_ode`) & `TrueFam` uniqueness
  (`trueFam_eq_canonicalGeo`):** proves via `FamilyChart3D.cov_chart`, `FamilyChart3D.law_chart`,
  `SingleArcOn`, `Launch`, and `CapCoverNForm3D.nonreturn_and_escape` that EVERY `fam` satisfying
  `TrueFam K fam` coincides with the canonical `K.G`-geodesic on `c.ch.region` for all
  `lam ∈ support K.χ`, so `fam.BF F u z lam θ` is completely independent of `fam`.
* **`2π`-periodicity bridge (`integral_Ioc_two_pi_eq_Ioo_neg_pi`):** identifies the angular
  domain `Ioc 0 (2π)` of `NormalOpPsiCut3D.launchOp` with `Ioo (-π) π` of
  `LaunchKernelCoV3D.launchVol`.

No mathematical novelty is claimed; this implements the geodesic normal-coordinate reduction of
Stefanov–Uhlmann–Vasy (J. Anal. Math. 136 (2018), arXiv:1410.5145).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Real Set Metric Filter Topology MeasureTheory
open scoped ENNReal InnerProductSpace

namespace MathlibExt.Analysis.Scattering.NormalCutFlowKernel3D
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3 Sym6 CurveFamily)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (Form3D Ψ Φ xc ρc s₀ x₀ region frame scale
  pullMetric Γp contDiff_Ψ contDiff_frame xc_eq ρc_pos norm_x₀)
open MathlibExt.Analysis.Scattering.CapToEuclid3D (capH isInvPair_cap Ψ_mem_capH chrMap
  chrMap_apply)
open MathlibExt.Analysis.Scattering.FamilyChart3D (cov_chart law_chart)
open MathlibExt.Analysis.Scattering.LocalInjectivity3D (ChartClass ChartAt TrueFam)
open MathlibExt.Analysis.Scattering.GeneralFamily3D (AmbientGeo HasClamp gl gv launchW uvec)
open MathlibExt.Analysis.Scattering.AmbientGeoUnit3D (ambientGeo)
open MathlibExt.Analysis.Scattering.BendPositivity3D (ceilGap margin kappaBend bend_lower
  cap_bounds etaCh etaY lat_le_one xc_le_of_region margin_ge_of_le_etaCh)
open MathlibExt.Analysis.Scattering.PolarBoxDeviation3D (a1C a2C bC)
open MathlibExt.Analysis.Scattering.PolarCapCollarGeom3D (ynorm)
open MathlibExt.Analysis.Scattering.PolarBoxFamily3D (chrSig chrSig_nonneg famEta famEta_facts
  famEta_pos ynorm_le_of_region)
open MathlibExt.Analysis.Scattering.PolarBoxRadius3D (boxRadius norm_le_abs_add_ynorm)
open MathlibExt.Analysis.Scattering.CapCoverTrueFam3D (MetricTrueFamData
  exists_global_upper_and_chr chrMap_eq_gammaV)
open MathlibExt.Analysis.Scattering.NormalOpPsiCut3D (launchOp psiCutWeight psiCutWeight_ne_zero
  launchP ntPsi normalKernelCoVAE_ntPsi_body)
open MathlibExt.Analysis.Scattering.ScatCutKernelFourier3D (cutEps cutEps_pos psiCut psiCut_eq_one
  psiCut_eq_zero psiCut_nonneg psiCut_le_one psiCut_sq_nonneg psiCut_sq_le_one psiCut_even
  contDiff_psiCut chiScaleRadius chiScale)
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D (bendForm)
open MathlibExt.Analysis.Scattering.TensorChartClassWitness3D (χ₁ χ₁_ne_zero_iff)
open MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D (NormalKernelCoVAE)

/-! ## Section 1: Data-Driven Bend Floor (No `c.xt = ‖·‖` Assumption) -/

section BendFloor

variable {K : ChartClass}

/-- Chosen global upper metric bound `B > 0` for `D : MetricTrueFamData K`. -/
def metricUpperB (D : MetricTrueFamData K) : ℝ :=
  (exists_global_upper_and_chr D.hUM D.hG4).choose

/-- Chosen global Christoffel bound `CΓ ≥ 0` for `D : MetricTrueFamData K`. -/
def metricChrCΓ (D : MetricTrueFamData K) : ℝ :=
  (exists_global_upper_and_chr D.hUM D.hG4).choose_spec.2.choose

lemma metricUpperB_pos (D : MetricTrueFamData K) : 0 < metricUpperB D :=
  (exists_global_upper_and_chr D.hUM D.hG4).choose_spec.1

lemma metricChrCΓ_nonneg (D : MetricTrueFamData K) : 0 ≤ metricChrCΓ D :=
  (exists_global_upper_and_chr D.hUM D.hG4).choose_spec.2.choose_spec.1

lemma metricUpperB_spec (D : MetricTrueFamData K) (z v : E3) :
    K.G z v v ≤ metricUpperB D * ‖v‖ ^ 2 :=
  (exists_global_upper_and_chr D.hUM D.hG4).choose_spec.2.choose_spec.2.1 z v

lemma metricChrCΓ_spec (D : MetricTrueFamData K) (z a b : E3) :
    ‖MathlibExt.Analysis.Scattering.HessPullback3D.gammaV K.G z a b‖ ≤
      metricChrCΓ D * ‖a‖ * ‖b‖ :=
  (exists_global_upper_and_chr D.hUM D.hG4).choose_spec.2.choose_spec.2.2 z a b

/-- Uniform positive bend floor `K.rlo² · ceilGap(D.κh, K.rlo, K.dhi) / 64` from
`MetricTrueFamData K` alone (no `c.xt` assumption). -/
def famMD (D : MetricTrueFamData K) : ℝ :=
  K.rlo ^ 2 * ceilGap D.κh K.rlo K.dhi / 64

lemma famMD_pos (D : MetricTrueFamData K) : 0 < famMD D := by
  unfold famMD ceilGap
  have hr : 0 < K.rlo := K.rlo_pos
  have hg : 0 < D.κh - K.dhi / ((1 + K.dhi) * K.rlo) := sub_pos.2 D.hceil
  positivity

/-- Height threshold below which every region point of every `c : ChartAt K` satisfies
the uniform bend floor `famMD D`. -/
def etaBend (D : MetricTrueFamData K) : ℝ :=
  min (min (etaCh D.κh (metricChrCΓ D) K.rlo K.dhi K.l₂) (etaY K.rlo K.dlo K.l₂))
    (min (K.rlo / 2)
      (min ((K.rlo - D.τlo) / 2) ((D.R₁ - K.rhi) / (2 * (K.l₂ + 1)))))

lemma etaBend_pos (D : MetricTrueFamData K) : 0 < etaBend D := by
  unfold etaBend
  have h1 : 0 < etaCh D.κh (metricChrCΓ D) K.rlo K.dhi K.l₂ :=
    BendPositivity3D.etaCh_pos D.hκh (metricChrCΓ_nonneg D) K.rlo_pos K.l₂_pos.le D.hceil
  have h2 : 0 < etaY K.rlo K.dlo K.l₂ :=
    BendPositivity3D.etaY_pos K.rlo_pos K.dlo_pos K.l₂_pos.le
  have h3 : 0 < K.rlo / 2 := half_pos K.rlo_pos
  have h4 : 0 < (K.rlo - D.τlo) / 2 := half_pos (sub_pos.2 D.hτrlo)
  have h5 : 0 < (D.R₁ - K.rhi) / (2 * (K.l₂ + 1)) := by
    have := sub_pos.2 D.hrhiR₁; have := K.l₂_pos; positivity
  exact lt_min (lt_min h1 h2) (lt_min h3 (lt_min h4 h5))

/-- Own bend form at a point `z` of a chart `c` in direction `θ`. -/
def ownBendAt (c : ChartAt K) (z : E3) (θ : ℝ) : ℝ :=
  bendForm (a1C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) z)
    (a2C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) z)
    (bC c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) z)
    (Real.cos θ) (Real.sin θ)

/-- **Uniform data-driven bend floor**: for ANY `c : ChartAt K` with `c.η ≤ etaBend D`,
every `w ∈ c.ch.region`, and every `θ : ℝ`, `famMD D ≤ ownBendAt c w θ`. -/
theorem bend_floor_of_data (D : MetricTrueFamData K) (c : ChartAt K)
    (hη : c.η ≤ etaBend D) {w : E3} (hw : w ∈ c.ch.region) (θ : ℝ) :
    famMD D ≤ ownBendAt c w θ := by
  have hηCh : c.η ≤ etaCh D.κh (metricChrCΓ D) K.rlo K.dhi K.l₂ :=
    hη.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hηY : c.η ≤ etaY K.rlo K.dlo K.l₂ :=
    hη.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hηr2 : c.η ≤ K.rlo / 2 :=
    hη.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη1a : c.η ≤ (K.rlo - D.τlo) / 2 :=
    hη.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hη1b : c.η ≤ (D.R₁ - K.rhi) / (2 * (K.l₂ + 1)) :=
    hη.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hm := c.mem
  have hrlo : 0 < K.rlo := K.rlo_pos
  have hr0 : 0 < c.rr := hrlo.trans_le hm.rr_mem.1
  have hd0 : 0 < c.d := K.dlo_pos.trans_le hm.d_mem.1
  have hl₂ : 0 < K.l₂ := K.l₂_pos
  have hηr : c.η < c.rr := by linarith [hm.rr_mem.1, hrlo]
  have hη0 : 0 ≤ c.η := c.η_pos.le
  have hη₂ : 0 ≤ K.l₂ * c.η := mul_nonneg hl₂.le hη0
  have hp : ‖c.d • x₀ c.O c.rr‖ = c.d * c.rr := by
    simp only [norm_smul, norm_x₀ (O := c.O) hr0.le, Real.norm_of_nonneg hd0.le]
  have hxc := xc_eq (O := c.O) c.s₀_pos w
  have hcb := cap_bounds hd0 hηr hη0 hη₂ hp (by linarith [hw.1, hxc]) hw.2.le
  have hy_lo : D.τlo ≤ ‖Ψ c.O c.rr c.d c.η w‖ := by
    linarith [hcb.2.2.1, hm.rr_mem.1, hη1a, D.hτrlo]
  have hy_hi : ‖Ψ c.O c.rr c.d c.η w‖ ≤ D.R₁ := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (K.l₂ + 1))).1 hη1b
    have h2 : K.l₂ * c.η ≤ (K.l₂ + 1) * c.η := by nlinarith [c.η_pos]
    linarith [hw.2, hm.rr_mem.2, D.hrhiR₁, h1, h2]
  have hmarg : ceilGap D.κh K.rlo K.dhi / 2 ≤
      margin D.κh (metricChrCΓ D) c.rr c.d c.η (K.l₂ * c.η) :=
    margin_ge_of_le_etaCh D.hκh (metricChrCΓ_nonneg D) hrlo hm.rr_mem.1 hd0.le hm.d_mem.2
      hl₂.le D.hceil hη0 hηCh
  have hgap : 0 < ceilGap D.κh K.rlo K.dhi := sub_pos.2 D.hceil
  have hM0 : 0 ≤ margin D.κh (metricChrCΓ D) c.rr c.d c.η (K.l₂ * c.η) := by linarith
  have hlow := bend_lower c.s₀_pos c.mem.metric hw hd0 hηr hη0 hη₂ D.hκh.le
    (metricChrCΓ_nonneg D)
    (fun u hu => by have := D.hhess _ hy_lo hy_hi u hu; rwa [← c.metric_eq] at this)
    (fun a b => by
      have := metricChrCΓ_spec D (Ψ c.O c.rr c.d c.η w) a b; rwa [← c.metric_eq] at this)
    hM0 θ
  have hlat : w 1 ^ 2 + w 2 ^ 2 ≤ 1 :=
    lat_le_one (O := c.O) hrlo hm.rr_mem.1 K.dlo_pos hm.d_mem.1
      (hm.d_mem.2.trans K.dhi_le_one) hl₂.le hη0 hηY hw
  have hden : (1 + w 1 ^ 2 + w 2 ^ 2) ^ 2 ≤ 4 := by
    have : 0 ≤ 1 + w 1 ^ 2 + w 2 ^ 2 := by positivity
    nlinarith
  have hs0_ge : K.rlo / 2 ≤ s₀ c.rr c.d c.η := by
    unfold s₀; nlinarith [hm.rr_mem.1, hηr2, mul_nonneg hd0.le hr0.le]
  have hρ_ge : K.rlo / 2 ≤ ρc c.rr c.d c.η w := by
    have : xc c.rr c.d c.η w = ρc c.rr c.d c.η w - s₀ c.rr c.d c.η := by unfold xc ρc; ring
    linarith [hw.1]
  have hρsq : K.rlo ^ 2 / 4 ≤ ρc c.rr c.d c.η w ^ 2 := by
    nlinarith [hrlo]
  have hfrac : K.rlo ^ 2 / 16 ≤ ρc c.rr c.d c.η w ^ 2 / (1 + w 1 ^ 2 + w 2 ^ 2) ^ 2 := by
    have hden_pos : 0 < (1 + w 1 ^ 2 + w 2 ^ 2) ^ 2 := by positivity
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 16) hden_pos]
    nlinarith
  refine le_trans ?_ hlow
  unfold famMD kappaBend
  have h1 : K.rlo ^ 2 / 16 * (ceilGap D.κh K.rlo K.dhi / 2) ≤
      ρc c.rr c.d c.η w ^ 2 / (1 + w 1 ^ 2 + w 2 ^ 2) ^ 2 *
        margin D.κh (metricChrCΓ D) c.rr c.d c.η (K.l₂ * c.η) :=
    mul_le_mul hfrac hmarg (by positivity) (by positivity)
  linarith

end BendFloor

/-! ## Section 2: Cap Region Diameter Collapse `diam(c.ch.region) = O(√c.η)` -/

section CapDiam

variable {K : ChartClass}

/-- Explicit height threshold forcing `‖w‖ ≤ ρ / 2` (and hence `‖w₂ - w₁‖ ≤ ρ`) on ALL of
`c.ch.region` for every `c : ChartAt K`. -/
def etaDiam (K : ChartClass) (ρ : ℝ) : ℝ :=
  min (famEta K)
    (min (ρ * K.rlo / (8 * (1 + K.l₂)))
      (ρ ^ 2 / (16 * (chrSig K + 1))))

lemma etaDiam_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < etaDiam K ρ := by
  unfold etaDiam
  have hf : 0 < famEta K := famEta_pos K.d_ceiling
  have hr : 0 < K.rlo := K.rlo_pos
  have hl : 0 < K.l₂ := K.l₂_pos
  have hs : 0 ≤ chrSig K := chrSig_nonneg (K := K)
  exact lt_min hf (lt_min (by positivity) (by positivity))

lemma norm_le_of_region_eta {c : ChartAt K} (hη : c.η ≤ famEta K) {w : E3}
    (hw : w ∈ c.ch.region) :
    ‖w‖ ≤ (2 * (1 + K.l₂) / K.rlo) * c.η + √(chrSig K * c.η) := by
  have hf := famEta_facts c.η_pos.le hη
  have hm := c.mem
  have hrlo : 0 < K.rlo := K.rlo_pos
  have hd0 : 0 ≤ c.d := hm.d_pos.le
  have hs0_ge : K.rlo / 2 ≤ s₀ c.rr c.d c.η := by
    unfold s₀; nlinarith [hf.2.2.2.2.2.1, hm.rr_mem.1, mul_nonneg hd0 hm.rr_pos.le]
  have hxc_le : xc c.rr c.d c.η w ≤ (1 + K.l₂) * c.η := by
    have h1 := xc_le_of_region (O := c.O) hm.rr_pos.le hd0 c.s₀_pos hw
    linarith
  have hw0_pos : 0 < w 0 := by
    have h := hw.1
    unfold xc at h
    have h1 : 1 < rexp (w 0) := by
      by_contra hc; push Not at hc; nlinarith [c.s₀_pos]
    exact Real.one_lt_exp_iff.1 h1
  have hw0_le : w 0 ≤ (2 * (1 + K.l₂) / K.rlo) * c.η := by
    have heq : rexp (w 0) = 1 + xc c.rr c.d c.η w / s₀ c.rr c.d c.η := by
      unfold xc; field_simp [c.s₀_pos.ne']; ring
    have hlog : w 0 = Real.log (1 + xc c.rr c.d c.η w / s₀ c.rr c.d c.η) := by
      rw [← heq, Real.log_exp]
    rw [hlog]
    have hpos : 0 < 1 + xc c.rr c.d c.η w / s₀ c.rr c.d c.η := by
      have := hw.1; have := c.s₀_pos; positivity
    have hle1 : Real.log (1 + xc c.rr c.d c.η w / s₀ c.rr c.d c.η) ≤
        xc c.rr c.d c.η w / s₀ c.rr c.d c.η := by
      have := Real.log_le_sub_one_of_pos hpos; linarith
    have hle2 : xc c.rr c.d c.η w / s₀ c.rr c.d c.η ≤ ((1 + K.l₂) * c.η) / (K.rlo / 2) :=
      div_le_div₀ (by have := K.l₂_pos; have := c.η_pos; positivity) hxc_le (by positivity) hs0_ge
    calc Real.log (1 + xc c.rr c.d c.η w / s₀ c.rr c.d c.η)
        ≤ ((1 + K.l₂) * c.η) / (K.rlo / 2) := hle1.trans hle2
      _ = (2 * (1 + K.l₂) / K.rlo) * c.η := by field_simp [hrlo.ne']
  have hy : ynorm w ≤ √(chrSig K * c.η) := ynorm_le_of_region hη hw
  calc ‖w‖ ≤ |w 0| + ynorm w := norm_le_abs_add_ynorm w
    _ = w 0 + ynorm w := by rw [abs_of_pos hw0_pos]
    _ ≤ (2 * (1 + K.l₂) / K.rlo) * c.η + √(chrSig K * c.η) := add_le_add hw0_le hy

/-- **Region radius bound**: when `c.η ≤ etaDiam K ρ`, every `w ∈ c.ch.region` has `‖w‖ ≤ ρ / 2`. -/
theorem norm_le_half_of_etaDiam {c : ChartAt K} {ρ : ℝ} (hρ : 0 < ρ)
    (hη : c.η ≤ etaDiam K ρ) {w : E3} (hw : w ∈ c.ch.region) :
    ‖w‖ ≤ ρ / 2 := by
  have hηf : c.η ≤ famEta K := hη.trans (min_le_left _ _)
  have hη1 : c.η ≤ ρ * K.rlo / (8 * (1 + K.l₂)) :=
    hη.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη2 : c.η ≤ ρ ^ 2 / (16 * (chrSig K + 1)) :=
    hη.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h1 : (2 * (1 + K.l₂) / K.rlo) * c.η ≤ ρ / 4 := by
    have hr := K.rlo_pos; have hl := K.l₂_pos
    have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (1 + K.l₂))).1 hη1
    rw [div_mul_eq_mul_div, div_le_iff₀ hr]
    linarith
  have h2 : √(chrSig K * c.η) ≤ ρ / 4 := by
    have hs := chrSig_nonneg (K := K)
    have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * (chrSig K + 1))).1 hη2
    have hsq : chrSig K * c.η ≤ (ρ / 4) ^ 2 := by
      have hle : chrSig K * c.η ≤ (chrSig K + 1) * c.η := by nlinarith [c.η_pos]
      nlinarith
    calc √(chrSig K * c.η) ≤ √((ρ / 4) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = ρ / 4 := Real.sqrt_sq (by positivity)
  linarith [norm_le_of_region_eta hηf hw]

/-- **Cap diameter collapse**: when `c.η ≤ etaDiam K ρ`, EVERY pair `w₁, w₂ ∈ c.ch.region`
satisfies `‖w₂ - w₁‖ ≤ ρ`. -/
theorem cap_diam_small {c : ChartAt K} {ρ : ℝ} (hρ : 0 < ρ)
    (hη : c.η ≤ etaDiam K ρ) {w₁ w₂ : E3} (h1 : w₁ ∈ c.ch.region) (h2 : w₂ ∈ c.ch.region) :
    ‖w₂ - w₁‖ ≤ ρ := by
  calc ‖w₂ - w₁‖ ≤ ‖w₂‖ + ‖w₁‖ := norm_sub_le w₂ w₁
    _ ≤ ρ / 2 + ρ / 2 := add_le_add (norm_le_half_of_etaDiam hρ hη h2)
        (norm_le_half_of_etaDiam hρ hη h1)
    _ = ρ := by ring

end CapDiam

/-! ## Section 3: Concrete Ruled Weight `wtPsi`, `NormalKernelCoVAE`, and `zetaCut ≡ 1` -/

section RuledWeight

/-- Smooth locality cutoff `zetaCut t = psiCut (3 / 4) t` (`1` on `|t| ≤ 3/16`,
`0` on `|t| ≥ 3/8`). -/
def zetaCut (t : ℝ) : ℝ := psiCut (3 / 4) t

lemma zetaCut_eq_one {t : ℝ} (ht : |t| ≤ 3 / 16) : zetaCut t = 1 :=
  psiCut_eq_one (by norm_num) (by linarith)

lemma psiCut_cutEps_ne_zero_imp {l : ℝ} (h : psiCut cutEps l ≠ 0) : |l| < 1 / 4 := by
  by_contra hge
  exact h (psiCut_eq_zero cutEps_pos (by unfold cutEps; linarith [not_lt.1 hge]))

/-- Concrete `ψ`-cut weight family for `NormalOpPsiCut3D.ntPsi` on any class `K`: uses the
`F`-scaled moment `(chiScaleRadius F, chiScale F)` and `psiCut (1 / 2)`. -/
def wtPsi (K : ChartClass) (c : ChartAt K) (F : ℝ) (z : E3) (l θ : ℝ) : ℝ :=
  psiCutWeight F (chiScaleRadius F) (chiScale F) zetaCut (psiCut cutEps)
    (xc c.rr c.d c.η) (ownBendAt c) z l θ

/-- **`NormalKernelCoVAE` for `ntPsi K (wtPsi K)`** on any class `K` with `K.χ = χ₁`. -/
theorem normalKernelCoVAE_wtPsi {K : ChartClass} (hχ : K.χ = χ₁) :
    NormalKernelCoVAE K (ntPsi K (wtPsi K)) := by
  refine normalKernelCoVAE_ntPsi_body K fun c F z l θ hne => ?_
  have hψ : psiCut cutEps l ≠ 0 := psiCutWeight_ne_zero hne
  have hlt : |l| < 1 / 4 := psiCut_cutEps_ne_zero_imp hψ
  rw [hχ, χ₁_ne_zero_iff]
  linarith

/-- Height threshold below which `zetaCut (xc z · l² / (4 · ownBendAt c z θ)) = 1` identically
on `support (psiCut cutEps)` for every `c : ChartAt K` and `z ∈ c.ch.region`. -/
def etaZeta {K : ChartClass} (D : MetricTrueFamData K) : ℝ :=
  min (etaBend D) (min (famEta K) (3 * famMD D / (1 + K.l₂)))

lemma etaZeta_pos {K : ChartClass} (D : MetricTrueFamData K) : 0 < etaZeta D := by
  unfold etaZeta
  have h1 := etaBend_pos D
  have h2 := famEta_pos K.d_ceiling
  have h3 := famMD_pos D
  have hl := K.l₂_pos
  exact lt_min h1 (lt_min h2 (by positivity))

/-- **Exact locality-cutoff collapse (`zetaCut ≡ 1`)**: when `c.η ≤ etaZeta D`, `z ∈ c.ch.region`,
`wtPsi` equals the UNCUT own-bend weight times `psiCut cutEps l ^ 2` identically! -/
theorem wtPsi_eq_uncut {K : ChartClass} (D : MetricTrueFamData K) (c : ChartAt K)
    (hη : c.η ≤ etaZeta D) {z : E3} (hz : z ∈ c.ch.region) (F l θ : ℝ) :
    wtPsi K c F z l θ =
      KernelToBox3D.ownBendWeight F (chiScaleRadius F) (chiScale F) (ownBendAt c z θ) l *
        psiCut cutEps l ^ 2 := by
  by_cases hψ : psiCut cutEps l = 0
  · simp [wtPsi, psiCutWeight, hψ]
  · have hlt : |l| < 1 / 4 := psiCut_cutEps_ne_zero_imp hψ
    have hηB : c.η ≤ etaBend D := hη.trans (min_le_left _ _)
    have hηZ : c.η ≤ 3 * famMD D / (1 + K.l₂) :=
      hη.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hκ : famMD D ≤ ownBendAt c z θ := bend_floor_of_data D c hηB hz θ
    have hκp : 0 < ownBendAt c z θ := (famMD_pos D).trans_le hκ
    have hxc0 : 0 < xc c.rr c.d c.η z := hz.1
    have hxc_le : xc c.rr c.d c.η z ≤ 3 * famMD D := by
      have h1 := xc_le_of_region (O := c.O) c.mem.rr_pos.le c.mem.d_pos.le c.s₀_pos hz
      have h2 := (le_div_iff₀ (by have := K.l₂_pos; positivity : (0 : ℝ) < 1 + K.l₂)).1 hηZ
      linarith
    have hl2 : l ^ 2 ≤ 1 / 16 := by
      rw [← sq_abs]; nlinarith [abs_nonneg l]
    have ht0 : 0 ≤ xc c.rr c.d c.η z * l ^ 2 / (4 * ownBendAt c z θ) := by positivity
    have ht_le : xc c.rr c.d c.η z * l ^ 2 / (4 * ownBendAt c z θ) ≤ 3 / 16 := by
      rw [div_le_iff₀ (by positivity)]
      have hnum : xc c.rr c.d c.η z * l ^ 2 ≤ 3 * famMD D * (1 / 16) :=
        mul_le_mul hxc_le hl2 (sq_nonneg _) (by have := famMD_pos D; positivity)
      nlinarith
    have hzeta : zetaCut (xc c.rr c.d c.η z * l ^ 2 / (4 * ownBendAt c z θ)) = 1 :=
      zetaCut_eq_one (by rw [abs_of_nonneg ht0]; exact ht_le)
    simp only [wtPsi, psiCutWeight, KernelToBox3D.ownBendWeightCut, hzeta, mul_one]

end RuledWeight

/-! ## Section 4: `2π`-Periodicity Bridge (`Ioc 0 (2π)` ↔ `Ioo (-π) π`) -/

section Periodicity

/-- Any `2π`-periodic function has equal integrals on `Ioc 0 (2π)` and `Ioo (-π) π`. -/
theorem integral_Ioc_two_pi_eq_Ioo_neg_pi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hper : ∀ θ, g (θ + 2 * π) = g θ)
    (hint : IntegrableOn g (Ioc 0 (2 * π))) :
    ∫ θ in Ioc (0 : ℝ) (2 * π), g θ = ∫ θ in Ioo (-π) π, g θ := by
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hsplit1 : Ioc (0 : ℝ) (2 * π) = Ioc 0 π ∪ Ioc π (2 * π) :=
    (Set.Ioc_union_Ioc_eq_Ioc hpi.le (by linarith)).symm
  have hdisj1 : Disjoint (Ioc (0 : ℝ) π) (Ioc π (2 * π)) :=
    Set.Ioc_disjoint_Ioc_of_le le_rfl
  have hintA : IntegrableOn g (Ioc 0 π) :=
    hint.mono_set (Set.Ioc_subset_Ioc_right (by linarith))
  have hintB : IntegrableOn g (Ioc π (2 * π)) :=
    hint.mono_set (Set.Ioc_subset_Ioc_left hpi.le)
  have hshift : ∫ θ in Ioc π (2 * π), g θ = ∫ θ in Ioc (-π) 0, g θ := by
    have hpre : (fun θ : ℝ => θ + 2 * π) ⁻¹' Ioc π (2 * π) = Ioc (-π) 0 := by
      ext θ; simp only [Set.mem_preimage, Set.mem_Ioc]; constructor <;> intro h <;> constructor <;>
        linarith
    have h1 := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ))
      (f := (Ioc π (2 * π)).indicator g) (2 * π)
    rw [MeasureTheory.integral_indicator measurableSet_Ioc] at h1
    have h2 : (fun θ => (Ioc π (2 * π)).indicator g (θ + 2 * π)) =
        (Ioc (-π) 0).indicator g := by
      funext θ
      by_cases hθ : θ ∈ Ioc (-π) 0
      · have hθ' : θ + 2 * π ∈ Ioc π (2 * π) := by
          rw [← hpre] at hθ; exact hθ
        rw [Set.indicator_of_mem hθ', Set.indicator_of_mem hθ, hper θ]
      · have hθ' : θ + 2 * π ∉ Ioc π (2 * π) := by
          intro hm; apply hθ; rw [← hpre]; exact hm
        rw [Set.indicator_of_notMem hθ', Set.indicator_of_notMem hθ]
    rw [h2, MeasureTheory.integral_indicator measurableSet_Ioc] at h1
    exact h1.symm
  have hintC : IntegrableOn g (Ioc (-π) 0) := by
    have hmp := MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) (2 * π)
    have hpre : (fun θ : ℝ => θ + 2 * π) ⁻¹' Ioc π (2 * π) = Ioc (-π) 0 := by
      ext θ; simp only [Set.mem_preimage, Set.mem_Ioc]; constructor <;> intro h <;> constructor <;>
        linarith
    have hcomp := (hmp.integrableOn_comp_preimage
      (MeasurableEquiv.addRight (2 * π)).measurableEmbedding
      (s := Ioc π (2 * π)) (f := g)).2 hintB
    rw [hpre] at hcomp
    exact hcomp.congr_fun (fun θ _ => hper θ) measurableSet_Ioc
  have hsplit2 : Ioc (-π) π = Ioc (-π) 0 ∪ Ioc 0 π :=
    (Set.Ioc_union_Ioc_eq_Ioc (by linarith) hpi.le).symm
  have hdisj2 : Disjoint (Ioc (-π) 0) (Ioc 0 π) := Set.Ioc_disjoint_Ioc_of_le le_rfl
  calc ∫ θ in Ioc (0 : ℝ) (2 * π), g θ
      = (∫ θ in Ioc 0 π, g θ) + ∫ θ in Ioc π (2 * π), g θ := by
          rw [hsplit1, setIntegral_union hdisj1 measurableSet_Ioc hintA hintB]
    _ = (∫ θ in Ioc (-π) 0, g θ) + ∫ θ in Ioc 0 π, g θ := by rw [hshift, add_comm]
    _ = ∫ θ in Ioc (-π) π, g θ := by
          rw [hsplit2, setIntegral_union hdisj2 measurableSet_Ioc hintC hintA]
    _ = ∫ θ in Ioo (-π) π, g θ := integral_Ioc_eq_integral_Ioo

end Periodicity

/-! ## Section 5: Frame-to-Ambient Geodesic ODE (`ambient_ode_of_frame_ode`) -/

section FrameToAmbient

/-- **Frame geodesic ODE implies coordinate geodesic ODE**: if `γ' = ∑ vel_i • frame_i` and
`vel' = -Γp(vel, vel)` at `t`, then `V(s) := ∑ vel_i(s) • frame_i(γ s)` satisfies
`V'(t) = -chrMap (pullMetric O r d η G) (γ t) (V t) (V t)`. -/
theorem hasDerivAt_coordVel_of_frame {O : E3 ≃ₗᵢ[ℝ] E3} {r d η : ℝ} {G : Form3D}
    (hs : 0 < s₀ r d η) {γ vel : ℝ → E3} {t : ℝ}
    (hγ : HasDerivAt γ (∑ i, vel t i • frame r d η (γ t) i) t)
    (hvel : HasDerivAt vel (WithLp.toLp 2 fun k => -∑ i, ∑ j,
      Γp r d η (pullMetric O r d η G) (γ t) k i j * vel t i * vel t j) t) :
    HasDerivAt (fun s => ∑ j, vel s j • frame r d η (γ s) j)
      (-chrMap (pullMetric O r d η G) (γ t)
        (∑ i, vel t i • frame r d η (γ t) i)
        (∑ j, vel t j • frame r d η (γ t) j)) t := by
  set V0 := ∑ i, vel t i • frame r d η (γ t) i
  have hterm : ∀ j : Fin 3, HasDerivAt (fun s => vel s j • frame r d η (γ s) j)
      (((-∑ i, ∑ m, Γp r d η (pullMetric O r d η G) (γ t) j i m * vel t i * vel t m)) •
          frame r d η (γ t) j +
        vel t j • fderiv ℝ (fun w => frame r d η w j) (γ t) V0) t := by
    intro j
    have hvj : HasDerivAt (fun s => vel s j)
        (-∑ i, ∑ m, Γp r d η (pullMetric O r d η G) (γ t) j i m * vel t i * vel t m) t := by
      have h := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hvel
      simpa [Function.comp_def] using h
    have hfj : HasDerivAt (fun s => frame r d η (γ s) j)
        (fderiv ℝ (fun w => frame r d η w j) (γ t) V0) t :=
      (((contDiff_frame (n := 1) hs j).differentiable one_ne_zero
        (γ t)).hasFDerivAt).comp_hasDerivAt
        t hγ
    exact (hvj.smul hfj).congr_deriv (add_comm _ _)
  have hsum : HasDerivAt (fun s => ∑ j, vel s j • frame r d η (γ s) j)
      (∑ j, (((-∑ i, ∑ m, Γp r d η (pullMetric O r d η G) (γ t) j i m * vel t i * vel t m)) •
          frame r d η (γ t) j +
        vel t j • fderiv ℝ (fun w => frame r d η w j) (γ t) V0)) t :=
    HasDerivAt.fun_sum fun j _ => hterm j
  refine hsum.congr_deriv ?_
  have hlin1 : ∀ j, fderiv ℝ (fun w => frame r d η w j) (γ t) V0 =
      ∑ i, vel t i • fderiv ℝ (fun w => frame r d η w j) (γ t) (frame r d η (γ t) i) := by
    intro j; simp only [V0, map_sum, map_smul]
  have hlin2 : chrMap (pullMetric O r d η G) (γ t) V0 V0 =
      ∑ i, ∑ j, (vel t i * vel t j) •
        chrMap (pullMetric O r d η G) (γ t) (frame r d η (γ t) i) (frame r d η (γ t) j) := by
    simp only [V0, map_sum, map_smul, sum_apply, smul_apply, smul_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by congr 1; ring
  have hcov : ∀ i j, fderiv ℝ (fun w => frame r d η w j) (γ t) (frame r d η (γ t) i) =
      (∑ k, Γp r d η (pullMetric O r d η G) (γ t) k i j • frame r d η (γ t) k) -
        chrMap (pullMetric O r d η G) (γ t) (frame r d η (γ t) i) (frame r d η (γ t) j) := by
    intro i j
    have hc := cov_chart (O := O) (G := G) hs (γ t) i j
    exact eq_sub_of_add_eq hc
  simp_rw [hlin1, hcov, Finset.sum_add_distrib, Finset.smul_sum, smul_sub, smul_smul,
    Finset.sum_sub_distrib]
  rw [hlin2]
  have hcancel :
      (∑ k, (-∑ i, ∑ j, Γp r d η (pullMetric O r d η G) (γ t) k i j * vel t i * vel t j) •
          frame r d η (γ t) k) +
        ∑ j, ∑ i, ∑ k, (vel t j * vel t i * Γp r d η (pullMetric O r d η G) (γ t) k i j) •
          frame r d η (γ t) k = 0 := by
    have hrew1 :
        ∑ k, (-∑ i, ∑ j, Γp r d η (pullMetric O r d η G) (γ t) k i j * vel t i * vel t j) •
          frame r d η (γ t) k =
        -∑ k, ∑ i, ∑ j, (Γp r d η (pullMetric O r d η G) (γ t) k i j * vel t i * vel t j) •
          frame r d η (γ t) k := by
      simp_rw [neg_smul, Finset.sum_neg_distrib, Finset.sum_smul]
    have hrew2 :
        ∑ j, ∑ i, ∑ k, (vel t j * vel t i * Γp r d η (pullMetric O r d η G) (γ t) k i j) •
          frame r d η (γ t) k =
        ∑ k, ∑ i, ∑ j, (Γp r d η (pullMetric O r d η G) (γ t) k i j * vel t i * vel t j) •
          frame r d η (γ t) k := by
      calc ∑ j, ∑ i, ∑ k, (vel t j * vel t i * Γp r d η (pullMetric O r d η G) (γ t) k i j) •
              frame r d η (γ t) k
          = ∑ i, ∑ j, ∑ k, (vel t j * vel t i * Γp r d η (pullMetric O r d η G) (γ t) k i j) •
              frame r d η (γ t) k := Finset.sum_comm
        _ = ∑ i, ∑ k, ∑ j, (vel t j * vel t i * Γp r d η (pullMetric O r d η G) (γ t) k i j) •
              frame r d η (γ t) k := Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ k, ∑ i, ∑ j, (vel t j * vel t i * Γp r d η (pullMetric O r d η G) (γ t) k i j) •
              frame r d η (γ t) k := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun j _ => by congr 1; ring
    rw [hrew1, hrew2, neg_add_cancel]
  have hswap :
      ∑ j, ∑ i, (vel t j * vel t i) •
          chrMap (pullMetric O r d η G) (γ t) (frame r d η (γ t) i) (frame r d η (γ t) j) =
      ∑ i, ∑ j, (vel t i * vel t j) •
          chrMap (pullMetric O r d η G) (γ t) (frame r d η (γ t) i) (frame r d η (γ t) j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1; ring
  rw [hswap]
  simp_rw [Finset.smul_sum, smul_smul]
  calc _ = ((∑ k, (-∑ i, ∑ j, Γp r d η (pullMetric O r d η G) (γ t) k i j * vel t i * vel t j) •
            frame r d η (γ t) k) +
          ∑ j, ∑ i, ∑ k, (vel t j * vel t i * Γp r d η (pullMetric O r d η G) (γ t) k i j) •
            frame r d η (γ t) k) -
          ∑ i, ∑ j, (vel t i * vel t j) •
            chrMap (pullMetric O r d η G) (γ t) (frame r d η (γ t) i) (frame r d η (γ t) j) := by
        abel
    _ = 0 - _ := by rw [hcancel]
    _ = -_ := zero_sub _

/-- **Frame geodesic ODE implies ambient `G`-geodesic ODE** on `q = Ψ ∘ γ` and
`U = DΨ(γ)(∑ vel_i • frame_i)`. -/
theorem hasDerivAt_ambientVel_of_frame {O : E3 ≃ₗᵢ[ℝ] E3} {r d η : ℝ} {G : Form3D}
    (hs : 0 < s₀ r d η) (hG : ThinCapDefs3D.SmoothMetric G) {γ vel : ℝ → E3} {t : ℝ}
    (hγ : HasDerivAt γ (∑ i, vel t i • frame r d η (γ t) i) t)
    (hvel : HasDerivAt vel (WithLp.toLp 2 fun k => -∑ i, ∑ j,
      Γp r d η (pullMetric O r d η G) (γ t) k i j * vel t i * vel t j) t) :
    HasDerivAt (fun s => fderiv ℝ (Ψ O r d η) (γ s) (∑ i, vel s i • frame r d η (γ s) i))
      (-chrMap G (Ψ O r d η (γ t))
        (fderiv ℝ (Ψ O r d η) (γ t) (∑ i, vel t i • frame r d η (γ t) i))
        (fderiv ℝ (Ψ O r d η) (γ t) (∑ i, vel t i • frame r d η (γ t) i))) t := by
  set V : ℝ → E3 := fun s => ∑ i, vel s i • frame r d η (γ s) i
  have hV : HasDerivAt V (-chrMap (pullMetric O r d η G) (γ t) (V t) (V t)) t :=
    hasDerivAt_coordVel_of_frame hs hγ hvel
  have hDΨ : HasDerivAt (fun s => fderiv ℝ (Ψ O r d η) (γ s))
      (fderiv ℝ (fderiv ℝ (Ψ O r d η)) (γ t) (V t)) t :=
    ((((contDiff_Ψ (n := 2)).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
      (γ t)).hasFDerivAt).comp_hasDerivAt
      t hγ
  have hcomp := hDΨ.clm_apply hV
  refine hcomp.congr_deriv ?_
  have hlaw := law_chart (O := O) (r := r) (d := d) (η := η) hs hG (γ t) (V t) (V t)
  simp only [map_neg]
  rw [hlaw]
  abel

end FrameToAmbient

/-! ## Section 6: `TrueFam` Canonical Uniqueness & `O(√c.η)` Chord Arclength -/

section TrueFamUnique

open scoped NNReal
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (symPair)
open MathlibExt.Analysis.Scattering.CapToEuclid3D (contDiff_chrMap)
open MathlibExt.Analysis.Scattering.ShellConvexExtension3D (sphereForm)
open MathlibExt.Analysis.Scattering.CapCoverTrueFam3D (ambientGeo_energy_const)
open MathlibExt.Analysis.Scattering.CapCoverNForm3D (sphereForm_ge_all chord_extend_of_clamp)
open MathlibExt.Analysis.Scattering.BendPositivity3D (norm_fderiv_Ψ_tan_ge)
open MathlibExt.Analysis.Scattering.GeneralFamily3D (cd cd_spec)
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D (kernelTensorVec)

/-- Ambient geodesic spray `(q, v) ↦ (v, -chrMap G q v v)` is Lipschitz on every closed ball. -/
lemma geodesicSpray_lipschitzOn {G : Form3D} (hG : ThinCapDefs3D.SmoothMetric G) (M : ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun p : E3 × E3 => (p.2, -chrMap G p.1 p.2 p.2))
      (Metric.closedBall (0 : E3 × E3) M) := by
  set F : E3 × E3 → E3 × E3 := fun p => (p.2, -chrMap G p.1 p.2 p.2)
  have hF : ContDiff ℝ 1 F :=
    contDiff_snd.prodMk
      ((((contDiff_chrMap hG).comp contDiff_fst).clm_apply contDiff_snd).clm_apply contDiff_snd).neg
  have hcont : Continuous fun p : E3 × E3 => fderiv ℝ F p := hF.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E3 × E3) M).exists_bound_of_continuousOn
    hcont.continuousOn
  set L : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  refine ⟨L, (convex_closedBall (0 : E3 × E3) M).lipschitzOnWith_of_nnNorm_fderiv_le
    (fun p _ => hF.differentiable one_ne_zero p)
    (fun p hp => ?_)⟩
  change ‖fderiv ℝ F p‖ ≤ max C 0
  exact (hC p hp).trans (le_max_left _ _)

/-- **Right-side uniqueness for ambient geodesic ODE** on `Icc a b` (requiring derivatives only on
`Ico a b` and continuity on `Icc a b`). -/
theorem geodesic_ode_unique_Icc_right {G : Form3D} (hG : ThinCapDefs3D.SmoothMetric G)
    {a b : ℝ} {q₁ v₁ q₂ v₂ : ℝ → E3}
    (hq₁c : ContinuousOn q₁ (Icc a b)) (hv₁c : ContinuousOn v₁ (Icc a b))
    (hq₂c : ContinuousOn q₂ (Icc a b)) (hv₂c : ContinuousOn v₂ (Icc a b))
    (hq₁ : ∀ s ∈ Ico a b, HasDerivAt q₁ (v₁ s) s)
    (hv₁ : ∀ s ∈ Ico a b, HasDerivAt v₁ (-chrMap G (q₁ s) (v₁ s) (v₁ s)) s)
    (hq₂ : ∀ s ∈ Ico a b, HasDerivAt q₂ (v₂ s) s)
    (hv₂ : ∀ s ∈ Ico a b, HasDerivAt v₂ (-chrMap G (q₂ s) (v₂ s) (v₂ s)) s)
    (h0q : q₁ a = q₂ a) (h0v : v₁ a = v₂ a) :
    ∀ s ∈ Icc a b, q₁ s = q₂ s ∧ v₁ s = v₂ s := by
  set f₁ : ℝ → E3 × E3 := fun s => (q₁ s, v₁ s)
  set f₂ : ℝ → E3 × E3 := fun s => (q₂ s, v₂ s)
  have hf₁c : ContinuousOn f₁ (Icc a b) := hq₁c.prodMk hv₁c
  have hf₂c : ContinuousOn f₂ (Icc a b) := hq₂c.prodMk hv₂c
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hf₁c
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hf₂c
  set M := max (max M₁ M₂) 1
  obtain ⟨L, hL⟩ := geodesicSpray_lipschitzOn hG M
  have hmem₁ : ∀ s ∈ Ico a b, f₁ s ∈ Metric.closedBall (0 : E3 × E3) M := fun s hs => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hM₁ s (Ico_subset_Icc_self hs)).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hmem₂ : ∀ s ∈ Ico a b, f₂ s ∈ Metric.closedBall (0 : E3 × E3) M := fun s hs => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hM₂ s (Ico_subset_Icc_self hs)).trans ((le_max_right _ _).trans (le_max_left _ _))
  have heq := ODE_solution_unique_of_mem_Icc_right
    (v := fun _ p => (p.2, -chrMap G p.1 p.2 p.2)) (s := fun _ => Metric.closedBall 0 M) (K := L)
    (fun _ _ => hL) hf₁c (fun s hs => ((hq₁ s hs).prodMk (hv₁ s hs)).hasDerivWithinAt) hmem₁
    hf₂c (fun s hs => ((hq₂ s hs).prodMk (hv₂ s hs)).hasDerivWithinAt) hmem₂
    (Prod.ext h0q h0v)
  intro s hs
  exact ⟨congrArg Prod.fst (heq hs), congrArg Prod.snd (heq hs)⟩

/-- **Left-side uniqueness for ambient geodesic ODE** on `Icc a b` (requiring derivatives only on
`Ioc a b` and continuity on `Icc a b`). -/
theorem geodesic_ode_unique_Icc_left {G : Form3D} (hG : ThinCapDefs3D.SmoothMetric G)
    {a b : ℝ} {q₁ v₁ q₂ v₂ : ℝ → E3}
    (hq₁c : ContinuousOn q₁ (Icc a b)) (hv₁c : ContinuousOn v₁ (Icc a b))
    (hq₂c : ContinuousOn q₂ (Icc a b)) (hv₂c : ContinuousOn v₂ (Icc a b))
    (hq₁ : ∀ s ∈ Ioc a b, HasDerivAt q₁ (v₁ s) s)
    (hv₁ : ∀ s ∈ Ioc a b, HasDerivAt v₁ (-chrMap G (q₁ s) (v₁ s) (v₁ s)) s)
    (hq₂ : ∀ s ∈ Ioc a b, HasDerivAt q₂ (v₂ s) s)
    (hv₂ : ∀ s ∈ Ioc a b, HasDerivAt v₂ (-chrMap G (q₂ s) (v₂ s) (v₂ s)) s)
    (h0q : q₁ b = q₂ b) (h0v : v₁ b = v₂ b) :
    ∀ s ∈ Icc a b, q₁ s = q₂ s ∧ v₁ s = v₂ s := by
  set f₁ : ℝ → E3 × E3 := fun s => (q₁ s, v₁ s)
  set f₂ : ℝ → E3 × E3 := fun s => (q₂ s, v₂ s)
  have hf₁c : ContinuousOn f₁ (Icc a b) := hq₁c.prodMk hv₁c
  have hf₂c : ContinuousOn f₂ (Icc a b) := hq₂c.prodMk hv₂c
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hf₁c
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hf₂c
  set M := max (max M₁ M₂) 1
  obtain ⟨L, hL⟩ := geodesicSpray_lipschitzOn hG M
  have hmem₁ : ∀ s ∈ Ioc a b, f₁ s ∈ Metric.closedBall (0 : E3 × E3) M := fun s hs => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hM₁ s (Ioc_subset_Icc_self hs)).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hmem₂ : ∀ s ∈ Ioc a b, f₂ s ∈ Metric.closedBall (0 : E3 × E3) M := fun s hs => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hM₂ s (Ioc_subset_Icc_self hs)).trans ((le_max_right _ _).trans (le_max_left _ _))
  have heq := ODE_solution_unique_of_mem_Icc_left
    (v := fun _ p => (p.2, -chrMap G p.1 p.2 p.2)) (s := fun _ => Metric.closedBall 0 M) (K := L)
    (fun _ _ => hL) hf₁c (fun s hs => ((hq₁ s hs).prodMk (hv₁ s hs)).hasDerivWithinAt) hmem₁
    hf₂c (fun s hs => ((hq₂ s hs).prodMk (hv₂ s hs)).hasDerivWithinAt) hmem₂
    (Prod.ext h0q h0v)
  intro s hs
  exact ⟨congrArg Prod.fst (heq hs), congrArg Prod.snd (heq hs)⟩

variable {K : ChartClass}

/-- Global exterior sphere convexity from `MetricTrueFamData K` with `D.Rrest + 1 ≤ D.R₁`. -/
lemma sphereForm_ge_all_of_data (D : MetricTrueFamData K) (hR : D.Rrest + 1 ≤ D.R₁) :
    ∀ z : E3, D.τlo ≤ ‖z‖ → ∀ v : E3,
      min D.κf 1 * ‖v‖ ^ 2 - D.C₁ * inner ℝ z v ^ 2 ≤ sphereForm K.G z v := by
  refine sphereForm_ge_all D.hC₁ (fun z hz => ?_) D.hfull
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun w => ?_
  exact D.hUM.rest z (by linarith) u w

/-- Chosen height threshold from `D.exists_hasClamp`. -/
def canonicalClampEta (D : MetricTrueFamData K) : ℝ := D.exists_hasClamp.choose

lemma canonicalClampEta_pos (D : MetricTrueFamData K) : 0 < canonicalClampEta D :=
  D.exists_hasClamp.choose_spec.1

lemma canonicalHasClamp (D : MetricTrueFamData K) {c : ChartAt K}
    (hη : c.η ≤ canonicalClampEta D) :
    HasClamp c (ambientGeo (c.metric_eq.symm ▸ D.hUM)) :=
  D.exists_hasClamp.choose_spec.2 c hη

/-- Canonical unclamped coordinate geodesic `Φ (gl c A z lam θ t)` (zero off `capH`, where
`0 ∉ c.ch.region` since `xc 0 = 0`). -/
def canonicalGeo (D : MetricTrueFamData K) (c : ChartAt K) (z : E3) (lam θ t : ℝ) : E3 :=
  letI := Classical.propDecidable
  let q := gl c (ambientGeo (c.metric_eq.symm ▸ D.hUM)) z lam θ t
  if q ∈ capH c.O c.rr c.d then Φ c.O c.rr c.d c.η q else 0

/-- Canonical unclamped frame velocity along `canonicalGeo`. -/
def canonicalVel (D : MetricTrueFamData K) (c : ChartAt K) (z : E3) (lam θ t : ℝ) : E3 :=
  WithLp.toLp 2 fun i =>
    fderiv ℝ (Φ c.O c.rr c.d c.η)
        (gl c (ambientGeo (c.metric_eq.symm ▸ D.hUM)) z lam θ t)
        (gv c (ambientGeo (c.metric_eq.symm ▸ D.hUM)) z lam θ t) i /
      scale c.rr c.d c.η (canonicalGeo D c z lam θ t) i

/-- Canonical `B_F` integral along `canonicalGeo`, independent of any `TrueFam` witness. -/
def canonicalBF (D : MetricTrueFamData K) (c : ChartAt K) (F : ℝ) (u : E3 → Sym6)
    (z : E3) (lam θ : ℝ) : ℂ :=
  ∫ t : ℝ, c.ch.region.indicator (fun _ => (1 : ℂ)) (canonicalGeo D c z lam θ t) *
    ((rexp (F / c.ch.x (canonicalGeo D c z lam θ t) - F / c.ch.x z) : ℝ) : ℂ) *
    ⟪symPair (canonicalVel D c z lam θ t), u (canonicalGeo D c z lam θ t)⟫_ℂ

/-- Combined height threshold for `TrueFam` canonical uniqueness and `O(√c.η)` arclength. -/
def etaCanon (D : MetricTrueFamData K) : ℝ :=
  min (etaBend D) (min (famEta K) (canonicalClampEta D))

lemma etaCanon_pos (D : MetricTrueFamData K) : 0 < etaCanon D :=
  lt_min (etaBend_pos D) (lt_min (famEta_pos K.d_ceiling) (canonicalClampEta_pos D))

/-- **Exact canonical exit interval and uniqueness for EVERY `TrueFam`**: for any `c : ChartAt K`
with `c.η ≤ etaCanon D`, any `fam` satisfying `TrueFam K fam`, any `z ∈ c.ch.region`,
`lam ∈ Function.support K.χ`, and `θ : ℝ`, there exist `a' < 0 < b'` such that:
1. `fam.γ z lam θ t ∈ c.ch.region ↔ t ∈ Ioo a' b'`;
2. `canonicalGeo D c z lam θ t ∈ c.ch.region ↔ t ∈ Ioo a' b'`;
3. on `Ioo a' b'`, `fam.γ z lam θ t = canonicalGeo D c z lam θ t` AND
   `fam.vel z lam θ t = canonicalVel D c z lam θ t`;
4. on `Icc a' b'`, `c.rr - c.η ≤ ‖gl ... t‖ ≤ c.rr + K.l₂ * c.η`. -/
theorem trueFam_eq_canonicalGeo (D : MetricTrueFamData K) (hR : D.Rrest + 1 ≤ D.R₁)
    (c : ChartAt K) (hη : c.η ≤ etaCanon D)
    {fam : CurveFamily c.ch} (hfam : TrueFam K fam)
    {z : E3} (hz : z ∈ c.ch.region) {lam θ : ℝ} (hlam : lam ∈ Function.support K.χ) :
    ∃ a' b' : ℝ, a' < 0 ∧ 0 < b' ∧
      (∀ t, fam.γ z lam θ t ∈ c.ch.region ↔ t ∈ Ioo a' b') ∧
      (∀ t, canonicalGeo D c z lam θ t ∈ c.ch.region ↔ t ∈ Ioo a' b') ∧
      (∀ t ∈ Ioo a' b', fam.γ z lam θ t = canonicalGeo D c z lam θ t ∧
        fam.vel z lam θ t = canonicalVel D c z lam θ t) ∧
      (∀ t ∈ Icc a' b',
        c.rr - c.η ≤ ‖gl c (ambientGeo (c.metric_eq.symm ▸ D.hUM)) z lam θ t‖ ∧
        ‖gl c (ambientGeo (c.metric_eq.symm ▸ D.hUM)) z lam θ t‖ ≤ c.rr + K.l₂ * c.η) := by
  have hηB : c.η ≤ etaBend D := hη.trans (min_le_left _ _)
  have hηC : c.η ≤ canonicalClampEta D := hη.trans ((min_le_right _ _).trans (min_le_right _ _))
  set hUMc := c.metric_eq.symm ▸ D.hUM
  set A := ambientGeo hUMc
  set q := gl c A z lam θ
  set v := gv c A z lam θ
  set ρ := c.rr + K.l₂ * c.η
  have hC : HasClamp c A := canonicalHasClamp D hηC
  have hfull_all : ∀ y : E3, D.τlo ≤ ‖y‖ → ∀ w : E3,
      min D.κf 1 * ‖w‖ ^ 2 - D.C₁ * inner ℝ y w ^ 2 ≤ sphereForm c.G y w := fun y hy w => by
    have := sphereForm_ge_all_of_data D hR y hy w; rwa [← c.metric_eq] at this
  have hcan_pos : ∀ t, q t ∈ capH c.O c.rr c.d →
      canonicalGeo D c z lam θ t = Φ c.O c.rr c.d c.η (q t) := fun t ht => by
    classical
    dsimp only [canonicalGeo]; rw [ite_eq_left_iff]; exact fun h => absurd ht h
  have hcan_neg : ∀ t, q t ∉ capH c.O c.rr c.d →
      canonicalGeo D c z lam θ t = 0 := fun t ht => by
    classical
    dsimp only [canonicalGeo]; rw [ite_eq_right_iff]; exact fun h => absurd h ht
  have hτ_le_ρ : D.τlo ≤ ρ := by
    have h1 : 0 < K.l₂ * c.η := mul_pos K.l₂_pos c.η_pos
    dsimp only [ρ]; linarith [D.hτrlo, c.mem.rr_mem.1]
  obtain ⟨_, a', b', _, _, ha'0, hb'0, _, ha_le, hb_le, _, _, hin, hout⟩ :=
    chord_extend_of_clamp c hUMc (c.metric_eq.symm ▸ D.hG4) D.hτlo (lt_min D.hκf one_pos) D.hC₁
      hfull_all hτ_le_ρ hC hz hlam (R := 0)
  have hcd := cd_spec hC hz.1.ne' lam θ
  -- On `[a', b']`, `q t ∈ good c` and `0 < xc (Φ (q t))` (connectedness from `t = 0`)
  have hgood_ab : ∀ t ∈ Icc a' b', q t ∈ GeneralFamily3D.good c := fun t ht =>
    hcd.hgood t ⟨by linarith [ha_le, ht.1, hcd.hδ], by linarith [hb_le, ht.2, hcd.hδ]⟩
  have hxc_pos_ab : ∀ t ∈ Icc a' b', 0 < xc c.rr c.d c.η (Φ c.O c.rr c.d c.η (q t)) := by
    have hcont : ContinuousOn (fun s => xc c.rr c.d c.η (Φ c.O c.rr c.d c.η (q s))) (Icc a' b') :=
      (PolarCapScatChart3D.contDiff_xc (n := 0)).continuous.continuousOn.comp
        ((isInvPair_cap c.s₀_pos).smooth_inv.continuousOn.comp
          (GeneralFamily3D.continuous_gl (c := c) (A := A) z lam θ).continuousOn
          fun s hs => (hgood_ab s hs).1)
        (mapsTo_univ _ _)
    intro t ht
    by_contra hle
    have hne : xc c.rr c.d c.η (Φ c.O c.rr c.d c.η (q t)) ≠ 0 := (hgood_ab t ht).2
    have hlt : xc c.rr c.d c.η (Φ c.O c.rr c.d c.η (q t)) < 0 :=
      lt_of_le_of_ne (not_lt.1 hle) hne
    have h0val : xc c.rr c.d c.η (Φ c.O c.rr c.d c.η (q 0)) = xc c.rr c.d c.η z := by
      simp only [q, gl, A.Y_zero, (isInvPair_cap c.s₀_pos).left]
    rcases le_total t 0 with ht0 | h0t
    · have hsub : Icc t 0 ⊆ Icc a' b' := fun s hs => ⟨ht.1.trans hs.1, hs.2.trans hb'0.le⟩
      obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc ht0 (hcont.mono hsub)
        ⟨hlt.le, by rw [h0val]; exact hz.1.le⟩
      exact (hgood_ab s (hsub hs)).2 hs0
    · have hsub : Icc 0 t ⊆ Icc a' b' := fun s hs => ⟨ha'0.le.trans hs.1, hs.2.trans ht.2⟩
      obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' h0t (hcont.mono hsub)
        ⟨hlt.le, by rw [h0val]; exact hz.1.le⟩
      exact (hgood_ab s (hsub hs)).2 hs0
  -- Hence `canonicalGeo t ∈ c.ch.region ↔ t ∈ Ioo a' b'`
  have hcanon_iff : ∀ t, canonicalGeo D c z lam θ t ∈ c.ch.region ↔ t ∈ Ioo a' b' := by
    intro t; constructor
    · intro hmem
      by_contra hnot
      have hge := hout t hnot
      by_cases hcap : q t ∈ capH c.O c.rr c.d
      · have hlt : ‖Ψ c.O c.rr c.d c.η (canonicalGeo D c z lam θ t)‖ < ρ := hmem.2
        rw [hcan_pos t hcap, (isInvPair_cap c.s₀_pos).right (q t) hcap] at hlt
        linarith
      · have hx0 : 0 < xc c.rr c.d c.η (canonicalGeo D c z lam θ t) := hmem.1
        rw [hcan_neg t hcap] at hx0
        simp only [xc, PiLp.zero_apply, Real.exp_zero, sub_self, mul_zero,
          lt_self_iff_false] at hx0
    · intro ht
      have hcap := (hgood_ab t (Ioo_subset_Icc_self ht)).1
      rw [hcan_pos t hcap]
      refine ⟨hxc_pos_ab t (Ioo_subset_Icc_self ht), ?_⟩
      change ‖Ψ c.O c.rr c.d c.η (Φ c.O c.rr c.d c.η (q t))‖ < ρ
      rw [(isInvPair_cap c.s₀_pos).right (q t) hcap]
      exact hin t ht
  -- Height bounds on `Icc a' b'`
  have hnorm_ab : ∀ t ∈ Icc a' b', c.rr - c.η ≤ ‖q t‖ ∧ ‖q t‖ ≤ ρ := by
    have hlo_oo : ∀ t ∈ Ioo a' b', c.rr - c.η ≤ ‖q t‖ := by
      intro t ht
      have hm := (hcanon_iff t).2 ht
      have hd0 : 0 < c.d := K.dlo_pos.trans_le c.mem.d_mem.1
      have hr0 : 0 < c.rr := K.rlo_pos.trans_le c.mem.rr_mem.1
      have hηr2 : c.η ≤ K.rlo / 2 := hηB.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hηr : c.η < c.rr := by linarith [c.mem.rr_mem.1, K.rlo_pos]
      have hp : ‖c.d • x₀ c.O c.rr‖ = c.d * c.rr := by
        simp only [norm_smul, norm_x₀ (O := c.O) hr0.le, Real.norm_of_nonneg hd0.le]
      have hxc := xc_eq (O := c.O) c.s₀_pos (canonicalGeo D c z lam θ t)
      have hcb := cap_bounds hd0 hηr c.η_pos.le (mul_nonneg K.l₂_pos.le c.η_pos.le) hp
        (by linarith [hm.1, hxc]) hm.2.le
      have hcap_t := (hgood_ab t (Ioo_subset_Icc_self ht)).1
      have hΨ : Ψ c.O c.rr c.d c.η (canonicalGeo D c z lam θ t) = q t := by
        rw [hcan_pos t hcap_t]
        exact (isInvPair_cap c.s₀_pos).right (q t) hcap_t
      rw [hΨ] at hcb; exact hcb.2.2.1
    intro t ht
    have hcq : Continuous fun s => ‖q s‖ :=
      (GeneralFamily3D.continuous_gl (c := c) (A := A) z lam θ).norm
    have hcl : t ∈ closure (Ioo a' b') := by
      rw [closure_Ioo (ha'0.trans hb'0).ne]; exact ht
    constructor
    · exact isClosed_le continuous_const hcq |>.closure_subset_iff.2 hlo_oo hcl
    · exact isClosed_le hcq continuous_const |>.closure_subset_iff.2 (fun s hs => (hin s hs).le) hcl
  -- Lift `fam` to ambient coordinates `(Q, V)`
  set γ := fam.γ z lam θ
  set vel := fam.vel z lam θ
  set Q : ℝ → E3 := fun s => Ψ c.O c.rr c.d c.η (γ s)
  set V : ℝ → E3 := fun s => fderiv ℝ (Ψ c.O c.rr c.d c.η) (γ s)
    (∑ i, vel s i • frame c.rr c.d c.η (γ s) i)
  have hγd : ∀ s, HasDerivAt γ (∑ i, vel s i • frame c.rr c.d c.η (γ s) i) s :=
    fam.hasDerivAt_γ z lam θ
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun s => (hγd s).continuousAt
  have hvelc : Continuous vel := (hfam.1 z lam θ hlam).1
  have hQd : ∀ s, HasDerivAt Q (V s) s := fun s =>
    (((contDiff_Ψ (n := 1)).differentiable one_ne_zero (γ s)).hasFDerivAt).comp_hasDerivAt s (hγd s)
  have hQc : Continuous Q := continuous_iff_continuousAt.2 fun s => (hQd s).continuousAt
  have hVc : Continuous V := by
    have hD : Continuous fun s => fderiv ℝ (Ψ c.O c.rr c.d c.η) (γ s) :=
      ((contDiff_Ψ (n := 2)).continuous_fderiv (by norm_num)).comp hγc
    have hsum : Continuous fun s => ∑ i, vel s i • frame c.rr c.d c.η (γ s) i :=
      continuous_finsetSum _ fun i _ =>
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hvelc).smul
          (((contDiff_frame (n := 1) c.s₀_pos i).continuous).comp hγc)
    exact hD.clm_apply hsum
  have hQ0 : Q 0 = q 0 := by simp only [Q, q, gl, A.Y_zero, γ, fam.start]
  have hV0 : V 0 = v 0 := by
    simp only [V, v, gv, A.Yd_zero, γ, fam.start, vel, hfam.2.2.1.2 z lam θ, uvec, launchW]
  -- Helper: from `(Q t, V t) = (q t, v t)` and `q t ∈ good c`, recover `γ t` and `vel t`
  have hrecover : ∀ t, Q t = q t → V t = v t → t ∈ Icc a' b' →
      γ t = canonicalGeo D c z lam θ t ∧ vel t = canonicalVel D c z lam θ t := by
    intro t hQt hVt ht
    have hcap := (hgood_ab t ht).1
    have hγeq : γ t = canonicalGeo D c z lam θ t := by
      have hL := (isInvPair_cap (O := c.O) c.s₀_pos).left (γ t)
      rw [hcan_pos t hcap, ← hQt, ← hL]
    refine ⟨hγeq, ?_⟩
    have hxcne : xc c.rr c.d c.η (γ t) ≠ 0 := by
      rw [hγeq, hcan_pos t hcap]; exact (hgood_ab t ht).2
    have hDΦDΨ : fderiv ℝ (Φ c.O c.rr c.d c.η) (q t) (V t) =
        ∑ i, vel t i • frame c.rr c.d c.η (γ t) i := by
      have h1 : HasFDerivAt (Φ c.O c.rr c.d c.η) (fderiv ℝ (Φ c.O c.rr c.d c.η) (Q t)) (Q t) :=
        (((isInvPair_cap c.s₀_pos).smooth_inv.contDiffAt
          (CapToEuclid3D.isOpen_capH.mem_nhds (by rw [hQt]; exact hcap))).differentiableAt
          (by norm_num)).hasFDerivAt
      have h2 : HasFDerivAt (Ψ c.O c.rr c.d c.η) (fderiv ℝ (Ψ c.O c.rr c.d c.η) (γ t)) (γ t) :=
        ((contDiff_Ψ (n := 1)).differentiable one_ne_zero (γ t)).hasFDerivAt
      have hcomp := h1.comp (γ t) h2
      have hid : Φ c.O c.rr c.d c.η ∘ Ψ c.O c.rr c.d c.η = id :=
        funext fun w => (isInvPair_cap c.s₀_pos).left w
      rw [hid] at hcomp
      have hu := hcomp.unique (hasFDerivAt_id (γ t))
      have hv := congrArg (fun L : E3 →L[ℝ] E3 => L (∑ i, vel t i • frame c.rr c.d c.η (γ t) i)) hu
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hQt] using hv
    have hsum_eq : ∑ i, (vel t i - canonicalVel D c z lam θ t i) • frame c.rr c.d c.η (γ t) i =
        0 := by
      have hsc : ∀ i, scale c.rr c.d c.η (canonicalGeo D c z lam θ t) i ≠ 0 := fun i => by
        rw [hcan_pos t hcap]
        unfold scale
        split_ifs
        · exact div_ne_zero (pow_ne_zero 2 (hgood_ab t ht).2) (ρc_pos c.s₀_pos _).ne'
        · exact (hgood_ab t ht).2
      have hcan : ∑ i, canonicalVel D c z lam θ t i • frame c.rr c.d c.η (γ t) i =
          fderiv ℝ (Φ c.O c.rr c.d c.η) (q t) (v t) := by
        rw [hγeq]
        have : ∀ i,
            canonicalVel D c z lam θ t i • frame c.rr c.d c.η (canonicalGeo D c z lam θ t) i =
            (fderiv ℝ (Φ c.O c.rr c.d c.η) (q t) (v t)) i • PolarCapScatChart3D.e i := fun i => by
          rw [frame, smul_smul]; congr 1
          simp only [canonicalVel]
          exact div_mul_cancel₀ _ (hsc i)
        simp_rw [this]
        exact CapToEuclid3D.sum_smul_e _
      simp_rw [sub_smul, Finset.sum_sub_distrib, hcan, ← hDΦDΨ, hVt, sub_self]
    ext i
    have hi := GeneralFamily3D.frame_indep (c := c) hxcne _ hsum_eq i
    linarith
  -- Part A: `γ t ∈ c.ch.region → t ∈ Ioo a' b'` (via `SingleArcOn` + ODE uniqueness)
  have hmem_imp : ∀ t, γ t ∈ c.ch.region → t ∈ Ioo a' b' := by
    intro t ht
    have hEq : Q t = q t := by
      rcases le_total 0 t with h0t | ht0
      · have hVd : ∀ s ∈ Ico 0 t, HasDerivAt V (-chrMap c.G (Q s) (V s) (V s)) s := fun s hs =>
          hasDerivAt_ambientVel_of_frame c.s₀_pos c.mem.metric (hγd s)
            (hfam.2.2.2 z lam θ hlam 0 t (by simpa [γ, fam.start] using hz) ht s
              (Ico_subset_Icc_self hs))
        exact (geodesic_ode_unique_Icc_right c.mem.metric hQc.continuousOn hVc.continuousOn
          (GeneralFamily3D.continuous_gl (c := c) (A := A) z lam θ).continuousOn
          (GeneralFamily3D.continuous_gv (c := c) (A := A) z lam θ).continuousOn
          (fun s _ => hQd s) hVd (fun s _ => A.hasDerivAt_Y _ _ s)
          (fun s _ => A.hasDerivAt_Yd _ _ s) hQ0 hV0 t ⟨h0t, le_rfl⟩).1
      · have hVd : ∀ s ∈ Ioc t 0, HasDerivAt V (-chrMap c.G (Q s) (V s) (V s)) s := fun s hs =>
          hasDerivAt_ambientVel_of_frame c.s₀_pos c.mem.metric (hγd s)
            (hfam.2.2.2 z lam θ hlam t 0 ht (by simpa [γ, fam.start] using hz) s
              (Ioc_subset_Icc_self hs))
        exact (geodesic_ode_unique_Icc_left c.mem.metric hQc.continuousOn hVc.continuousOn
          (GeneralFamily3D.continuous_gl (c := c) (A := A) z lam θ).continuousOn
          (GeneralFamily3D.continuous_gv (c := c) (A := A) z lam θ).continuousOn
          (fun s _ => hQd s) hVd (fun s _ => A.hasDerivAt_Y _ _ s)
          (fun s _ => A.hasDerivAt_Yd _ _ s) hQ0 hV0 t ⟨le_rfl, ht0⟩).1
    by_contra hnot
    have hge := hout t hnot
    have hlt : ‖Q t‖ < ρ := ht.2
    rw [hEq] at hlt; linarith
  -- Part B: `t ∈ Ioo a' b' → γ t ∈ c.ch.region ∧ γ t = canonicalGeo t ∧ vel t = canonicalVel t`
  have hopen_reg : IsOpen c.ch.region :=
    (isOpen_lt continuous_const (PolarCapScatChart3D.contDiff_xc (n := 0)).continuous).inter
      (isOpen_lt (contDiff_Ψ (n := 0)).continuous.norm continuous_const)
  have hoo_imp : ∀ t ∈ Ioo a' b', γ t ∈ c.ch.region ∧
      γ t = canonicalGeo D c z lam θ t ∧ vel t = canonicalVel D c z lam θ t := by
    intro t ht
    rcases le_total 0 t with h0t | ht0
    · have hstay : ∀ s ∈ Icc 0 t, γ s ∈ c.ch.region := by
        by_contra hbad
        push Not at hbad
        obtain ⟨t₂, ht₂, hnot₂⟩ := hbad
        set S := {s ∈ Icc 0 t | γ s ∉ c.ch.region}
        have hSn : S.Nonempty := ⟨t₂, ht₂, hnot₂⟩
        have hSb : BddBelow S := ⟨0, fun _ hs => hs.1.1⟩
        set t₁ := sInf S
        have hScl : IsClosed S := isClosed_Icc.inter (hopen_reg.isClosed_compl.preimage hγc)
        have ht₁S : t₁ ∈ S := hScl.csInf_mem hSn hSb
        have hlt_all : ∀ s ∈ Ico 0 t₁, γ s ∈ c.ch.region := fun s hs => by
          by_contra hns
          exact (not_le.2 hs.2) (csInf_le hSb ⟨⟨hs.1, hs.2.le.trans ht₁S.1.2⟩, hns⟩)
        have hVd : ∀ s ∈ Ico 0 t₁, HasDerivAt V (-chrMap c.G (Q s) (V s) (V s)) s := fun s hs =>
          hasDerivAt_ambientVel_of_frame c.s₀_pos c.mem.metric (hγd s)
            ((hfam.1 z lam θ hlam).2 s (hlt_all s hs))
        have heq₁ := geodesic_ode_unique_Icc_right c.mem.metric hQc.continuousOn hVc.continuousOn
          (GeneralFamily3D.continuous_gl (c := c) (A := A) z lam θ).continuousOn
          (GeneralFamily3D.continuous_gv (c := c) (A := A) z lam θ).continuousOn
          (fun s _ => hQd s) hVd (fun s _ => A.hasDerivAt_Y _ _ s)
          (fun s _ => A.hasDerivAt_Yd _ _ s) hQ0 hV0 t₁ ⟨ht₁S.1.1, le_rfl⟩
        have ht₁oo : t₁ ∈ Ioo a' b' := ⟨ha'0.trans_le ht₁S.1.1, ht₁S.1.2.trans_lt ht.2⟩
        have hrec := hrecover t₁ heq₁.1 heq₁.2 (Ioo_subset_Icc_self ht₁oo)
        exact ht₁S.2 (by rw [hrec.1]; exact (hcanon_iff t₁).2 ht₁oo)
      have hVd : ∀ s ∈ Ico 0 t, HasDerivAt V (-chrMap c.G (Q s) (V s) (V s)) s := fun s hs =>
        hasDerivAt_ambientVel_of_frame c.s₀_pos c.mem.metric (hγd s)
          ((hfam.1 z lam θ hlam).2 s (hstay s (Ico_subset_Icc_self hs)))
      have heq := geodesic_ode_unique_Icc_right c.mem.metric hQc.continuousOn hVc.continuousOn
        (GeneralFamily3D.continuous_gl (c := c) (A := A) z lam θ).continuousOn
        (GeneralFamily3D.continuous_gv (c := c) (A := A) z lam θ).continuousOn
        (fun s _ => hQd s) hVd (fun s _ => A.hasDerivAt_Y _ _ s)
        (fun s _ => A.hasDerivAt_Yd _ _ s) hQ0 hV0 t ⟨h0t, le_rfl⟩
      exact ⟨hstay t ⟨h0t, le_rfl⟩, hrecover t heq.1 heq.2 (Ioo_subset_Icc_self ht)⟩
    · have hstay : ∀ s ∈ Icc t 0, γ s ∈ c.ch.region := by
        by_contra hbad
        push Not at hbad
        obtain ⟨t₂, ht₂, hnot₂⟩ := hbad
        set S := {s ∈ Icc t 0 | γ s ∉ c.ch.region}
        have hSn : S.Nonempty := ⟨t₂, ht₂, hnot₂⟩
        have hSb : BddAbove S := ⟨0, fun _ hs => hs.1.2⟩
        set t₁ := sSup S
        have hScl : IsClosed S := isClosed_Icc.inter (hopen_reg.isClosed_compl.preimage hγc)
        have ht₁S : t₁ ∈ S := hScl.csSup_mem hSn hSb
        have hgt_all : ∀ s ∈ Ioc t₁ 0, γ s ∈ c.ch.region := fun s hs => by
          by_contra hns
          exact (not_le.2 hs.1) (le_csSup hSb ⟨⟨ht₁S.1.1.trans hs.1.le, hs.2⟩, hns⟩)
        have hVd : ∀ s ∈ Ioc t₁ 0, HasDerivAt V (-chrMap c.G (Q s) (V s) (V s)) s := fun s hs =>
          hasDerivAt_ambientVel_of_frame c.s₀_pos c.mem.metric (hγd s)
            ((hfam.1 z lam θ hlam).2 s (hgt_all s hs))
        have heq₁ := geodesic_ode_unique_Icc_left c.mem.metric hQc.continuousOn hVc.continuousOn
          (GeneralFamily3D.continuous_gl (c := c) (A := A) z lam θ).continuousOn
          (GeneralFamily3D.continuous_gv (c := c) (A := A) z lam θ).continuousOn
          (fun s _ => hQd s) hVd (fun s _ => A.hasDerivAt_Y _ _ s)
          (fun s _ => A.hasDerivAt_Yd _ _ s) hQ0 hV0 t₁ ⟨le_rfl, ht₁S.1.2⟩
        have ht₁oo : t₁ ∈ Ioo a' b' := ⟨ht.1.trans_le ht₁S.1.1, ht₁S.1.2.trans_lt hb'0⟩
        have hrec := hrecover t₁ heq₁.1 heq₁.2 (Ioo_subset_Icc_self ht₁oo)
        exact ht₁S.2 (by rw [hrec.1]; exact (hcanon_iff t₁).2 ht₁oo)
      have hVd : ∀ s ∈ Ioc t 0, HasDerivAt V (-chrMap c.G (Q s) (V s) (V s)) s := fun s hs =>
        hasDerivAt_ambientVel_of_frame c.s₀_pos c.mem.metric (hγd s)
          ((hfam.1 z lam θ hlam).2 s (hstay s (Ioc_subset_Icc_self hs)))
      have heq := geodesic_ode_unique_Icc_left c.mem.metric hQc.continuousOn hVc.continuousOn
        (GeneralFamily3D.continuous_gl (c := c) (A := A) z lam θ).continuousOn
        (GeneralFamily3D.continuous_gv (c := c) (A := A) z lam θ).continuousOn
        (fun s _ => hQd s) hVd (fun s _ => A.hasDerivAt_Y _ _ s)
        (fun s _ => A.hasDerivAt_Yd _ _ s) hQ0 hV0 t ⟨le_rfl, ht0⟩
      exact ⟨hstay t ⟨le_rfl, ht0⟩, hrecover t heq.1 heq.2 (Ioo_subset_Icc_self ht)⟩
  exact ⟨a', b', ha'0, hb'0,
    fun t => ⟨hmem_imp t, fun ht => (hoo_imp t ht).1⟩,
    hcanon_iff, fun t ht => (hoo_imp t ht).2, hnorm_ab⟩

/-- **Family-independence of `B_F` and `launchP`**: for EVERY `fam` satisfying `TrueFam K fam`,
`fam.BF F u z lam θ = canonicalBF D c F u z lam θ` (on `lam ∈ support K.χ`, `z ∈ c.ch.region`)
and `launchP fam z lam θ = symPair (WithLp.toLp 2 ![lam, cos θ, sin θ])`. -/
theorem trueFam_BF_eq_canonical (D : MetricTrueFamData K) (hR : D.Rrest + 1 ≤ D.R₁)
    (c : ChartAt K) (hη : c.η ≤ etaCanon D)
    {fam : CurveFamily c.ch} (hfam : TrueFam K fam) (F : ℝ) (u : E3 → Sym6)
    {z : E3} (hz : z ∈ c.ch.region) {lam θ : ℝ} (hlam : lam ∈ Function.support K.χ) :
    fam.BF F u z lam θ = canonicalBF D c F u z lam θ ∧
      launchP fam z lam θ = symPair (WithLp.toLp 2 ![lam, Real.cos θ, Real.sin θ]) := by
  obtain ⟨a', b', _, _, hiff1, hiff2, heq, _⟩ :=
    trueFam_eq_canonicalGeo D hR c hη hfam hz hlam (θ := θ)
  refine ⟨?_, by simp [launchP, hfam.2.2.1.2 z lam θ]⟩
  unfold CurveFamily.BF canonicalBF
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ Ioo a' b'
  · obtain ⟨hγ, hv⟩ := heq t ht
    dsimp only
    rw [hγ, hv]
  · have h1 : fam.γ z lam θ t ∉ c.ch.region := fun h => ht ((hiff1 t).1 h)
    have h2 : canonicalGeo D c z lam θ t ∉ c.ch.region := fun h => ht ((hiff2 t).1 h)
    simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]

/-- Uniform ambient geodesic speed lower bound in terms of `‖launchW c z lam θ‖`. -/
private lemma launch_speed_lower_of_data (D : MetricTrueFamData K) (c : ChartAt K)
    (hηB : c.η ≤ etaBend D) (hηx : c.η ≤ K.rlo / (2 * (1 + K.l₂)))
    {z : E3} (hz : z ∈ c.ch.region) {lam θ : ℝ} (hlam : lam ∈ Function.support K.χ) (s : ℝ) :
    (D.cG / metricUpperB D) * (K.rlo ^ 2 / (16 * (1 + K.Λχ ^ 2))) *
        ‖launchW c z lam θ‖ ^ 2 ≤
      ‖gv c (ambientGeo (c.metric_eq.symm ▸ D.hUM)) z lam θ s‖ ^ 2 := by
  set B := metricUpperB D
  have hB : 0 < B := metricUpperB_pos D
  have hrlo : 0 < K.rlo := K.rlo_pos
  have hl₂ : 0 < K.l₂ := K.l₂_pos
  have hηY : c.η ≤ etaY K.rlo K.dlo K.l₂ := hηB.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hηr2 : c.η ≤ K.rlo / 2 := hηB.trans ((min_le_right _ _).trans (min_le_left _ _))
  set hUMc := c.metric_eq.symm ▸ D.hUM
  set A := ambientGeo hUMc
  set q := gl c A z lam θ
  set v := gv c A z lam θ
  set L := ‖launchW c z lam θ‖
  have hv0_ge : K.rlo ^ 2 / (16 * (1 + K.Λχ ^ 2)) * L ^ 2 ≤ ‖v 0‖ ^ 2 := by
    have hlat : z 1 ^ 2 + z 2 ^ 2 ≤ 1 :=
      lat_le_one (O := c.O) hrlo c.mem.rr_mem.1 K.dlo_pos c.mem.d_mem.1
        (c.mem.d_mem.2.trans K.dhi_le_one) hl₂.le c.η_pos.le hηY hz
    have hρ_ge : K.rlo / 2 ≤ ρc c.rr c.d c.η z := by
      have hs0 : K.rlo / 2 ≤ s₀ c.rr c.d c.η := by
        unfold s₀; nlinarith [c.mem.rr_mem.1, hηr2, mul_nonneg c.mem.d_pos.le c.mem.rr_pos.le]
      have : xc c.rr c.d c.η z = ρc c.rr c.d c.η z - s₀ c.rr c.d c.η := by unfold xc ρc; ring
      linarith [hz.1]
    have hxc_le : xc c.rr c.d c.η z ≤ K.rlo / 2 := by
      have h1 := xc_le_of_region (O := c.O) c.mem.rr_pos.le c.mem.d_pos.le c.s₀_pos hz
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (1 + K.l₂))).1 hηx
      linarith
    have hW0 : launchW c z lam θ 0 = lam * xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z := by
      simp [launchW, frame, scale, Fin.sum_univ_three, PolarCapScatChart3D.e_apply]; ring
    have hW1 : launchW c z lam θ 1 = Real.cos θ * xc c.rr c.d c.η z := by
      simp [launchW, frame, scale, Fin.sum_univ_three, PolarCapScatChart3D.e_apply]
    have hW2 : launchW c z lam θ 2 = Real.sin θ * xc c.rr c.d c.η z := by
      simp [launchW, frame, scale, Fin.sum_univ_three, PolarCapScatChart3D.e_apply]
    have htan_sq : launchW c z lam θ 1 ^ 2 + launchW c z lam θ 2 ^ 2 = xc c.rr c.d c.η z ^ 2 := by
      rw [hW1, hW2]; nlinarith [Real.cos_sq_add_sin_sq θ]
    have hlam_le : |lam| ≤ K.Λχ := K.χ_supp lam hlam
    have hlam_sq : lam ^ 2 ≤ K.Λχ ^ 2 := by rw [← sq_abs lam]; nlinarith [abs_nonneg lam]
    have hratio : xc c.rr c.d c.η z / ρc c.rr c.d c.η z ≤ 1 :=
      (div_le_one (by linarith)).2 (hxc_le.trans hρ_ge)
    have hW0_sq : launchW c z lam θ 0 ^ 2 ≤ K.Λχ ^ 2 * xc c.rr c.d c.η z ^ 2 := by
      rw [hW0]
      have h1 : (lam * xc c.rr c.d c.η z ^ 2 / ρc c.rr c.d c.η z) ^ 2 =
          lam ^ 2 * (xc c.rr c.d c.η z / ρc c.rr c.d c.η z) ^ 2 * xc c.rr c.d c.η z ^ 2 := by
        ring
      rw [h1]
      have hr2 : (xc c.rr c.d c.η z / ρc c.rr c.d c.η z) ^ 2 ≤ 1 := by
        have hnn : 0 ≤ xc c.rr c.d c.η z / ρc c.rr c.d c.η z :=
          div_nonneg hz.1.le (ρc_pos c.s₀_pos z).le
        nlinarith only [hnn, hratio]
      calc lam ^ 2 * (xc c.rr c.d c.η z / ρc c.rr c.d c.η z) ^ 2 * xc c.rr c.d c.η z ^ 2
          ≤ K.Λχ ^ 2 * 1 * xc c.rr c.d c.η z ^ 2 := by gcongr
        _ = K.Λχ ^ 2 * xc c.rr c.d c.η z ^ 2 := by ring
    have hLsq : L ^ 2 ≤ (1 + K.Λχ ^ 2) * (launchW c z lam θ 1 ^ 2 + launchW c z lam θ 2 ^ 2) := by
      have heq : L ^ 2 = launchW c z lam θ 0 ^ 2 + launchW c z lam θ 1 ^ 2 +
          launchW c z lam θ 2 ^ 2 := by
        simp only [L, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      rw [heq, add_assoc, htan_sq]; linarith only [hW0_sq]
    have htan := norm_fderiv_Ψ_tan_ge (O := c.O) (r := c.rr) (d := c.d) (η := c.η) z
      (launchW c z lam θ)
    have hv0_eq : v 0 = fderiv ℝ (Ψ c.O c.rr c.d c.η) z (launchW c z lam θ) := by
      simp [v, gv, A.Yd_zero, uvec]
    rw [← hv0_eq] at htan
    have hden : (1 + z 1 ^ 2 + z 2 ^ 2) ^ 2 ≤ 4 := by
      have : 0 ≤ 1 + z 1 ^ 2 + z 2 ^ 2 := by positivity
      nlinarith only [hlat, this]
    have hρ2 : K.rlo ^ 2 / 4 ≤ ρc c.rr c.d c.η z ^ 2 := by nlinarith only [hρ_ge, hrlo]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h1 : K.rlo ^ 2 / 4 * (launchW c z lam θ 1 ^ 2 + launchW c z lam θ 2 ^ 2) ≤
        4 * ‖v 0‖ ^ 2 :=
      calc K.rlo ^ 2 / 4 * (launchW c z lam θ 1 ^ 2 + launchW c z lam θ 2 ^ 2)
          ≤ ρc c.rr c.d c.η z ^ 2 * (launchW c z lam θ 1 ^ 2 + launchW c z lam θ 2 ^ 2) :=
            mul_le_mul_of_nonneg_right hρ2 (by positivity)
        _ ≤ (1 + z 1 ^ 2 + z 2 ^ 2) ^ 2 * ‖v 0‖ ^ 2 := htan
        _ ≤ 4 * ‖v 0‖ ^ 2 := mul_le_mul_of_nonneg_right hden (sq_nonneg _)
    calc K.rlo ^ 2 * L ^ 2
        ≤ K.rlo ^ 2 * ((1 + K.Λχ ^ 2) * (launchW c z lam θ 1 ^ 2 + launchW c z lam θ 2 ^ 2)) :=
          mul_le_mul_of_nonneg_left hLsq (sq_nonneg _)
      _ = 4 * (1 + K.Λχ ^ 2) *
            (K.rlo ^ 2 / 4 * (launchW c z lam θ 1 ^ 2 + launchW c z lam θ 2 ^ 2)) := by ring
      _ ≤ 4 * (1 + K.Λχ ^ 2) * (4 * ‖v 0‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ‖v 0‖ ^ 2 * (16 * (1 + K.Λχ ^ 2)) := by ring
  have hE := ambientGeo_energy_const hUMc (Ψ c.O c.rr c.d c.η z) (uvec c z lam θ) s
  have hq0 : q 0 = Ψ c.O c.rr c.d c.η z := A.Y_zero _ _
  have hv0 : v 0 = uvec c z lam θ := A.Yd_zero _ _
  have hE' : c.G (q s) (v s) (v s) = c.G (q 0) (v 0) (v 0) := by
    rw [hq0, hv0]; exact hE
  have hco : D.cG * ‖v 0‖ ^ 2 ≤ c.G (q 0) (v 0) (v 0) := hUMc.coercive (q 0) (v 0)
  have hup : c.G (q s) (v s) (v s) ≤ B * ‖v s‖ ^ 2 := by
    have := metricUpperB_spec D (q s) (v s); rwa [← c.metric_eq] at this
  have h1 : D.cG / B * ‖v 0‖ ^ 2 ≤ ‖v s‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hB]; linarith
  calc (D.cG / B) * (K.rlo ^ 2 / (16 * (1 + K.Λχ ^ 2))) * L ^ 2
      = (D.cG / B) * (K.rlo ^ 2 / (16 * (1 + K.Λχ ^ 2)) * L ^ 2) := by ring
    _ ≤ (D.cG / B) * ‖v 0‖ ^ 2 := by gcongr; exact div_nonneg D.hUM.cG_pos.le hB.le
    _ ≤ ‖v s‖ ^ 2 := h1

/-- **`O(√c.η)` coordinate chord arclength**: for EVERY `c : ChartAt K` with `c.η ≤ etaCanon D`,
every `z ∈ c.ch.region`, `lam ∈ Function.support K.χ`, `θ : ℝ`, and every time `t` in the cap
interval `Ioo a' b'`, the exponential tangent vector `t • launchW c z lam θ` satisfies
`‖t • launchW c z lam θ‖ ≤ C_len * √c.η` with `C_len` depending ONLY on `D` (not on `c, z, lam, θ`).
-/
theorem chord_arclength_le_sqrt_eta (D : MetricTrueFamData K) (hR : D.Rrest + 1 ≤ D.R₁) :
    ∃ C_len > 0, ∃ η_len > 0, η_len ≤ etaCanon D ∧
      ∀ (c : ChartAt K), c.η ≤ η_len →
        ∀ {z : E3}, z ∈ c.ch.region → ∀ {lam θ : ℝ}, lam ∈ Function.support K.χ →
          ∀ {a' b' : ℝ}, a' < 0 → 0 < b' →
            (∀ s ∈ Icc a' b',
              c.rr - c.η ≤ ‖gl c (ambientGeo (c.metric_eq.symm ▸ D.hUM)) z lam θ s‖ ∧
              ‖gl c (ambientGeo (c.metric_eq.symm ▸ D.hUM)) z lam θ s‖ ≤ c.rr + K.l₂ * c.η) →
            ∀ t ∈ Ioo a' b', ‖t • launchW c z lam θ‖ ≤ C_len * √c.η := by
  set B := metricUpperB D
  have hB : 0 < B := metricUpperB_pos D
  have hrlo : 0 < K.rlo := K.rlo_pos
  have hl₂ : 0 < K.l₂ := K.l₂_pos
  set κ0 := min D.κf 1
  have hκ0 : 0 < κ0 := lt_min D.hκf one_pos
  set k := (D.C₁ + 1) / 2
  have hk : 0 < k := by have := D.hC₁; positivity
  set Cf := (1 + K.l₂) * (2 * K.rhi + K.l₂ * K.rlo)
  have hCf : 0 < Cf := by have := K.rlo_pos.trans_le K.rlo_le; positivity
  set cv := (D.cG / B) * (K.rlo ^ 2 / (16 * (1 + K.Λχ ^ 2)))
  have hcv : 0 < cv := by have := D.hUM.cG_pos; positivity
  set α := k * κ0 * cv
  have hα : 0 < α := by positivity
  set C_len := √(8 * k * Cf / α)
  have hClen : 0 < C_len := Real.sqrt_pos.2 (by positivity)
  set η_len := min (etaCanon D) (min (K.rlo / (2 * (1 + K.l₂))) (1 / (k * Cf)))
  have hηlen : 0 < η_len := lt_min (etaCanon_pos D) (lt_min (by positivity) (by positivity))
  refine ⟨C_len, hClen, η_len, hηlen, min_le_left _ _,
    fun c hc z hz lam θ hlam a' b' ha' hb' hbd t ht => ?_⟩
  have hηc : c.η ≤ etaCanon D := hc.trans (min_le_left _ _)
  have hηB : c.η ≤ etaBend D := hηc.trans (min_le_left _ _)
  have hηx : c.η ≤ K.rlo / (2 * (1 + K.l₂)) := hc.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηk : c.η ≤ 1 / (k * Cf) := hc.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hηr2 : c.η ≤ K.rlo / 2 := hηB.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη1a : c.η ≤ (K.rlo - D.τlo) / 2 :=
    hηB.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  set hUMc := c.metric_eq.symm ▸ D.hUM
  set A := ambientGeo hUMc
  set q := gl c A z lam θ
  set v := gv c A z lam θ
  set L := ‖launchW c z lam θ‖
  have hvs_ge : ∀ s, cv * L ^ 2 ≤ ‖v s‖ ^ 2 :=
    fun s => launch_speed_lower_of_data D c hηB hηx hz hlam s
  -- Midpoint convexity of `p(s) := exp(k (‖q s‖² - (c.rr - c.η)²)) - α L² (s - m)²` on `Icc a' b'`
  set f : ℝ → ℝ := fun s => ‖q s‖ ^ 2 - (c.rr - c.η) ^ 2
  set f' : ℝ → ℝ := fun s => 2 * inner ℝ (q s) (v s)
  set f'' : ℝ → ℝ := fun s => 2 * sphereForm c.G (q s) (v s)
  have hf_d : ∀ s, HasDerivAt f (f' s) s := fun s =>
    ((A.hasDerivAt_Y _ _ s).norm_sq).sub_const _
  have hf'_d : ∀ s, HasDerivAt f' (f'' s) s := fun s => by
    have h1 := ((A.hasDerivAt_Y (Ψ c.O c.rr c.d c.η z) (uvec c z lam θ) s).inner ℝ
      (A.hasDerivAt_Yd (Ψ c.O c.rr c.d c.η z) (uvec c z lam θ) s)).const_mul 2
    refine h1.congr_deriv ?_
    have hchr : ShellGlobalChart3D.chrBil c.G (q s) (v s) (v s) =
        chrMap c.G (q s) (v s) (v s) := by
      rw [ShellGlobalChart3D.chrBil_apply, chrMap_apply]
    dsimp only [f'', sphereForm]
    rw [hchr]
    simp only [real_inner_self_eq_norm_sq, inner_neg_right, q, v, gl, gv]
    ring
  set m := (a' + b') / 2
  set p : ℝ → ℝ := fun s => rexp (k * f s) - α * L ^ 2 * (s - m) ^ 2
  set p' : ℝ → ℝ := fun s => k * f' s * rexp (k * f s) - 2 * α * L ^ 2 * (s - m)
  have hp_d : ∀ s, HasDerivAt p (p' s) s := fun s => by
    have h1 : HasDerivAt (fun r => rexp (k * f r)) (k * f' s * rexp (k * f s)) s := by
      refine (((hf_d s).const_mul k).exp).congr_deriv ?_; ring
    have h2 : HasDerivAt (fun r => α * L ^ 2 * (r - m) ^ 2) (2 * α * L ^ 2 * (s - m)) s := by
      refine ((((hasDerivAt_id s).sub_const m).pow 2).const_mul (α * L ^ 2)).congr_deriv ?_
      simp only [id_eq]; ring
    exact h1.sub h2
  have hp'_d : ∀ s, HasDerivAt p'
      (k * (f'' s + k * f' s ^ 2) * rexp (k * f s) - 2 * α * L ^ 2) s := fun s => by
    have h1 : HasDerivAt (fun r => k * f' r) (k * f'' s) s := (hf'_d s).const_mul k
    have h2 : HasDerivAt (fun r => rexp (k * f r)) (k * f' s * rexp (k * f s)) s := by
      refine (((hf_d s).const_mul k).exp).congr_deriv ?_; ring
    have h3 : HasDerivAt (fun r => 2 * α * L ^ 2 * (r - m)) (2 * α * L ^ 2) s := by
      refine (((hasDerivAt_id s).sub_const m).const_mul (2 * α * L ^ 2)).congr_deriv ?_; ring
    refine ((h1.mul h2).sub h3).congr_deriv ?_; ring
  have hf_nn : ∀ s ∈ Icc a' b', 0 ≤ f s := fun s hs => by
    have h1 := (hbd s hs).1
    have h2 : 0 ≤ c.rr - c.η := by linarith [c.mem.rr_mem.1, hηr2, hrlo]
    simp only [f]; nlinarith
  have hf_hi : ∀ s ∈ Icc a' b', f s ≤ Cf * c.η := fun s hs => by
    have h1 := (hbd s hs).2
    have h0 : 0 ≤ ‖q s‖ := norm_nonneg _
    have h2 : 0 ≤ c.rr + K.l₂ * c.η := by have := c.mem.rr_pos; have := c.η_pos; positivity
    have h3 : f s ≤ (c.rr + K.l₂ * c.η) ^ 2 - (c.rr - c.η) ^ 2 := by simp only [f]; nlinarith
    have h4 : (c.rr + K.l₂ * c.η) ^ 2 - (c.rr - c.η) ^ 2 =
        (1 + K.l₂) * (2 * c.rr + (K.l₂ - 1) * c.η) * c.η := by ring
    have h5 : 2 * c.rr + (K.l₂ - 1) * c.η ≤ 2 * K.rhi + K.l₂ * K.rlo := by
      nlinarith [c.mem.rr_mem.2, hηr2, c.η_pos, hl₂]
    rw [h4] at h3
    calc f s ≤ (1 + K.l₂) * (2 * c.rr + (K.l₂ - 1) * c.η) * c.η := h3
      _ ≤ (1 + K.l₂) * (2 * K.rhi + K.l₂ * K.rlo) * c.η := by
          gcongr; exact c.η_pos.le
      _ = Cf * c.η := rfl
  -- Convexity of `p` on `[a', b']` implies `p(m) ≤ (p(a') + p(b')) / 2`
  have hp_conv : ConvexOn ℝ (Icc a' b') p :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a' b')
      (fun s _ => (hp_d s).continuousAt.continuousWithinAt)
      (fun s _ => (hp_d s).hasDerivWithinAt)
      (fun s _ => (hp'_d s).hasDerivWithinAt)
      (fun s hs => by
        have hs' := interior_subset hs
        have hτs : D.τlo ≤ ‖q s‖ := by linarith [(hbd s hs').1, c.mem.rr_mem.1, hη1a, D.hτrlo]
        have hsf : κ0 * ‖v s‖ ^ 2 - D.C₁ * inner ℝ (q s) (v s) ^ 2 ≤
            sphereForm c.G (q s) (v s) := by
          have := sphereForm_ge_all_of_data D hR (q s) hτs (v s); rwa [← c.metric_eq] at this
        have hric : 2 * κ0 * (cv * L ^ 2) ≤ f'' s + k * f' s ^ 2 := by
          have hvs := hvs_ge s
          have hk_ge : D.C₁ / 2 ≤ k := by simp only [k]; linarith
          simp only [f'', f']; nlinarith [sq_nonneg (inner ℝ (q s) (v s))]
        have hexp1 : 1 ≤ rexp (k * f s) := Real.one_le_exp (mul_nonneg hk.le (hf_nn s hs'))
        have hric_nn : 0 ≤ 2 * κ0 * (cv * L ^ 2) := by positivity
        have hkric_nn : 0 ≤ k * (f'' s + k * f' s ^ 2) := mul_nonneg hk.le (hric_nn.trans hric)
        have hprod : 2 * α * L ^ 2 ≤ k * (f'' s + k * f' s ^ 2) * rexp (k * f s) :=
          calc 2 * α * L ^ 2
              = k * (2 * κ0 * (cv * L ^ 2)) * 1 := by simp only [α]; ring
            _ ≤ k * (f'' s + k * f' s ^ 2) * 1 := by gcongr
            _ ≤ k * (f'' s + k * f' s ^ 2) * rexp (k * f s) :=
              mul_le_mul_of_nonneg_left hexp1 hkric_nn
        linarith only [hprod])
  have hmid := hp_conv.2 ⟨le_rfl, (ha'.trans hb').le⟩ ⟨(ha'.trans hb').le, le_rfl⟩
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid_pt : (1 / 2 : ℝ) • a' + (1 / 2 : ℝ) • b' = m := by simp only [m, smul_eq_mul]; ring
  rw [hmid_pt] at hmid
  have hpm_ge : 1 ≤ p m := by
    have hm_mem : m ∈ Icc a' b' := by dsimp only [m]; constructor <;> linarith only [ha', hb']
    simp only [p, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_zero]
    exact Real.one_le_exp (mul_nonneg hk.le (hf_nn m hm_mem))
  have hpa_le : p a' ≤ rexp (k * Cf * c.η) - α * L ^ 2 * ((b' - a') / 2) ^ 2 := by
    have ha_mem : a' ∈ Icc a' b' := ⟨le_rfl, (ha'.trans hb').le⟩
    have hsq : (a' - m) ^ 2 = ((b' - a') / 2) ^ 2 := by simp only [m]; ring
    simp only [p, hsq]
    have hf1 := hf_hi a' ha_mem
    have hex : rexp (k * f a') ≤ rexp (k * Cf * c.η) :=
      Real.exp_le_exp.2 (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hf1 hk.le)
    linarith only [hex]
  have hpb_le : p b' ≤ rexp (k * Cf * c.η) - α * L ^ 2 * ((b' - a') / 2) ^ 2 := by
    have hb_mem : b' ∈ Icc a' b' := ⟨(ha'.trans hb').le, le_rfl⟩
    have hsq : (b' - m) ^ 2 = ((b' - a') / 2) ^ 2 := by simp only [m]; ring
    simp only [p, hsq]
    have hf1 := hf_hi b' hb_mem
    have hex : rexp (k * f b') ≤ rexp (k * Cf * c.η) :=
      Real.exp_le_exp.2 (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hf1 hk.le)
    linarith only [hex]
  have hquad_le : α * L ^ 2 * ((b' - a') / 2) ^ 2 ≤ rexp (k * Cf * c.η) - 1 := by
    simp only [smul_eq_mul] at hmid; linarith only [hmid, hpm_ge, hpa_le, hpb_le]
  have hexp_lin : rexp (k * Cf * c.η) - 1 ≤ 2 * (k * Cf * c.η) := by
    have hu0 : 0 ≤ k * Cf * c.η := by have := c.η_pos; positivity
    have hu1 : k * Cf * c.η ≤ 1 := by
      have h1 := (le_div_iff₀ (mul_pos hk hCf)).1 hηk; linarith only [h1]
    have hab := Real.abs_exp_sub_one_le (by rw [abs_of_nonneg hu0]; exact hu1)
    rw [abs_of_nonneg (sub_nonneg.2 (Real.one_le_exp hu0)), abs_of_nonneg hu0] at hab
    exact hab
  have ht_le : |t| ≤ b' - a' :=
    abs_le.2 ⟨by linarith only [ht.1, hb'], by linarith only [ht.2, ha']⟩
  have hnorm_sq : ‖t • launchW c z lam θ‖ ^ 2 ≤ (C_len * √c.η) ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, Real.sq_sqrt c.η_pos.le,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 8 * k * Cf / α)]
    have ht2 : |t| ^ 2 ≤ 4 * ((b' - a') / 2) ^ 2 := by nlinarith only [ht_le, abs_nonneg t]
    have h1 : |t| ^ 2 * L ^ 2 ≤ 4 * (L ^ 2 * ((b' - a') / 2) ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_right ht2 (sq_nonneg L); linarith only [hmul]
    have h2 : L ^ 2 * ((b' - a') / 2) ^ 2 ≤ 2 * (k * Cf * c.η) / α := by
      rw [le_div_iff₀ hα]; linarith only [hquad_le, hexp_lin]
    calc |t| ^ 2 * L ^ 2 ≤ 4 * (2 * (k * Cf * c.η) / α) := by linarith only [h1, h2]
      _ = 8 * k * Cf / α * c.η := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hnorm_sq

end TrueFamUnique

/-! ## Section 7: Uniform `expMap` / `launchPsi` Package & Exact Global Kernel Identity -/

section GlobalKernel

open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D (IsGeodesicFamily expMap expG)
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D (christoffel
  christoffel_spec solveLM_spec isCoercive_of_lower)
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D (metricDeriv koszulLin
  koszulLin_apply koszulCLM_metricDeriv)
open MathlibExt.Analysis.Scattering.ChartLaunchPsi3D (launchP launchPsi launchPsi_spec
  contDiffOn_expMap_three contDiffOn_expG_three)
open MathlibExt.Analysis.Scattering.ChartLaunchPsiParam3D (slice exists_paramSetting)
open MathlibExt.Analysis.Scattering.ChartLaunchPsiCap3D (CapParam capMetric capParam capU capK
  isOpen_capU contDiff_capMetric capMetric_pos isCompact_capK capK_subset capParam_mem
  slice_capMetric)
open MathlibExt.Analysis.Scattering.LaunchKernelCoV3D (launchVol nearDom launchPt curvePt
  launchCoord launchDens flipS launchKernel integral_launch6_eq_kernel map_launchCoord_eq
  cylS cylL cylθ cylInv)
open MathlibExt.Analysis.Scattering.LaunchSphereCoV3D (lv)
open MathlibExt.Analysis.Scattering.KernelToBox3D (diagLin diagLin_apply)
open MathlibExt.Analysis.Scattering.CapToEuclid3D (inner_chrMap isUnit_det_gmat_at)
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (symPair toSym6)
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D (kernelTensorVec)

/-- **Christoffel identification**: for any smooth coercive symmetric metric `g`,
`christoffel g (metricDeriv g) x v = -chrMap g x v v`. -/
theorem christoffel_eq_neg_chrMap {g : Form3D} (hg : ThinCapDefs3D.SmoothMetric g) (x v : E3) :
    christoffel g (metricDeriv g) x v = -chrMap g x v v := by
  have hco := hg.coercive x
  obtain ⟨c0, hc0, hcg⟩ := hco
  have hpos : ∀ a : E3, a ≠ 0 → 0 < g x a a := fun a ha =>
    lt_of_lt_of_le (by have := norm_pos_iff.2 ha; positivity) (hcg a)
  have hdet : IsUnit (PolarCapScatChart3D.gmat g x).det := isUnit_det_gmat_at hpos
  have hdiff : Differentiable ℝ g := hg.smooth.differentiable (by norm_num)
  have hspec1 : ∀ w, g x (christoffel g (metricDeriv g) x v) w = -koszulLin g x v w := fun w => by
    rw [christoffel, koszulCLM_metricDeriv,
      solveLM_spec (isCoercive_of_lower hc0 (fun a => by simpa [sq, mul_assoc] using hcg a))
        (-koszulLin g x v) w]
    rfl
  have hspec2 : ∀ w, g x (chrMap g x v v) w = koszulLin g x v w := fun w => by
    rw [inner_chrMap hdiff hg.symm hdet v v w]
    simp only [koszulLin, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, smul_eq_mul]
    ring
  have hzero : ∀ w, g x (christoffel g (metricDeriv g) x v + chrMap g x v v) w = 0 := fun w => by
    rw [map_add, add_apply, hspec1 w, hspec2 w, neg_add_cancel]
  set d := christoffel g (metricDeriv g) x v + chrMap g x v v
  have hd0 : d = 0 := by
    by_contra hne
    have h1 := hpos d hne
    rw [hzero d] at h1
    exact lt_irrefl _ h1
  exact eq_neg_of_add_eq_zero_left hd0

/-- Uniform `expMap` / `launchPsi` package over ALL admissible charts `c : ChartAt K` with
`c.η ≤ η₁`, including the `‖fderiv (expG)‖ ≤ 1/2` Jacobian bound on `ball 0 ε₁`. -/
structure CapExpPkg (K : ChartClass) where
  η₁ : ℝ
  φ : CapParam → E3 × E3 → ℝ → E3 × E3
  ε : ℝ
  ε₁ : ℝ
  ρψ : ℝ
  M₂ : ℝ
  M₃ : ℝ
  hη₁ : 0 < η₁
  hη₁_le : η₁ ≤ famEta K
  hε₁ : 0 < ε₁
  hε₁_le : ε₁ ≤ ε / 2
  hρψ : 0 < ρψ
  hM₂ : 0 ≤ M₂
  hM₃ : 0 ≤ M₃
  hFam : ∀ c : ChartAt K, c.η ≤ η₁ →
    ∃ C S, IsGeodesicFamily (pullMetric c.O c.rr c.d c.η c.G) univ C S (1 / 2) 2
      (φ (capParam c.O c.rr c.d c.η)) (launchP 1 ε)
  hsm : ∀ c : ChartAt K, c.η ≤ η₁ → ∀ x w : E3, ‖x‖ ≤ 2 → ‖w‖ ≤ ε₁ →
    ‖fderiv ℝ (expG (pullMetric c.O c.rr c.d c.η c.G) (φ (capParam c.O c.rr c.d c.η)))
      (x, w)‖ ≤ 1 / 2
  hdiag : ∀ c : ChartAt K, c.η ≤ η₁ → ∀ x : E3, ‖x‖ < 2 →
    launchPsi (pullMetric c.O c.rr c.d c.η c.G) (φ (capParam c.O c.rr c.d c.η)) ε₁ (x, x) = 0 ∧
    (∀ v : E3, fderiv ℝ (launchPsi (pullMetric c.O c.rr c.d c.η c.G)
      (φ (capParam c.O c.rr c.d c.η)) ε₁) (x, x) ((0 : E3), v) = v) ∧
    (∀ k : E3, fderiv ℝ (launchPsi (pullMetric c.O c.rr c.d c.η c.G)
      (φ (capParam c.O c.rr c.d c.η)) ε₁) (x, x) (k, k) = 0) ∧
    (∀ k v : E3, fderiv ℝ (fderiv ℝ (launchPsi (pullMetric c.O c.rr c.d c.η c.G)
      (φ (capParam c.O c.rr c.d c.η)) ε₁)) (x, x) (k, k) ((0 : E3), v) = 0)
  hball : ∀ c : ChartAt K, c.η ≤ η₁ → ∀ x y : E3, ‖x‖ ≤ 1 → ‖y - x‖ ≤ ρψ →
    ContDiffAt ℝ 3 (launchPsi (pullMetric c.O c.rr c.d c.η c.G)
      (φ (capParam c.O c.rr c.d c.η)) ε₁) (x, y) ∧
    ‖iteratedFDeriv ℝ 2 (launchPsi (pullMetric c.O c.rr c.d c.η c.G)
      (φ (capParam c.O c.rr c.d c.η)) ε₁) (x, y)‖ ≤ M₂ ∧
    ‖iteratedFDeriv ℝ 3 (launchPsi (pullMetric c.O c.rr c.d c.η c.G)
      (φ (capParam c.O c.rr c.d c.η)) ε₁) (x, y)‖ ≤ M₃ ∧
    ‖launchPsi (pullMetric c.O c.rr c.d c.η c.G)
      (φ (capParam c.O c.rr c.d c.η)) ε₁ (x, y)‖ < ε₁ ∧
    expMap (pullMetric c.O c.rr c.d c.η c.G) (φ (capParam c.O c.rr c.d c.η))
      (x, launchPsi (pullMetric c.O c.rr c.d c.η c.G)
        (φ (capParam c.O c.rr c.d c.η)) ε₁ (x, y)) = y
  hinv : ∀ c : ChartAt K, c.η ≤ η₁ → ∀ x w : E3, ‖x‖ ≤ 2 → ‖w‖ < ε₁ →
    (φ (capParam c.O c.rr c.d c.η) (x, w) 1).1 =
      expMap (pullMetric c.O c.rr c.d c.η c.G) (φ (capParam c.O c.rr c.d c.η)) (x, w) ∧
    launchPsi (pullMetric c.O c.rr c.d c.η c.G) (φ (capParam c.O c.rr c.d c.η)) ε₁
      (x, expMap (pullMetric c.O c.rr c.d c.η c.G) (φ (capParam c.O c.rr c.d c.η)) (x, w)) = w

/-- Existence of `CapExpPkg K` for every `ChartClass K`. -/
theorem exists_capExpPkg (K : ChartClass) : Nonempty (CapExpPkg K) := by
  set η₁ := min (famEta K) ((1 + K.dlo) * K.rlo / 2)
  have hη₁ : 0 < η₁ :=
    lt_min (famEta_pos K.d_ceiling) (by have := K.rlo_pos; have := K.dlo_pos; positivity)
  have hη₁_lt : η₁ < (1 + K.dlo) * K.rlo := by
    have hpos : 0 < (1 + K.dlo) * K.rlo := by have := K.rlo_pos; have := K.dlo_pos; positivity
    linarith [min_le_right (famEta K) ((1 + K.dlo) * K.rlo / 2)]
  have hco : ∀ l ∈ capU, ∀ x, IsCoercive (capMetric K.G (l, x)) :=
    fun l hl x => ChartLaunchPsi3D.isCoercive_of_pos fun a ha =>
      capMetric_pos (fun z => K.G_metric.coercive z) hl x ha
  obtain ⟨δ, ε, φ, hs⟩ := exists_paramSetting isOpen_capU
    (contDiff_capMetric K.G_smooth).contDiffOn hco
    (isCompact_capK K.rlo K.rhi K.dlo K.dhi η₁)
    (capK_subset K.rlo_pos K.dlo_pos.le hη₁_lt) zero_le_one
  obtain ⟨ε₁, hε₁, hε₁_le, hsm⟩ := hs.exists_small
  obtain ⟨ρψ, M₂, M₃, hρψ, hM₂, hM₃, hU'⟩ := hs.exists_uniform hε₁ hε₁_le hsm
  have hmemK : ∀ c : ChartAt K, c.η ≤ η₁ →
      capParam c.O c.rr c.d c.η ∈ capK K.rlo K.rhi K.dlo K.dhi η₁ := fun c hc =>
    capParam_mem c.O c.mem.rr_mem c.mem.d_mem ⟨c.η_pos.le, hc⟩
  refine ⟨{
    η₁ := η₁
    φ := φ
    ε := ε
    ε₁ := ε₁
    ρψ := ρψ
    M₂ := M₂
    M₃ := M₃
    hη₁ := hη₁
    hη₁_le := min_le_left _ _
    hε₁ := hε₁
    hε₁_le := hε₁_le
    hρψ := hρψ
    hM₂ := hM₂
    hM₃ := hM₃
    hFam := fun c hc => by
      have hl := hmemK c hc
      obtain ⟨C, S, hpsi⟩ := hs.psiSetting hε₁ hε₁_le hsm (Metric.self_subset_cthickening _ hl)
      refine ⟨C, S, ?_⟩
      have hfam := hpsi.fam
      rwa [slice_capMetric, ← c.metric_eq] at hfam
    hsm := fun c hc x w hx hw => by
      have hl := hmemK c hc
      have h := hsm _ (Metric.self_subset_cthickening _ hl) x w (by linarith) hw
      rwa [slice_capMetric, ← c.metric_eq] at h
    hdiag := fun c hc x hx => by
      have hl := hmemK c hc
      obtain ⟨C, S, hpsi⟩ := hs.psiSetting hε₁ hε₁_le hsm (Metric.self_subset_cthickening _ hl)
      have h1 := hpsi.psi_diag (by linarith : ‖x‖ ≤ 1 + 1)
      have h2 := hpsi.fderiv_psi_diag_snd (by linarith : ‖x‖ < 1 + 1)
      have h3 := hpsi.fderiv_psi_diag_diag (by linarith : ‖x‖ < 1 + 1)
      have h4 := hpsi.fderiv2_psi_diag (by linarith : ‖x‖ < 1 + 1)
      rw [slice_capMetric, ← c.metric_eq] at h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    hball := fun c hc x y hx hy => by
      have hl := hmemK c hc
      obtain ⟨a1, a2, a3, a4⟩ := hU' _ hl x y hx hy
      have hsp := launchPsi_spec (g := slice (capMetric K.G) (capParam c.O c.rr c.d c.η))
        (φ := φ (capParam c.O c.rr c.d c.η)) (p := (x, y)) a4
      rw [slice_capMetric, ← c.metric_eq] at a1 a2 a3 hsp
      exact ⟨a1, a2, a3, hsp.1, hsp.2⟩
    hinv := fun c hc x w hx hw => by
      have hl := hmemK c hc
      obtain ⟨C, S, hpsi⟩ := hs.psiSetting hε₁ hε₁_le hsm (Metric.self_subset_cthickening _ hl)
      have h1 := hpsi.fam.flow_one (hpsi.mem_P (x := x) (w := w) (by linarith) hw.le)
      have h2 := hpsi.psi_exp (x := x) (by linarith) hw
      rw [slice_capMetric, ← c.metric_eq] at h1 h2
      exact ⟨h1, h2⟩ }⟩

variable {K : ChartClass}

/-- Shorthand for the chart exponential map `w ↦ exp_z w` from `CapExpPkg`, cut off to `0`
outside the open ball `ball 0 pkg.ε₁` so it is globally Borel measurable. -/
def expAt (pkg : CapExpPkg K) (c : ChartAt K) (z w : E3) : E3 :=
  letI := Classical.propDecidable
  if w ∈ Metric.ball (0 : E3) pkg.ε₁ then
    expMap (pullMetric c.O c.rr c.d c.η c.G) (pkg.φ (capParam c.O c.rr c.d c.η)) (z, w)
  else 0

lemma expAt_eq_expMap (pkg : CapExpPkg K) (c : ChartAt K) (z : E3) {w : E3}
    (hw : w ∈ Metric.ball (0 : E3) pkg.ε₁) :
    expAt pkg c z w =
      expMap (pullMetric c.O c.rr c.d c.η c.G) (pkg.φ (capParam c.O c.rr c.d c.η)) (z, w) := by
  simp [expAt, hw]

private lemma contDiffOn_pullMetric_four (c : ChartAt K) :
    ContDiffOn ℝ 4 (pullMetric c.O c.rr c.d c.η c.G) univ := by
  have h1 : ContDiff ℝ 4 (fun x : E3 => capMetric c.G (capParam c.O c.rr c.d c.η, x)) :=
    (contDiff_capMetric (c.metric_eq.symm ▸ K.G_smooth)).comp
      (contDiff_const (c := capParam c.O c.rr c.d c.η) |>.prodMk contDiff_id)
  have h2 : (fun x => capMetric c.G (capParam c.O c.rr c.d c.η, x)) =
      pullMetric c.O c.rr c.d c.η c.G := slice_capMetric c.G c.O c.rr c.d c.η
  rw [h2] at h1; exact h1.contDiffOn

lemma measurable_expAt (pkg : CapExpPkg K) (c : ChartAt K) (hη : c.η ≤ pkg.η₁)
    {z : E3} (hz : ‖z‖ ≤ 1) : Measurable (expAt pkg c z) := by
  obtain ⟨C, S, hF⟩ := pkg.hFam c hη
  have hG4 : ContDiffOn ℝ 4 (pullMetric c.O c.rr c.d c.η c.G) univ :=
    contDiffOn_pullMetric_four c
  have hcont : ContinuousOn (fun w => expMap (pullMetric c.O c.rr c.d c.η c.G)
      (pkg.φ (capParam c.O c.rr c.d c.η)) (z, w)) (Metric.ball (0 : E3) pkg.ε₁) := by
    intro w hw
    have hw_lt : ‖w‖ < pkg.ε₁ := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hP : (z, w) ∈ launchP 1 pkg.ε := ⟨by linarith, by linarith [pkg.hε₁_le, pkg.hε₁]⟩
    have hcd := (contDiffOn_expMap_three hF hG4).contDiffAt
      ((ChartLaunchPsi3D.isOpen_launchP 1 pkg.ε).mem_nhds hP)
    exact (hcd.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  classical
  exact ContinuousOn.measurable_piecewise hcont continuous_const.continuousOn measurableSet_ball

/-- Measurable inverse exponential map `ψ_z(y)` cut off outside `ball z pkg.ρψ`. -/
def psiAt (pkg : CapExpPkg K) (c : ChartAt K) (z y : E3) : E3 :=
  letI := Classical.propDecidable
  if y ∈ Metric.ball z pkg.ρψ then
    launchPsi (pullMetric c.O c.rr c.d c.η c.G) (pkg.φ (capParam c.O c.rr c.d c.η)) pkg.ε₁ (z, y)
  else 0

lemma measurable_psiAt (pkg : CapExpPkg K) (c : ChartAt K) (hη : c.η ≤ pkg.η₁)
    {z : E3} (hz : ‖z‖ ≤ 1) : Measurable (psiAt pkg c z) := by
  have hcont : ContinuousOn (fun y => launchPsi (pullMetric c.O c.rr c.d c.η c.G)
      (pkg.φ (capParam c.O c.rr c.d c.η)) pkg.ε₁ (z, y)) (Metric.ball z pkg.ρψ) := by
    intro y hy
    have hcd := (pkg.hball c hη z y hz (by simpa [Metric.mem_ball, dist_eq_norm] using hy.le)).1
    exact ((hcd.continuousAt).comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  classical
  exact ContinuousOn.measurable_piecewise hcont continuous_const.continuousOn measurableSet_ball

/-- On `ball 0 pkg.ε₁`, `w ↦ expAt pkg c z w` is differentiable with nowhere-vanishing Jacobian
(in fact `‖(fderiv (expAt) w) v‖ ≥ (1/2) ‖v‖` for every `v`). -/
lemma expAt_diff_and_det (pkg : CapExpPkg K) (c : ChartAt K) (hη : c.η ≤ pkg.η₁)
    {z : E3} (hz : ‖z‖ ≤ 1) {w : E3} (hw : w ∈ Metric.ball (0 : E3) pkg.ε₁) :
    DifferentiableAt ℝ (expAt pkg c z) w ∧
      (∀ v : E3, (1 / 2 : ℝ) * ‖v‖ ≤ ‖fderiv ℝ (expAt pkg c z) w v‖) ∧
      (fderiv ℝ (expAt pkg c z) w).det ≠ 0 := by
  obtain ⟨C, S, hF⟩ := pkg.hFam c hη
  have hG4 : ContDiffOn ℝ 4 (pullMetric c.O c.rr c.d c.η c.G) univ :=
    contDiffOn_pullMetric_four c
  have hw_lt : ‖w‖ < pkg.ε₁ := by simpa [Metric.mem_ball, dist_zero_right] using hw
  have hP : (z, w) ∈ launchP 1 pkg.ε := ⟨by linarith, by linarith [pkg.hε₁_le, pkg.hε₁]⟩
  have hcdG : ContDiffAt ℝ 3
      (expG (pullMetric c.O c.rr c.d c.η c.G) (pkg.φ (capParam c.O c.rr c.d c.η))) (z, w) :=
    (contDiffOn_expG_three hF hG4).contDiffAt
      ((ChartLaunchPsi3D.isOpen_launchP 1 pkg.ε).mem_nhds hP)
  have hdG : HasFDerivAt (fun u => expG (pullMetric c.O c.rr c.d c.η c.G)
      (pkg.φ (capParam c.O c.rr c.d c.η)) (z, u))
      ((fderiv ℝ (expG (pullMetric c.O c.rr c.d c.η c.G)
        (pkg.φ (capParam c.O c.rr c.d c.η))) (z, w)).comp (ContinuousLinearMap.inr ℝ E3 E3)) w :=
    (hcdG.differentiableAt (by norm_num)).hasFDerivAt.comp w
      ((hasFDerivAt_const z w).prodMk (hasFDerivAt_id w))
  have hdE : HasFDerivAt (expAt pkg c z)
      (ContinuousLinearMap.id ℝ E3 +
        (fderiv ℝ (expG (pullMetric c.O c.rr c.d c.η c.G)
          (pkg.φ (capParam c.O c.rr c.d c.η))) (z, w)).comp
          (ContinuousLinearMap.inr ℝ E3 E3)) w := by
    have hev : expAt pkg c z =ᶠ[𝓝 w] fun u => (z + u) +
        expG (pullMetric c.O c.rr c.d c.η c.G) (pkg.φ (capParam c.O c.rr c.d c.η)) (z, u) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hw] with u hu
      exact expAt_eq_expMap pkg c z hu
    have hlin : HasFDerivAt (fun u : E3 => z + u) (ContinuousLinearMap.id ℝ E3) w :=
      ((hasFDerivAt_const z w).add (hasFDerivAt_id w)).congr_fderiv (zero_add _)
    exact (hlin.add hdG).congr_of_eventuallyEq hev
  have hsm := pkg.hsm c hη z w (by linarith) hw_lt.le
  have hlow : ∀ v : E3, (1 / 2 : ℝ) * ‖v‖ ≤ ‖fderiv ℝ (expAt pkg c z) w v‖ := by
    intro v
    rw [hdE.fderiv, add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    have hGv : ‖fderiv ℝ (expG (pullMetric c.O c.rr c.d c.η c.G)
        (pkg.φ (capParam c.O c.rr c.d c.η))) (z, w) ((0 : E3), v)‖ ≤ (1 / 2) * ‖v‖ := by
      calc _ ≤ ‖fderiv ℝ (expG (pullMetric c.O c.rr c.d c.η c.G)
            (pkg.φ (capParam c.O c.rr c.d c.η))) (z, w)‖ * ‖((0 : E3), v)‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ (1 / 2) * ‖v‖ := by
          have hn : ‖((0 : E3), v)‖ = ‖v‖ := by simp [Prod.norm_def]
          rw [hn]; gcongr
    have htri := norm_sub_norm_le v (-(fderiv ℝ (expG (pullMetric c.O c.rr c.d c.η c.G)
      (pkg.φ (capParam c.O c.rr c.d c.η))) (z, w) ((0 : E3), v)))
    rw [sub_neg_eq_add, norm_neg] at htri
    linarith
  have hinj : Function.Injective (fderiv ℝ (expAt pkg c z) w) := by
    intro u v huv
    have h0 := hlow (u - v)
    rw [map_sub, huv, sub_self, norm_zero] at h0
    have : ‖u - v‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  have hdet : (fderiv ℝ (expAt pkg c z) w).det ≠ 0 := by
    have hbij : Function.Bijective ((fderiv ℝ (expAt pkg c z) w) : E3 →ₗ[ℝ] E3) :=
      ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
    exact ((LinearMap.isUnit_iff_isUnit_det _).1
      ((Module.End.isUnit_iff _).2 hbij)).ne_zero
  exact ⟨hdE.differentiableAt, hlow, hdet⟩

/-- Nonlinear remainder bound `‖expG (z, w)‖ ≤ (1 / 2) * ‖w‖` on `‖w‖ ≤ pkg.ε₁`. -/
private lemma norm_expG_le (pkg : CapExpPkg K) (c : ChartAt K) (hη : c.η ≤ pkg.η₁)
    {z : E3} (hz : ‖z‖ ≤ 1) {w : E3} (hw : ‖w‖ ≤ pkg.ε₁) :
    ‖expG (pullMetric c.O c.rr c.d c.η c.G) (pkg.φ (capParam c.O c.rr c.d c.η)) (z, w)‖ ≤
      (1 / 2 : ℝ) * ‖w‖ := by
  obtain ⟨C, S, hF⟩ := pkg.hFam c hη
  have hG4 : ContDiffOn ℝ 4 (pullMetric c.O c.rr c.d c.η c.G) univ :=
    contDiffOn_pullMetric_four c
  have hG0 : expG (pullMetric c.O c.rr c.d c.η c.G) (pkg.φ (capParam c.O c.rr c.d c.η)) (z, 0) =
      0 := by
    have hP0 : (z, (0 : E3)) ∈ launchP 1 pkg.ε :=
      ⟨by linarith, by simpa using (by linarith [pkg.hε₁, pkg.hε₁_le] : (0 : ℝ) < pkg.ε)⟩
    have h1 := hF.flow_one hP0
    have h2 := hF.flow_zero hP0 (hF.Icc_subset ⟨zero_le_one, le_rfl⟩)
    have h3 : expMap (pullMetric c.O c.rr c.d c.η c.G) (pkg.φ (capParam c.O c.rr c.d c.η)) (z, 0) =
        z := by rw [← h1, h2]
    unfold expMap at h3; simpa using h3
  have hlip := (convex_closedBall (0 : E3) pkg.ε₁).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun u => expG (pullMetric c.O c.rr c.d c.η c.G)
      (pkg.φ (capParam c.O c.rr c.d c.η)) (z, u))
    (f' := fun u => (fderiv ℝ (expG (pullMetric c.O c.rr c.d c.η c.G)
      (pkg.φ (capParam c.O c.rr c.d c.η))) (z, u)).comp (ContinuousLinearMap.inr ℝ E3 E3))
    (C := 1 / 2)
    (fun u hu => by
      have hu' : ‖u‖ ≤ pkg.ε₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
      have hP : (z, u) ∈ launchP 1 pkg.ε := ⟨by linarith, by linarith [pkg.hε₁_le, pkg.hε₁]⟩
      have hcd := (contDiffOn_expG_three hF hG4).contDiffAt
        ((ChartLaunchPsi3D.isOpen_launchP 1 pkg.ε).mem_nhds hP)
      exact ((hcd.differentiableAt (by norm_num)).hasFDerivAt.comp u
        ((hasFDerivAt_const z u).prodMk (hasFDerivAt_id u))).hasFDerivWithinAt)
    (fun u hu => by
      have hu' : ‖u‖ ≤ pkg.ε₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
      have hsm := pkg.hsm c hη z u (by linarith) hu'
      calc ‖fderiv ℝ (expG (pullMetric c.O c.rr c.d c.η c.G)
            (pkg.φ (capParam c.O c.rr c.d c.η))) (z, u) ((0 : E3), v)‖
          ≤ ‖fderiv ℝ (expG (pullMetric c.O c.rr c.d c.η c.G)
              (pkg.φ (capParam c.O c.rr c.d c.η))) (z, u)‖ * ‖((0 : E3), v)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (1 / 2) * ‖v‖ := by
          have hn : ‖((0 : E3), v)‖ = ‖v‖ := by simp [Prod.norm_def]
          rw [hn]; gcongr)
    (Metric.mem_closedBall_self pkg.hε₁.le)
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hw)
  rw [hG0, sub_zero, sub_zero] at hlip
  exact hlip

/-- **Distance distortion of `expAt`**: for `‖z‖ ≤ 1` and `‖w‖ < pkg.ε₁`,
`‖expAt pkg c z w - z‖ ≤ (3 / 2) * ‖w‖`. -/
lemma norm_expAt_sub_le (pkg : CapExpPkg K) (c : ChartAt K) (hη : c.η ≤ pkg.η₁)
    {z : E3} (hz : ‖z‖ ≤ 1) {w : E3} (hw : ‖w‖ < pkg.ε₁) :
    ‖expAt pkg c z w - z‖ ≤ (3 / 2 : ℝ) * ‖w‖ := by
  have hG := norm_expG_le pkg c hη hz hw.le
  have hw_ball : w ∈ Metric.ball (0 : E3) pkg.ε₁ := by
    simpa [Metric.mem_ball, dist_zero_right] using hw
  have heq : expAt pkg c z w - z = w +
      expG (pullMetric c.O c.rr c.d c.η c.G) (pkg.φ (capParam c.O c.rr c.d c.η)) (z, w) := by
    rw [expAt_eq_expMap pkg c z hw_ball]; simp only [expMap]; abel
  rw [heq]
  calc ‖w + expG (pullMetric c.O c.rr c.d c.η c.G) (pkg.φ (capParam c.O c.rr c.d c.η)) (z, w)‖
      ≤ ‖w‖ + ‖expG (pullMetric c.O c.rr c.d c.η c.G) (pkg.φ (capParam c.O c.rr c.d c.η)) (z, w)‖ :=
        norm_add_le _ _
    _ ≤ ‖w‖ + (1 / 2) * ‖w‖ := by linarith
    _ = (3 / 2) * ‖w‖ := by ring

/-- Safe radius `ε₂ := min pkg.ε₁ (pkg.ρψ / 2)` so `expAt (ball 0 ε₂) ⊆ ball z pkg.ρψ`, making
`psiAt` an exact left inverse of `expAt` on ALL of `ball 0 ε₂`! -/
def safeExpRad (pkg : CapExpPkg K) : ℝ := min pkg.ε₁ (pkg.ρψ / 2)

lemma safeExpRad_pos (pkg : CapExpPkg K) : 0 < safeExpRad pkg :=
  lt_min pkg.hε₁ (half_pos pkg.hρψ)

lemma psiAt_expAt (pkg : CapExpPkg K) (c : ChartAt K) (hη : c.η ≤ pkg.η₁)
    {z : E3} (hz : ‖z‖ ≤ 1) {w : E3} (hw : w ∈ Metric.ball (0 : E3) (safeExpRad pkg)) :
    psiAt pkg c z (expAt pkg c z w) = w := by
  have hw1 : ‖w‖ < pkg.ε₁ := (by simpa [Metric.mem_ball, dist_zero_right] using hw :
    ‖w‖ < safeExpRad pkg).trans_le (min_le_left _ _)
  have hw2 : ‖w‖ < pkg.ρψ / 2 := (by simpa [Metric.mem_ball, dist_zero_right] using hw :
    ‖w‖ < safeExpRad pkg).trans_le (min_le_right _ _)
  have hdist : expAt pkg c z w ∈ Metric.ball z pkg.ρψ := by
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖expAt pkg c z w - z‖ ≤ (3 / 2) * ‖w‖ := norm_expAt_sub_le pkg c hη hz hw1
      _ < (3 / 2) * (pkg.ρψ / 2) := by gcongr
      _ < pkg.ρψ := by linarith [pkg.hρψ]
  have hw_ball : w ∈ Metric.ball (0 : E3) pkg.ε₁ := by
    simpa [Metric.mem_ball, dist_zero_right] using hw1
  simp only [psiAt, hdist, ↓reduceIte]
  rw [expAt_eq_expMap pkg c z hw_ball]
  exact (pkg.hinv c hη z w (by linarith) hw1).2

/-- **Canonical geodesic equals `expMap`**: whenever `c.η ≤ min (etaCanon D) pkg.η₁`, `‖z‖ ≤ 1`,
and `‖t • launchW c z lam θ‖ < pkg.ε₁`, the canonical geodesic `canonicalGeo` satisfies
`canonicalGeo D c z lam θ t = expAt pkg c z (t • launchW c z lam θ)`. -/
theorem canonicalGeo_eq_expMap (D : MetricTrueFamData K) (pkg : CapExpPkg K) (c : ChartAt K)
    (hη : c.η ≤ min (etaCanon D) pkg.η₁)
    {z : E3} (hz1 : ‖z‖ ≤ 1) {lam θ t : ℝ} (hw : ‖t • launchW c z lam θ‖ < pkg.ε₁) :
    canonicalGeo D c z lam θ t = expAt pkg c z (t • launchW c z lam θ) := by
  have hη1 : c.η ≤ pkg.η₁ := hη.trans (min_le_right _ _)
  obtain ⟨C, S, hF⟩ := pkg.hFam c hη1
  set g := pullMetric c.O c.rr c.d c.η c.G
  have hg_sm : ThinCapDefs3D.SmoothMetric g :=
    { smooth := PolarCapScatChart3D.contDiff_pullMetric c.mem.metric.smooth
      symm := fun w a b => by
        simp only [g, PolarCapScatChart3D.pullMetric_apply]
        exact c.mem.metric.symm _ _ _
      coercive := fun w => ChartLaunchPsi3D.isCoercive_of_pos fun a ha =>
        PolarCapScatChart3D.pullMetric_pos c.s₀_pos c.mem.metric.coercive w a ha }
  set A := ambientGeo (c.metric_eq.symm ▸ D.hUM)
  set W := launchW c z lam θ
  have hP : (z, t • W) ∈ launchP 1 pkg.ε :=
    ⟨by linarith, hw.trans_le (pkg.hε₁_le.trans (by linarith [pkg.hε₁, pkg.hε₁_le]))⟩
  set q₂ : ℝ → E3 := fun s => (pkg.φ (capParam c.O c.rr c.d c.η) (z, t • W) s).1
  set v₂ : ℝ → E3 := fun s => (pkg.φ (capParam c.O c.rr c.d c.η) (z, t • W) s).2
  set Y₁ : ℝ → E3 := fun s => gl c A z lam θ (s * t)
  set V₁ : ℝ → E3 := fun s => t • gv c A z lam θ (s * t)
  set Y₂ : ℝ → E3 := fun s => Ψ c.O c.rr c.d c.η (q₂ s)
  set V₂ : ℝ → E3 := fun s => fderiv ℝ (Ψ c.O c.rr c.d c.η) (q₂ s) (v₂ s)
  have hq₂d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt q₂ (v₂ s) s := fun s hs => by
    have h := hF.deriv (z, t • W) hP s (hF.Icc_subset hs)
    exact (hasFDerivAt_fst.comp_hasDerivAt s h).congr_deriv rfl
  have hv₂d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt v₂ (-chrMap g (q₂ s) (v₂ s) (v₂ s)) s :=
    fun s hs => by
      have h := hF.deriv (z, t • W) hP s (hF.Icc_subset hs)
      exact (hasFDerivAt_snd.comp_hasDerivAt s h).congr_deriv
        (christoffel_eq_neg_chrMap hg_sm (q₂ s) (v₂ s))
  have hY₁d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt Y₁ (V₁ s) s := fun s _ => by
    have hl : HasDerivAt (fun r => r * t) t s := by simpa using (hasDerivAt_id s).mul_const t
    exact (A.hasDerivAt_Y (Ψ c.O c.rr c.d c.η z) (uvec c z lam θ) (s * t)).scomp s hl
  have hV₁d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt V₁ (-chrMap c.G (Y₁ s) (V₁ s) (V₁ s)) s :=
    fun s _ => by
      have hl : HasDerivAt (fun r => r * t) t s := by simpa using (hasDerivAt_id s).mul_const t
      have h := ((A.hasDerivAt_Yd (Ψ c.O c.rr c.d c.η z) (uvec c z lam θ) (s * t)).scomp
        s hl).const_smul t
      refine h.congr_deriv ?_
      simp only [V₁, Y₁, gl, gv, map_smul, smul_apply, smul_neg, smul_smul]
  have hY₂d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt Y₂ (V₂ s) s := fun s hs => by
    have hΨ := ((contDiff_Ψ (O := c.O) (r := c.rr) (d := c.d) (η := c.η) (n := 1)).differentiable
      one_ne_zero (q₂ s)).hasFDerivAt
    exact hΨ.comp_hasDerivAt s (hq₂d s hs)
  have hV₂d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt V₂ (-chrMap c.G (Y₂ s) (V₂ s) (V₂ s)) s :=
    fun s hs => by
      have hDΨ := ((((contDiff_Ψ (O := c.O) (r := c.rr) (d := c.d) (η := c.η)
        (n := 2)).fderiv_right (m := 1) (by norm_num)).differentiable
        one_ne_zero (q₂ s)).hasFDerivAt).comp_hasDerivAt s (hq₂d s hs)
      refine (hDΨ.clm_apply (hv₂d s hs)).congr_deriv ?_
      have hlaw := law_chart (O := c.O) (r := c.rr) (d := c.d) (η := c.η) c.s₀_pos c.mem.metric
        (q₂ s) (v₂ s) (v₂ s)
      simp only [Function.comp_apply, map_neg, g, Y₂, V₂]
      rw [hlaw]
      abel
  have h0Y : Y₁ 0 = Y₂ 0 := by
    simp only [Y₁, Y₂, q₂, zero_mul, gl, A.Y_zero, hF.init (z, t • W) hP]
  have h0V : V₁ 0 = V₂ 0 := by
    simp only [V₁, V₂, q₂, v₂, zero_mul, gv, A.Yd_zero, hF.init (z, t • W) hP,
      uvec, map_smul, W]
  have heq := geodesic_ode_unique_Icc_right c.mem.metric
    (fun s hs => (hY₁d s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hV₁d s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hY₂d s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hV₂d s hs).continuousAt.continuousWithinAt)
    (fun s hs => hY₁d s (Ico_subset_Icc_self hs))
    (fun s hs => hV₁d s (Ico_subset_Icc_self hs))
    (fun s hs => hY₂d s (Ico_subset_Icc_self hs))
    (fun s hs => hV₂d s (Ico_subset_Icc_self hs)) h0Y h0V 1 ⟨zero_le_one, le_rfl⟩
  have h1 := heq.1
  simp only [Y₁, Y₂, one_mul] at h1
  have hw_ball : t • W ∈ Metric.ball (0 : E3) pkg.ε₁ := by
    simpa [Metric.mem_ball, dist_zero_right] using hw
  have hq1 : q₂ 1 = expAt pkg c z (t • W) := by
    rw [expAt_eq_expMap pkg c z hw_ball]
    exact (pkg.hinv c hη1 z (t • W) (by linarith) hw).1
  classical
  dsimp only [canonicalGeo]
  rw [h1, hq1, ite_eq_left_iff.2 (fun h => absurd (Ψ_mem_capH c.s₀_pos _) h),
    (isInvPair_cap (O := c.O) c.s₀_pos).left]

/-- Coordinate velocity `symPair` in real 6-vector form:
`symPair a i = ((kernelTensorVec (a 0) (a 1) (a 2) i : ℝ) : ℂ)`. -/
lemma symPair_apply_eq_kernelTensorVec (a : E3) (i : Fin 6) :
    symPair a i = ((kernelTensorVec (a 0) (a 1) (a 2) i : ℝ) : ℂ) := by
  fin_cases i <;>
    simp [symPair, toSym6, kernelTensorVec, ScatTensorDefs3D.symIdx, ScatTensorDefs3D.symCoef, sq]

/-- Arrival frame velocity along the exponential ray `w = s • D(z) lv(λ, θ)` evaluated at `y`:
`(D_w expAt(z, w) (D(z) lv(λ, θ)))_i / scale(y)_i`. -/
def expArrivalVel (pkg : CapExpPkg K) (c : ChartAt K) (z : E3) (q : ℝ × ℝ × ℝ) : E3 :=
  let W := diagLin (scale c.rr c.d c.η z) (lv q.2.1 q.1)
  let y := expAt pkg c z (q.2.2 • W)
  WithLp.toLp 2 fun i => (fderiv ℝ (expAt pkg c z) (q.2.2 • W) W) i / scale c.rr c.d c.η y i

/-- Real `(i, j)` launch amplitude of `launchOp (wtPsi K c F)` for `q = (θ, λ, s)`. -/
def launchAmp (pkg : CapExpPkg K) (c : ChartAt K) (F : ℝ) (z : E3) (i j : Fin 6)
    (q : ℝ × ℝ × ℝ) : ℝ :=
  let W := diagLin (scale c.rr c.d c.η z) (lv q.2.1 q.1)
  let y := expAt pkg c z (q.2.2 • W)
  let v := expArrivalVel pkg c z q
  c.ch.region.indicator (fun _ => (1 : ℝ)) y *
    wtPsi K c F z q.2.1 q.1 *
    rexp (F / c.ch.x y - F / c.ch.x z) *
    kernelTensorVec q.2.1 (Real.cos q.1) (Real.sin q.1) i *
    kernelTensorVec (v 0) (v 1) (v 2) j

/-- **Explicit global `6 × 6` true normal kernel `kernelTrue`**: the two-sheet `LaunchKernelCoV3D`
kernel of `launchAmp` on `c.ch.region`, cut off to `0` outside `c.ch.region`. -/
def kernelTrue (pkg : CapExpPkg K) (c : ChartAt K) (F : ℝ) (z y : E3) (i j : Fin 6) : ℝ :=
  c.ch.region.indicator (fun _ => (1 : ℝ)) y *
    launchKernel (scale c.rr c.d c.η z) (expAt pkg c z) (psiAt pkg c z)
      (launchAmp pkg c F z i j) y

/-- Positive-sheet + negative-sheet absolute kernel for integrability / Schur control. -/
def kernelTrueAbs (pkg : CapExpPkg K) (c : ChartAt K) (F : ℝ) (z y : E3) (i j : Fin 6) : ℝ :=
  c.ch.region.indicator (fun _ => (1 : ℝ)) y *
    launchDens (scale c.rr c.d c.η z) (expAt pkg c z) (psiAt pkg c z) y *
    (|launchAmp pkg c F z i j (launchCoord (scale c.rr c.d c.η z) (psiAt pkg c z) y)| +
      |launchAmp pkg c F z i j
        (flipS (launchCoord (scale c.rr c.d c.η z) (fun y' => -psiAt pkg c z y') y))|)

/-- Height threshold where BOTH `cap_diam_small (pkg.ρψ / 6)` AND `chord_arclength < safeExpRad pkg`
AND `wtPsi_eq_uncut` hold simultaneously for every `c : ChartAt K`! -/
def etaKernel (D : MetricTrueFamData K) (hR : D.Rrest + 1 ≤ D.R₁) (pkg : CapExpPkg K) : ℝ :=
  let C_len := (chord_arclength_le_sqrt_eta D hR).choose
  let η_len := (chord_arclength_le_sqrt_eta D hR).choose_spec.2.choose
  min (min (etaZeta D) (min (etaCanon D) pkg.η₁))
    (min (min (etaDiam K (min 1 (pkg.ρψ / 6))) η_len)
      ((safeExpRad pkg / (2 * C_len)) ^ 2))

lemma etaKernel_pos (D : MetricTrueFamData K) (hR : D.Rrest + 1 ≤ D.R₁) (pkg : CapExpPkg K) :
    0 < etaKernel D hR pkg := by
  unfold etaKernel
  have h1 := etaZeta_pos D
  have h2 := etaCanon_pos D
  have h3 := pkg.hη₁
  have hρ6 : 0 < min (1 : ℝ) (pkg.ρψ / 6) := lt_min one_pos (div_pos pkg.hρψ (by norm_num))
  have h4 : 0 < etaDiam K (min 1 (pkg.ρψ / 6)) := etaDiam_pos hρ6
  have h5 : 0 < (chord_arclength_le_sqrt_eta D hR).choose_spec.2.choose :=
    (chord_arclength_le_sqrt_eta D hR).choose_spec.2.choose_spec.1
  have h6 : 0 < (chord_arclength_le_sqrt_eta D hR).choose :=
    (chord_arclength_le_sqrt_eta D hR).choose_spec.1
  have h7 : 0 < safeExpRad pkg := safeExpRad_pos pkg
  have h8 : 0 < (safeExpRad pkg / (2 * (chord_arclength_le_sqrt_eta D hR).choose)) ^ 2 :=
    sq_pos_of_pos (div_pos h7 (mul_pos two_pos h6))
  exact lt_min (lt_min h1 (lt_min h2 h3)) (lt_min (lt_min h4 h5) h8)

/-- Every point `z ∈ c.ch.region` satisfies `‖z‖ ≤ 1` once `c.η ≤ etaKernel D hR pkg`. -/
lemma region_norm_le_one (D : MetricTrueFamData K) (hR : D.Rrest + 1 ≤ D.R₁) (pkg : CapExpPkg K)
    {c : ChartAt K} (hη : c.η ≤ etaKernel D hR pkg) {z : E3} (hz : z ∈ c.ch.region) :
    ‖z‖ ≤ 1 := by
  have hρ : 0 < min 1 (pkg.ρψ / 6) := lt_min one_pos (by have := pkg.hρψ; positivity)
  have hηd : c.η ≤ etaDiam K (min 1 (pkg.ρψ / 6)) :=
    hη.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hhalf := norm_le_half_of_etaDiam hρ hηd hz
  have hle1 : min 1 (pkg.ρψ / 6) / 2 ≤ 1 := by linarith [min_le_left (1 : ℝ) (pkg.ρψ / 6)]
  exact hhalf.trans hle1

/-- `diagLin (scale z) (lv lam θ) = launchW c z lam θ`. -/
lemma diagLin_scale_lv (c : ChartAt K) (z : E3) (lam θ : ℝ) :
    diagLin (scale c.rr c.d c.η z) (lv lam θ) = launchW c z lam θ := by
  ext i
  simp only [diagLin_apply, launchW, frame, lv]
  fin_cases i <;> simp [Fin.sum_univ_three, PolarCapScatChart3D.e_apply, mul_comm]

/-- `launchAmp` is globally Borel measurable in `q = (θ, λ, s)`. -/
lemma measurable_launchAmp (pkg : CapExpPkg K) (c : ChartAt K) (hη : c.η ≤ pkg.η₁) (F : ℝ)
    {z : E3} (hz1 : ‖z‖ ≤ 1) (i j : Fin 6) : Measurable (launchAmp pkg c F z i j) := by
  set d := scale c.rr c.d c.η z
  set e := expAt pkg c z
  have he_m : Measurable e := measurable_expAt pkg c hη hz1
  have hW : Measurable fun q : ℝ × ℝ × ℝ => diagLin d (lv q.2.1 q.1) :=
    ((LaunchKernelCoV3D.continuous_diagLin d).comp
      (LaunchSphereCoV3D.continuous_lv.comp (continuous_snd.fst.prodMk continuous_fst))).measurable
  have hsw : Measurable fun q : ℝ × ℝ × ℝ => q.2.2 • diagLin d (lv q.2.1 q.1) :=
    measurable_snd.snd.smul hW
  have hy : Measurable fun q : ℝ × ℝ × ℝ => e (q.2.2 • diagLin d (lv q.2.1 q.1)) :=
    he_m.comp hsw
  have hreg_open : IsOpen c.ch.region :=
    (isOpen_lt continuous_const (PolarCapScatChart3D.contDiff_xc (n := 0)).continuous).inter
      (isOpen_lt (contDiff_Ψ (n := 0)).continuous.norm continuous_const)
  have h1 : Measurable fun q : ℝ × ℝ × ℝ =>
      c.ch.region.indicator (fun _ => (1 : ℝ)) (e (q.2.2 • diagLin d (lv q.2.1 q.1))) :=
    (measurable_const.indicator hreg_open.measurableSet).comp hy
  have hwt : Measurable fun q : ℝ × ℝ × ℝ => wtPsi K c F z q.2.1 q.1 := by
    unfold wtPsi psiCutWeight KernelToBox3D.ownBendWeightCut KernelToBox3D.ownBendWeight
      KernelToBox3D.launchMoment ownBendAt bendForm
    have hθ : Measurable fun q : ℝ × ℝ × ℝ => q.1 := measurable_fst
    have hl : Measurable fun q : ℝ × ℝ × ℝ => q.2.1 := measurable_snd.fst
    have hκ : Measurable fun q : ℝ × ℝ × ℝ => ownBendAt c z q.1 := by
      unfold ownBendAt bendForm; fun_prop
    have hmom : Measurable fun κ : ℝ =>
        KernelToBox3D.launchMoment F (chiScaleRadius F) (chiScale F) κ := by
      unfold KernelToBox3D.launchMoment
      have hsm : StronglyMeasurable fun p : ℝ × ℝ =>
          chiScale F p.2 ^ 2 * rexp (F * p.2 ^ 2 / (2 * p.1)) := by
        have hχc : Continuous (chiScale F) := ScatCutKernelFourier3D.continuous_chiScale F
        exact (((hχc.comp continuous_snd).measurable.pow_const 2).mul
          (Real.continuous_exp.measurable.comp
            ((measurable_const.mul (measurable_snd.pow_const 2)).div
              (measurable_const.mul measurable_fst)))).stronglyMeasurable
      rcases le_total (-chiScaleRadius F) (chiScaleRadius F) with hle | hle
      · have hfn : (fun κ : ℝ => ∫ lam in (-chiScaleRadius F)..(chiScaleRadius F),
            chiScale F lam ^ 2 * rexp (F * lam ^ 2 / (2 * κ))) =
            fun κ : ℝ => ∫ lam in Ioc (-chiScaleRadius F) (chiScaleRadius F),
              chiScale F lam ^ 2 * rexp (F * lam ^ 2 / (2 * κ)) := funext fun _ =>
          intervalIntegral.integral_of_le hle
        rw [hfn]
        exact (hsm.integral_prod_right'
          (ν := volume.restrict (Ioc (-chiScaleRadius F) (chiScaleRadius F)))).measurable
      · have hfn : (fun κ : ℝ => ∫ lam in (-chiScaleRadius F)..(chiScaleRadius F),
            chiScale F lam ^ 2 * rexp (F * lam ^ 2 / (2 * κ))) =
            fun κ : ℝ => -(∫ lam in Ioc (chiScaleRadius F) (-chiScaleRadius F),
              chiScale F lam ^ 2 * rexp (F * lam ^ 2 / (2 * κ))) := funext fun _ =>
          intervalIntegral.integral_of_ge hle
        rw [hfn]
        exact (hsm.integral_prod_right'
          (ν := volume.restrict (Ioc (chiScaleRadius F) (-chiScaleRadius F)))).measurable.neg
    have hψc : Measurable (psiCut cutEps) := (contDiff_psiCut cutEps_pos).continuous.measurable
    have hζc : Measurable zetaCut := (contDiff_psiCut (by norm_num)).continuous.measurable
    refine (((((hmom.comp hκ).div (measurable_const.mul hκ)).mul
      (Real.continuous_exp.measurable.comp
        ((measurable_const.mul (hl.pow_const 2)).div (measurable_const.mul hκ)))).mul
      (hζc.comp ((measurable_const.mul (hl.pow_const 2)).div (measurable_const.mul hκ)))).mul
      ((hψc.comp hl).pow_const 2))
  have hexp : Measurable fun q : ℝ × ℝ × ℝ =>
      rexp (F / c.ch.x (e (q.2.2 • diagLin d (lv q.2.1 q.1))) - F / c.ch.x z) := by
    have hx : Continuous (xc c.rr c.d c.η) := (PolarCapScatChart3D.contDiff_xc (n := 0)).continuous
    exact Real.continuous_exp.measurable.comp
      ((measurable_const.div (hx.measurable.comp hy)).sub measurable_const)
  have hktv : ∀ k : Fin 6, Continuous fun v : ℝ × ℝ × ℝ => kernelTensorVec v.1 v.2.1 v.2.2 k := by
    intro k
    fin_cases k <;>
      (dsimp only [kernelTensorVec, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
       fun_prop)
  have hp : Measurable fun q : ℝ × ℝ × ℝ => kernelTensorVec q.2.1 (Real.cos q.1) (Real.sin q.1) i :=
    (hktv i).measurable.comp (measurable_snd.fst.prodMk
      ((Real.continuous_cos.measurable.comp measurable_fst).prodMk
        (Real.continuous_sin.measurable.comp measurable_fst)))
  have hv_m : Measurable (expArrivalVel pkg c z) := by
    have hfd : Measurable fun q : ℝ × ℝ × ℝ =>
        fderiv ℝ e (q.2.2 • diagLin d (lv q.2.1 q.1)) (diagLin d (lv q.2.1 q.1)) := by
      have h1' : Measurable fun q : ℝ × ℝ × ℝ => fderiv ℝ e (q.2.2 • diagLin d (lv q.2.1 q.1)) :=
        (measurable_fderiv ℝ e).comp hsw
      exact (continuous_fst.clm_apply continuous_snd).measurable.comp (h1'.prodMk hW)
    have hsc : ∀ k : Fin 3, Continuous fun y : E3 => scale c.rr c.d c.η y k := fun k => by
      unfold scale; split_ifs
      · exact ((PolarCapScatChart3D.contDiff_xc (n := 0)).continuous.pow 2).div
          ((PolarCapScatChart3D.contDiff_ρc (n := 0)).continuous)
          fun y => (ρc_pos c.s₀_pos y).ne'
      · exact (PolarCapScatChart3D.contDiff_xc (n := 0)).continuous
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.2 fun k =>
        ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable.comp hfd).div
          ((hsc k).measurable.comp hy))
  have hq : Measurable fun q : ℝ × ℝ × ℝ =>
      kernelTensorVec (expArrivalVel pkg c z q 0) (expArrivalVel pkg c z q 1)
        (expArrivalVel pkg c z q 2) j :=
    (hktv j).measurable.comp
      (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable.comp hv_m).prodMk
        (((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.measurable.comp hv_m).prodMk
          ((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.measurable.comp hv_m)))
  exact (((h1.mul hwt).mul hexp).mul hp).mul hq

/-- Every `y ∈ c.ch.region` lies in `expAt pkg c z '' ball 0 (safeExpRad pkg)`. -/
lemma region_subset_image_expAt (pkg : CapExpPkg K) (c : ChartAt K)
    (hη_pkg : c.η ≤ pkg.η₁) (hη_diam : c.η ≤ etaDiam K (min 1 (pkg.ρψ / 6)))
    {z : E3} (hz : z ∈ c.ch.region) :
    c.ch.region ⊆ expAt pkg c z '' Metric.ball (0 : E3) (safeExpRad pkg) := by
  have hρ6_pos : 0 < min (1 : ℝ) (pkg.ρψ / 6) := lt_min one_pos (by have := pkg.hρψ; positivity)
  have hz1 : ‖z‖ ≤ 1 := (norm_le_half_of_etaDiam hρ6_pos hη_diam hz).trans
    (by linarith [min_le_left (1 : ℝ) (pkg.ρψ / 6)])
  intro y hy
  have hdist : ‖y - z‖ ≤ pkg.ρψ / 6 :=
    (cap_diam_small hρ6_pos hη_diam hz hy).trans (min_le_right _ _)
  have hball := pkg.hball c hη_pkg z y hz1 (by linarith [pkg.hρψ])
  have hy_mem : y ∈ Metric.ball z pkg.ρψ := by
    rw [Metric.mem_ball, dist_eq_norm]; linarith [pkg.hρψ]
  set w := launchPsi (pullMetric c.O c.rr c.d c.η c.G)
    (pkg.φ (capParam c.O c.rr c.d c.η)) pkg.ε₁ (z, y)
  have hw_lt : ‖w‖ < pkg.ε₁ := hball.2.2.2.1
  have hw_ball : w ∈ Metric.ball (0 : E3) pkg.ε₁ := by
    simpa [Metric.mem_ball, dist_zero_right] using hw_lt
  have hew : expAt pkg c z w = y := by rw [expAt_eq_expMap pkg c z hw_ball]; exact hball.2.2.2.2
  have hG := norm_expG_le pkg c hη_pkg hz1 hw_lt.le
  have hlow_dist : (1 / 2 : ℝ) * ‖w‖ ≤ ‖y - z‖ := by
    have heq : y - z = w + expG (pullMetric c.O c.rr c.d c.η c.G)
        (pkg.φ (capParam c.O c.rr c.d c.η)) (z, w) := by
      rw [← hew, expAt_eq_expMap pkg c z hw_ball]; simp only [expMap]; abel
    rw [heq]
    have htri := norm_sub_norm_le w (-(expG (pullMetric c.O c.rr c.d c.η c.G)
      (pkg.φ (capParam c.O c.rr c.d c.η)) (z, w)))
    rw [sub_neg_eq_add, norm_neg] at htri
    linarith
  refine ⟨psiAt pkg c z y, ?_, by simp only [psiAt, hy_mem, ↓reduceIte]; exact hew⟩
  rw [Metric.mem_ball, dist_zero_right]
  simp only [psiAt, hy_mem, ↓reduceIte]
  exact lt_min hw_lt (by linarith [hlow_dist, hdist, pkg.hρψ])

/-- On the interior arc `Ioo a' b'`, the frame velocity `fam.vel z l θ t` equals the exponential-ray
arrival velocity `expArrivalVel pkg c z (θ, l, t)`. -/
private lemma famVel_eq_expArrivalVel (D : MetricTrueFamData K) (pkg : CapExpPkg K) (c : ChartAt K)
    (hη_can : c.η ≤ etaCanon D) (hη_pkg : c.η ≤ pkg.η₁)
    {fam : CurveFamily c.ch} {z : E3} (hz1 : ‖z‖ ≤ 1) {l θ a' b' t : ℝ} (ht : t ∈ Ioo a' b')
    (hreg : ∀ s ∈ Ioo a' b', fam.γ z l θ s ∈ c.ch.region)
    (hcan : ∀ s ∈ Ioo a' b', fam.γ z l θ s = canonicalGeo D c z l θ s)
    (hsmall : ∀ s ∈ Ioo a' b', ‖s • launchW c z l θ‖ < pkg.ε₁) :
    fam.vel z l θ t = expArrivalVel pkg c z (θ, l, t) := by
  set W := launchW c z l θ
  have hev : fam.γ z l θ =ᶠ[𝓝 t] fun s => expAt pkg c z (s • W) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    rw [hcan s hs]
    exact canonicalGeo_eq_expMap D pkg c (le_min hη_can hη_pkg) hz1 (hsmall s hs)
  have ht_ball : t • W ∈ Metric.ball (0 : E3) pkg.ε₁ := by
    simpa [Metric.mem_ball, dist_zero_right] using hsmall t ht
  have hd_lhs : HasDerivAt (fam.γ z l θ)
      (∑ k, fam.vel z l θ t k • frame c.rr c.d c.η (fam.γ z l θ t) k) t :=
    fam.hasDerivAt_γ z l θ t
  have hd_rhs : HasDerivAt (fun s => expAt pkg c z (s • W))
      (fderiv ℝ (expAt pkg c z) (t • W) W) t := by
    have hdiff := (expAt_diff_and_det pkg c hη_pkg hz1 ht_ball).1.hasFDerivAt
    have hray : HasDerivAt (fun s : ℝ => s • W) W t := by
      simpa using (hasDerivAt_id t).smul_const W
    exact hdiff.comp_hasDerivAt t hray
  have hderiv_eq : ∑ k, fam.vel z l θ t k • frame c.rr c.d c.η (fam.γ z l θ t) k =
      fderiv ℝ (expAt pkg c z) (t • W) W :=
    (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
  have hγt : fam.γ z l θ t = expAt pkg c z (t • W) := by
    rw [hcan t ht]
    exact canonicalGeo_eq_expMap D pkg c (le_min hη_can hη_pkg) hz1 (hsmall t ht)
  have hsc_ne : ∀ k : Fin 3, scale c.rr c.d c.η (fam.γ z l θ t) k ≠ 0 := fun k => by
    have hx := (hreg t ht).1
    unfold scale; split_ifs
    · exact div_ne_zero (pow_ne_zero 2 hx.ne') (ρc_pos c.s₀_pos _).ne'
    · exact hx.ne'
  ext k
  have hk := congrArg (fun v : E3 => v k) hderiv_eq
  have hlhs_k : (∑ j, fam.vel z l θ t j • frame c.rr c.d c.η (fam.γ z l θ t) j) k =
      fam.vel z l θ t k * scale c.rr c.d c.η (fam.γ z l θ t) k := by
    simp only [frame, smul_smul, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PolarCapScatChart3D.e_apply]
    fin_cases k <;> simp
  rw [hlhs_k] at hk
  dsimp only [W] at hγt hk
  simp only [expArrivalVel, diagLin_scale_lv, ← hγt]
  exact eq_div_of_mul_eq (hsc_ne k) hk

/-- Both two-sheet pullbacks of `launchAmp` vanish outside `c.ch.region`. -/
private lemma launchAmp_zero_outside (pkg : CapExpPkg K) (c : ChartAt K) (hη_pkg : c.η ≤ pkg.η₁)
    (F : ℝ) {z : E3} (hz : z ∈ c.ch.region) (hz1 : ‖z‖ ≤ 1) (a b : Fin 6)
    {y : E3} (hy_im : y ∈ expAt pkg c z '' Metric.ball (0 : E3) (safeExpRad pkg))
    (hy_not : y ∉ c.ch.region) :
    launchDens (scale c.rr c.d c.η z) (expAt pkg c z) (psiAt pkg c z) y *
        |launchAmp pkg c F z a b (launchCoord (scale c.rr c.d c.η z) (psiAt pkg c z) y)| = 0 ∧
      launchDens (scale c.rr c.d c.η z) (expAt pkg c z) (psiAt pkg c z) y *
        |launchAmp pkg c F z a b
          (flipS (launchCoord (scale c.rr c.d c.η z) (fun y' => -psiAt pkg c z y') y))| = 0 := by
  set d := scale c.rr c.d c.η z
  set e := expAt pkg c z
  set ψz := psiAt pkg c z
  have hsc_ne : ∀ k : Fin 3, d k ≠ 0 := fun k => by
    dsimp only [d]; unfold scale; split_ifs
    · exact div_ne_zero (pow_ne_zero 2 hz.1.ne') (ρc_pos c.s₀_pos _).ne'
    · exact hz.1.ne'
  obtain ⟨w, hw, rfl⟩ := hy_im
  have hψw : ψz (e w) = w := psiAt_expAt pkg c hη_pkg hz1 hw
  by_cases hc : cylS (diagLin (LaunchKernelCoV3D.dinv d) w) = 0
  · have hd0 : launchDens d e ψz (e w) = 0 := by simp [launchDens, hψw, hc]
    simp [hd0]
  · have hcyl_inv : ∀ v : E3, cylS v ≠ 0 → launchPt (cylInv v) = v := fun v hv => by
      have hs0 : 0 < cylS v := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hv)
      ext k
      fin_cases k
      · simp [launchPt, cylInv, cylL, LaunchKernelCoV3D.lv_apply, mul_div_cancel₀ _ hs0.ne']
      · change cylS v * lv (cylL v) (Complex.arg (⟨v 1, v 2⟩ : ℂ)) 1 = v 1
        rw [(LaunchKernelCoV3D.lv_apply _ _).2.1]
        have hcos := Complex.cos_arg (x := (⟨v 1, v 2⟩ : ℂ)) (by
          intro h0
          have h1 : v 1 = 0 := congrArg Complex.re h0
          have h2 : v 2 = 0 := congrArg Complex.im h0
          exact hv (by simp [cylS, h1, h2]))
        have hcn : ‖(⟨v 1, v 2⟩ : ℂ)‖ = cylS v := by
          rw [Complex.norm_def, Complex.normSq_apply]; simp [cylS, sq]
        rw [hcos, hcn, mul_div_cancel₀ _ hs0.ne']
      · change cylS v * lv (cylL v) (Complex.arg (⟨v 1, v 2⟩ : ℂ)) 2 = v 2
        rw [(LaunchKernelCoV3D.lv_apply _ _).2.2]
        have hsin := Complex.sin_arg (x := (⟨v 1, v 2⟩ : ℂ))
        have hcn : ‖(⟨v 1, v 2⟩ : ℂ)‖ = cylS v := by
          rw [Complex.norm_def, Complex.normSq_apply]; simp [cylS, sq]
        rw [hsin, hcn, mul_div_cancel₀ _ hs0.ne']
    have hpt_pos : diagLin d (launchPt (launchCoord d ψz (e w))) = w := by
      simp only [launchCoord, hψw, hcyl_inv _ hc, LaunchKernelCoV3D.diagLin_diagLin_dinv hsc_ne]
    have hpt_neg : (flipS (launchCoord d (fun y' => -ψz y') (e w))).2.2 •
        diagLin d (lv (flipS (launchCoord d (fun y' => -ψz y') (e w))).2.1
          (flipS (launchCoord d (fun y' => -ψz y') (e w))).1) = w := by
      have hcm : cylS (diagLin (LaunchKernelCoV3D.dinv d) (-w)) ≠ 0 := by
        simpa [map_neg, LaunchKernelCoV3D.cylS_neg] using hc
      have h1 : (flipS (launchCoord d (fun y' => -ψz y') (e w))).2.2 •
          diagLin d (lv (flipS (launchCoord d (fun y' => -ψz y') (e w))).2.1
            (flipS (launchCoord d (fun y' => -ψz y') (e w))).1) =
          -diagLin d (launchPt (launchCoord d (fun y' => -ψz y') (e w))) := by
        simp only [flipS, neg_smul, ← map_smul, map_neg]; rfl
      rw [h1]
      simp only [launchCoord, hψw]
      rw [hcyl_inv _ hcm, LaunchKernelCoV3D.diagLin_diagLin_dinv hsc_ne, neg_neg]
    have ha1 : launchAmp pkg c F z a b (launchCoord d ψz (e w)) = 0 := by
      unfold launchAmp
      have heq : (launchCoord d ψz (e w)).2.2 •
          diagLin d (lv (launchCoord d ψz (e w)).2.1 (launchCoord d ψz (e w)).1) = w := by
        rw [← map_smul]; exact hpt_pos
      dsimp only [d, e] at heq hy_not ⊢
      simp [heq, Set.indicator_of_notMem hy_not]
    have ha2 : launchAmp pkg c F z a b (flipS (launchCoord d (fun y' => -ψz y') (e w))) = 0 := by
      unfold launchAmp
      dsimp only [d, e] at hpt_neg hy_not ⊢
      simp [hpt_neg, Set.indicator_of_notMem hy_not]
    simp [ha1, ha2]

/-- Two-sheet integrability of `launchAmp • u` on `launchVol.restrict (nearDom d ρ₂)`
from `habs`. -/
private lemma launchAmp_sheets_integrable (pkg : CapExpPkg K) (c : ChartAt K)
    (hη_pkg : c.η ≤ pkg.η₁) (F : ℝ) {u : E3 → Sym6} (hu : StronglyMeasurable u)
    {z : E3} (hz : z ∈ c.ch.region) (hz1 : ‖z‖ ≤ 1)
    (habs : ∀ i j : Fin 6,
      IntegrableOn (fun y => kernelTrueAbs pkg c F z y i j * ‖u y j‖) c.ch.region)
    (a b : Fin 6) :
    Integrable (fun q => launchAmp pkg c F z a b q • u (curvePt (scale c.rr c.d c.η z)
        (expAt pkg c z) q) b)
      (launchVol.restrict (nearDom (scale c.rr c.d c.η z) (safeExpRad pkg))) ∧
    Integrable (fun q => launchAmp pkg c F z a b (flipS q) •
        u (expAt pkg c z (-diagLin (scale c.rr c.d c.η z) (launchPt q))) b)
      (launchVol.restrict (nearDom (scale c.rr c.d c.η z) (safeExpRad pkg))) := by
  set d := scale c.rr c.d c.η z
  set e := expAt pkg c z
  set ψz := psiAt pkg c z
  set ρ₂ := safeExpRad pkg
  have hρ₂_le : ρ₂ ≤ pkg.ε₁ := min_le_left _ _
  have hsc_ne : ∀ k : Fin 3, d k ≠ 0 := fun k => by
    dsimp only [d]; unfold scale; split_ifs
    · exact div_ne_zero (pow_ne_zero 2 hz.1.ne') (ρc_pos c.s₀_pos _).ne'
    · exact hz.1.ne'
  have he_diff : ∀ w ∈ Metric.ball (0 : E3) ρ₂, DifferentiableAt ℝ e w := fun w hw =>
    (expAt_diff_and_det pkg c hη_pkg hz1 (Metric.ball_subset_ball hρ₂_le hw)).1
  have he_det : ∀ w ∈ Metric.ball (0 : E3) ρ₂, (fderiv ℝ e w).det ≠ 0 := fun w hw =>
    (expAt_diff_and_det pkg c hη_pkg hz1 (Metric.ball_subset_ball hρ₂_le hw)).2.2
  have hinv_e : ∀ w ∈ Metric.ball (0 : E3) ρ₂, ψz (e w) = w := fun w hw =>
    psiAt_expAt pkg c hη_pkg hz1 hw
  have hψ_meas : Measurable ψz := measurable_psiAt pkg c hη_pkg hz1
  have hu_j : StronglyMeasurable fun y : E3 => u y b :=
    (EuclideanSpace.proj (𝕜 := ℂ) b).continuous.comp_stronglyMeasurable hu
  have hA_meas : Measurable (launchAmp pkg c F z a b) := measurable_launchAmp pkg c hη_pkg F hz1 a b
  have hdom : IntegrableOn (fun y => kernelTrueAbs pkg c F z y a b * ‖u y b‖)
      (e '' Metric.ball (0 : E3) ρ₂) := by
    have hreg_open : IsOpen c.ch.region :=
      (isOpen_lt continuous_const (PolarCapScatChart3D.contDiff_xc (n := 0)).continuous).inter
        (isOpen_lt (contDiff_Ψ (n := 0)).continuous.norm continuous_const)
    have heq_int : IntegrableOn (fun y => kernelTrueAbs pkg c F z y a b * ‖u y b‖) univ := by
      rw [integrableOn_univ]
      exact ((habs a b).integrable_indicator hreg_open.measurableSet).congr
        (Filter.Eventually.of_forall fun y => by
          by_cases hy : y ∈ c.ch.region
          · simp [Set.indicator_of_mem hy]
          · simp [Set.indicator_of_notMem hy, kernelTrueAbs])
    exact heq_int.mono_set (subset_univ _)
  constructor
  · have hΦ : StronglyMeasurable fun p : (ℝ × ℝ × ℝ) × E3 =>
        launchAmp pkg c F z a b p.1 • u p.2 b :=
      (hA_meas.comp measurable_fst).stronglyMeasurable.smul (hu_j.comp_measurable measurable_snd)
    have hmap := map_launchCoord_eq hsc_ne he_diff he_det hinv_e hψ_meas
    have hT : Measurable fun y => (launchCoord d ψz y, y) :=
      (LaunchKernelCoV3D.measurable_launchCoord d hψ_meas).prodMk measurable_id
    have hint_y : IntegrableOn
        (fun y => launchDens d e ψz y • (launchAmp pkg c F z a b (launchCoord d ψz y) • u y b))
        (e '' Metric.ball (0 : E3) ρ₂) := by
      refine hdom.mono' ?_ ?_
      · exact (((LaunchKernelCoV3D.measurable_launchDens d e hψ_meas).stronglyMeasurable).smul
          ((hA_meas.comp
            (LaunchKernelCoV3D.measurable_launchCoord d hψ_meas)).stronglyMeasurable.smul
            hu_j)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem (LaunchKernelCoV3D.measurableSet_image_ball he_diff hinv_e)]
          with y hy_im
        by_cases hy : y ∈ c.ch.region
        · rw [norm_smul, norm_smul,
            Real.norm_of_nonneg (LaunchKernelCoV3D.launchDens_nonneg d e ψz y), Real.norm_eq_abs]
          simp only [kernelTrueAbs, Set.indicator_of_mem hy, one_mul]
          have hd_nn := LaunchKernelCoV3D.launchDens_nonneg d e ψz y
          have h2_nn := abs_nonneg (launchAmp pkg c F z a b
            (flipS (launchCoord d (fun y' => -ψz y') y)))
          have hu_nn := norm_nonneg (u y b)
          calc launchDens d e ψz y * (|launchAmp pkg c F z a b (launchCoord d ψz y)| * ‖u y b‖)
              ≤ launchDens d e ψz y * ((|launchAmp pkg c F z a b (launchCoord d ψz y)| +
                  |launchAmp pkg c F z a b (flipS (launchCoord d (fun y' => -ψz y') y))|) *
                  ‖u y b‖) := by gcongr; linarith
            _ = _ := by ring
        · rw [norm_smul, norm_smul,
            Real.norm_of_nonneg (LaunchKernelCoV3D.launchDens_nonneg d e ψz y), Real.norm_eq_abs,
            ← mul_assoc, (launchAmp_zero_outside pkg c hη_pkg F hz hz1 a b hy_im hy).1, zero_mul]
          simp [kernelTrueAbs, Set.indicator_of_notMem hy]
    have hmap_int : Integrable (fun p : (ℝ × ℝ × ℝ) × E3 => launchAmp pkg c F z a b p.1 • u p.2 b)
        (Measure.map (fun y => (launchCoord d ψz y, y))
          ((volume.restrict (e '' Metric.ball (0 : E3) ρ₂)).withDensity
            fun y => ENNReal.ofReal (launchDens d e ψz y))) := by
      rw [integrable_map_measure hΦ.aestronglyMeasurable hT.aemeasurable]
      change Integrable _ ((volume.restrict (e '' Metric.ball (0 : E3) ρ₂)).withDensity
        (ENNReal.ofReal ∘ launchDens d e ψz))
      rw [integrable_withDensity_iff_integrable_smul'
          (ENNReal.measurable_ofReal.comp (LaunchKernelCoV3D.measurable_launchDens d e hψ_meas))
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      exact hint_y.congr (Filter.Eventually.of_forall fun y => by
        simp only [Function.comp_apply,
          ENNReal.toReal_ofReal (LaunchKernelCoV3D.launchDens_nonneg d e ψz y)])
    rw [hmap, integrable_map_measure hΦ.aestronglyMeasurable
      (aemeasurable_id'.prodMk (LaunchKernelCoV3D.aemeasurable_curvePt he_diff))] at hmap_int
    exact hmap_int
  · obtain ⟨he', hJ', hinv', himg, hdens⟩ :=
      LaunchKernelCoV3D.negSheet_data (d := d) he_diff he_det hinv_e
    have hΦ : StronglyMeasurable fun p : (ℝ × ℝ × ℝ) × E3 =>
        launchAmp pkg c F z a b (flipS p.1) • u p.2 b :=
      ((hA_meas.comp LaunchKernelCoV3D.measurable_flipS).comp
        measurable_fst).stronglyMeasurable.smul (hu_j.comp_measurable measurable_snd)
    have hmap := map_launchCoord_eq hsc_ne he' hJ' hinv' hψ_meas.neg
    have hT : Measurable fun y => (launchCoord d (-ψz) y, y) :=
      (LaunchKernelCoV3D.measurable_launchCoord d hψ_meas.neg).prodMk measurable_id
    have hint_y : IntegrableOn
        (fun y => launchDens d (fun x => e (-x)) (-ψz) y •
          (launchAmp pkg c F z a b (flipS (launchCoord d (-ψz) y)) • u y b))
        ((fun x => e (-x)) '' Metric.ball (0 : E3) ρ₂) := by
      rw [himg]
      refine hdom.mono' ?_ ?_
      · exact (((LaunchKernelCoV3D.measurable_launchDens d (fun x => e (-x))
          hψ_meas.neg).stronglyMeasurable).smul
          (((hA_meas.comp LaunchKernelCoV3D.measurable_flipS).comp
            (LaunchKernelCoV3D.measurable_launchCoord d hψ_meas.neg)).stronglyMeasurable.smul
            hu_j)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem (LaunchKernelCoV3D.measurableSet_image_ball he_diff hinv_e)]
          with y hy_im
        have hdens' : launchDens d (fun x => e (-x)) (-ψz) y = launchDens d e ψz y := hdens y hy_im
        rw [hdens']
        by_cases hy : y ∈ c.ch.region
        · rw [norm_smul, norm_smul,
            Real.norm_of_nonneg (LaunchKernelCoV3D.launchDens_nonneg d e ψz y), Real.norm_eq_abs]
          simp only [kernelTrueAbs, Set.indicator_of_mem hy, one_mul]
          have hd_nn := LaunchKernelCoV3D.launchDens_nonneg d e ψz y
          have h1_nn := abs_nonneg (launchAmp pkg c F z a b (launchCoord d ψz y))
          have hu_nn := norm_nonneg (u y b)
          have hterm_eq : |launchAmp pkg c F z a b (flipS (launchCoord d (-ψz) y))| =
              |launchAmp pkg c F z a b (flipS (launchCoord d (fun y' => -ψz y') y))| := rfl
          rw [hterm_eq]
          calc launchDens d e ψz y *
                (|launchAmp pkg c F z a b (flipS (launchCoord d (fun y' => -ψz y') y))| * ‖u y b‖)
              ≤ launchDens d e ψz y * ((|launchAmp pkg c F z a b (launchCoord d ψz y)| +
                  |launchAmp pkg c F z a b (flipS (launchCoord d (fun y' => -ψz y') y))|) *
                  ‖u y b‖) := by gcongr; linarith
            _ = _ := by ring
        · have h0 : launchDens d e ψz y *
              |launchAmp pkg c F z a b (flipS (launchCoord d (-ψz) y))| = 0 :=
            (launchAmp_zero_outside pkg c hη_pkg F hz hz1 a b hy_im hy).2
          rw [norm_smul, norm_smul,
            Real.norm_of_nonneg (LaunchKernelCoV3D.launchDens_nonneg d e ψz y), Real.norm_eq_abs,
            ← mul_assoc, h0, zero_mul]
          simp [kernelTrueAbs, Set.indicator_of_notMem hy]
    have hmap_int : Integrable (fun p : (ℝ × ℝ × ℝ) × E3 =>
          launchAmp pkg c F z a b (flipS p.1) • u p.2 b)
        (Measure.map (fun y => (launchCoord d (-ψz) y, y))
          ((volume.restrict ((fun x => e (-x)) '' Metric.ball (0 : E3) ρ₂)).withDensity
            fun y => ENNReal.ofReal (launchDens d (fun x => e (-x)) (-ψz) y))) := by
      rw [integrable_map_measure hΦ.aestronglyMeasurable hT.aemeasurable]
      change Integrable _
        ((volume.restrict ((fun x => e (-x)) '' Metric.ball (0 : E3) ρ₂)).withDensity
          (ENNReal.ofReal ∘ launchDens d (fun x => e (-x)) (-ψz)))
      rw [integrable_withDensity_iff_integrable_smul'
          (ENNReal.measurable_ofReal.comp
            (LaunchKernelCoV3D.measurable_launchDens d (fun x => e (-x)) hψ_meas.neg))
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      exact hint_y.congr (Filter.Eventually.of_forall fun y => by
        simp only [Function.comp_apply, ENNReal.toReal_ofReal
          (LaunchKernelCoV3D.launchDens_nonneg d (fun x => e (-x)) (-ψz) y)])
    rw [hmap, integrable_map_measure hΦ.aestronglyMeasurable
      (aemeasurable_id'.prodMk (LaunchKernelCoV3D.aemeasurable_curvePt he'))] at hmap_int
    exact hmap_int

/-- Reassociate `launchVol = (Ioo (-π) π) × (ℝ × Ioi 0)` to `((Ioo (-π) π) × ℝ) × Ioi 0`. -/
private lemma integrable_launchVol_assoc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × ℝ × ℝ → E} (hg : Integrable g launchVol) :
    Integrable (fun q : (ℝ × ℝ) × ℝ => g (q.1.1, q.1.2, q.2))
      (((volume.restrict (Ioo (-π) π)).prod volume).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  rw [LaunchKernelCoV3D.launchVol, ← Measure.prodAssoc_prod] at hg
  exact (integrable_map_equiv MeasurableEquiv.prodAssoc g).1 hg

/-- **Main P3-C1 Global Kernel Identity**: for EVERY `c : ChartAt K` with
`c.η ≤ etaKernel D hR pkg`, EVERY `fam` with `TrueFam K fam`, `z ∈ c.ch.region`, and measurable `u`
whose absolute kernel integral `∫ y in c.ch.region, kernelTrueAbs ... z y i j * ‖u y j‖` is finite
for all `i, j`:
`(launchOp (wtPsi K c F) (launchP fam) (fam.BF F u) z) i =
  ∑ j : Fin 6, ∫ y in c.ch.region, ((kernelTrue pkg c F z y i j : ℝ) : ℂ) * u y j`. -/
theorem launchOp_eq_global_kernel (D : MetricTrueFamData K) (hR : D.Rrest + 1 ≤ D.R₁)
    (hχ : K.χ = χ₁) (pkg : CapExpPkg K) (c : ChartAt K) (hη : c.η ≤ etaKernel D hR pkg)
    {fam : CurveFamily c.ch} (hfam : TrueFam K fam) (F : ℝ)
    {u : E3 → Sym6} (hu : StronglyMeasurable u) {z : E3} (hz : z ∈ c.ch.region)
    (habs : ∀ i j : Fin 6,
      IntegrableOn (fun y => kernelTrueAbs pkg c F z y i j * ‖u y j‖) c.ch.region)
    (i : Fin 6) :
    launchOp (wtPsi K c F) (launchP fam) (fun z' l θ => fam.BF F u z' l θ) z i =
      ∑ j : Fin 6, ∫ y in c.ch.region, ((kernelTrue pkg c F z y i j : ℝ) : ℂ) * u y j := by
  classical
  have hη_can : c.η ≤ etaCanon D :=
    hη.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hη_pkg : c.η ≤ pkg.η₁ :=
    hη.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hη_diam : c.η ≤ etaDiam K (min 1 (pkg.ρψ / 6)) :=
    hη.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hη_len : c.η ≤ (chord_arclength_le_sqrt_eta D hR).choose_spec.2.choose :=
    hη.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hη_sq : c.η ≤ (safeExpRad pkg / (2 * (chord_arclength_le_sqrt_eta D hR).choose)) ^ 2 :=
    hη.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρ6_pos : 0 < min (1 : ℝ) (pkg.ρψ / 6) := lt_min one_pos (by have := pkg.hρψ; positivity)
  have hz1 : ‖z‖ ≤ 1 := (norm_le_half_of_etaDiam hρ6_pos hη_diam hz).trans
    (by linarith [min_le_left (1 : ℝ) (pkg.ρψ / 6)])
  have hsc_ne : ∀ k : Fin 3, scale c.rr c.d c.η z k ≠ 0 := fun k => by
    unfold scale
    split_ifs
    · exact div_ne_zero (pow_ne_zero 2 hz.1.ne') (ρc_pos c.s₀_pos _).ne'
    · exact hz.1.ne'
  set d := scale c.rr c.d c.η z
  set e := expAt pkg c z
  set ψz := psiAt pkg c z
  set ρ₂ := safeExpRad pkg
  have hρ₂_pos : 0 < ρ₂ := safeExpRad_pos pkg
  have hρ₂_le : ρ₂ ≤ pkg.ε₁ := min_le_left _ _
  have he_diff : ∀ w ∈ Metric.ball (0 : E3) ρ₂, DifferentiableAt ℝ e w := fun w hw =>
    (expAt_diff_and_det pkg c hη_pkg hz1 (Metric.ball_subset_ball hρ₂_le hw)).1
  have he_det : ∀ w ∈ Metric.ball (0 : E3) ρ₂, (fderiv ℝ e w).det ≠ 0 := fun w hw =>
    (expAt_diff_and_det pkg c hη_pkg hz1 (Metric.ball_subset_ball hρ₂_le hw)).2.2
  have hinv_e : ∀ w ∈ Metric.ball (0 : E3) ρ₂, ψz (e w) = w := fun w hw =>
    psiAt_expAt pkg c hη_pkg hz1 hw
  have hψ_meas : Measurable ψz := measurable_psiAt pkg c hη_pkg hz1
  have hreg_sub : c.ch.region ⊆ e '' Metric.ball (0 : E3) ρ₂ :=
    region_subset_image_expAt pkg c hη_pkg hη_diam hz
  have hu_j : ∀ j : Fin 6, StronglyMeasurable fun y : E3 => u y j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℂ) j).continuous.comp_stronglyMeasurable hu
  have hA_meas : ∀ a b : Fin 6, Measurable (launchAmp pkg c F z a b) := fun a b =>
    measurable_launchAmp pkg c hη_pkg F hz1 a b
  have hzero_outside : ∀ (a b : Fin 6) {y : E3}, y ∈ e '' Metric.ball (0 : E3) ρ₂ →
      y ∉ c.ch.region →
      launchDens d e ψz y * |launchAmp pkg c F z a b (launchCoord d ψz y)| = 0 ∧
      launchDens d e ψz y *
        |launchAmp pkg c F z a b (flipS (launchCoord d (fun y' => -ψz y') y))| = 0 :=
    fun a b _ hy_im hy_not => launchAmp_zero_outside pkg c hη_pkg F hz hz1 a b hy_im hy_not
  have hpos_int : ∀ a b : Fin 6,
      Integrable (fun q => launchAmp pkg c F z a b q • u (curvePt d e q) b)
        (launchVol.restrict (nearDom d ρ₂)) :=
    fun a b => (launchAmp_sheets_integrable pkg c hη_pkg F hu hz hz1 habs a b).1
  have hneg_int : ∀ a b : Fin 6,
      Integrable (fun q => launchAmp pkg c F z a b (flipS q) • u (e (-diagLin d (launchPt q))) b)
        (launchVol.restrict (nearDom d ρ₂)) :=
    fun a b => (launchAmp_sheets_integrable pkg c hη_pkg F hu hz hz1 habs a b).2
  -- Apply `integral_launch6_eq_kernel`!
  have hcov := integral_launch6_eq_kernel hsc_ne he_diff he_det hinv_e hψ_meas
    hA_meas hu_j hpos_int hneg_int i
  -- Restrict RHS from `e '' ball 0 ρ₂` to `c.ch.region` (using `hreg_sub` and `hzero_outside`)
  have hrhs : ∑ j : Fin 6, ∫ y in e '' Metric.ball (0 : E3) ρ₂,
        launchKernel d e ψz (launchAmp pkg c F z i j) y • u y j =
      ∑ j : Fin 6, ∫ y in c.ch.region, ((kernelTrue pkg c F z y i j : ℝ) : ℂ) * u y j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hreg_open : IsOpen c.ch.region :=
      (isOpen_lt continuous_const (PolarCapScatChart3D.contDiff_xc (n := 0)).continuous).inter
        (isOpen_lt (contDiff_Ψ (n := 0)).continuous.norm continuous_const)
    rw [← integral_indicator hreg_open.measurableSet,
      ← integral_indicator (LaunchKernelCoV3D.measurableSet_image_ball he_diff hinv_e)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ c.ch.region
    · rw [Set.indicator_of_mem (hreg_sub hy), Set.indicator_of_mem hy]
      simp [kernelTrue, Set.indicator_of_mem hy, Complex.real_smul, d, e, ψz]
    · rw [Set.indicator_of_notMem hy]
      by_cases him : y ∈ e '' Metric.ball (0 : E3) ρ₂
      · rw [Set.indicator_of_mem him]
        have h0 := hzero_outside i j him hy
        have hlk0 : launchKernel d e ψz (launchAmp pkg c F z i j) y = 0 := by
          unfold launchKernel
          have h1 : launchDens d e ψz y * launchAmp pkg c F z i j (launchCoord d ψz y) = 0 := by
            by_contra hne
            have := abs_pos.2 hne
            rw [abs_mul, abs_of_nonneg (LaunchKernelCoV3D.launchDens_nonneg d e ψz y), h0.1] at this
            exact lt_irrefl 0 this
          have h2 : launchDens d e ψz y *
              launchAmp pkg c F z i j (flipS (launchCoord d (fun y' => -ψz y') y)) = 0 := by
            by_contra hne
            have := abs_pos.2 hne
            rw [abs_mul, abs_of_nonneg (LaunchKernelCoV3D.launchDens_nonneg d e ψz y), h0.2] at this
            exact lt_irrefl 0 this
          rw [mul_add, h1, h2, add_zero]
        simp [hlk0]
      · rw [Set.indicator_of_notMem him]
  rw [← hrhs, ← hcov]
  -- Fubini slice integrability from `hpos_int`/`hneg_int` (`Ioo (-π) π` → `Ioc 0 (2π)`)
  have hpos_ind : ∀ a b : Fin 6,
      Integrable (fun q : ℝ × ℝ × ℝ => (nearDom d ρ₂).indicator
        (fun r => (launchAmp pkg c F z a b r : ℂ) * u (curvePt d e r) b) q) launchVol :=
    fun a b => by
    have h1 := (integrable_indicator_iff
      (LaunchKernelCoV3D.measurableSet_nearDom d ρ₂)).2 (hpos_int a b)
    simpa only [Complex.real_smul] using h1
  have hneg_ind : ∀ a b : Fin 6,
      Integrable (fun q : ℝ × ℝ × ℝ => (nearDom d ρ₂).indicator
        (fun r => (launchAmp pkg c F z a b (flipS r) : ℂ) *
          u (e (-diagLin d (launchPt r))) b) q) launchVol := fun a b => by
    have h1 := (integrable_indicator_iff
      (LaunchKernelCoV3D.measurableSet_nearDom d ρ₂)).2 (hneg_int a b)
    simpa only [Complex.real_smul] using h1
  have hper_pos : ∀ (a b : Fin 6) (θ l s : ℝ),
      (nearDom d ρ₂).indicator (fun r => (launchAmp pkg c F z a b r : ℂ) *
        u (curvePt d e r) b) (θ + 2 * π, l, s) =
      (nearDom d ρ₂).indicator (fun r => (launchAmp pkg c F z a b r : ℂ) *
        u (curvePt d e r) b) (θ, l, s) := fun a b θ l s => by
    simp [Set.indicator_apply, Real.cos_add_two_pi, Real.sin_add_two_pi, launchAmp, wtPsi,
      psiCutWeight, ownBendAt, expArrivalVel, lv, nearDom, launchPt, curvePt]
  have hper_neg : ∀ (a b : Fin 6) (θ l s : ℝ),
      (nearDom d ρ₂).indicator (fun r => (launchAmp pkg c F z a b (flipS r) : ℂ) *
        u (e (-diagLin d (launchPt r))) b) (θ + 2 * π, l, s) =
      (nearDom d ρ₂).indicator (fun r => (launchAmp pkg c F z a b (flipS r) : ℂ) *
        u (e (-diagLin d (launchPt r))) b) (θ, l, s) := fun a b θ l s => by
    simp [Set.indicator_apply, Real.cos_add_two_pi, Real.sin_add_two_pi, launchAmp, wtPsi,
      psiCutWeight, ownBendAt, expArrivalVel, lv, nearDom, launchPt, flipS]
  -- Extract a.e. `s`-integrability on `(Ioo (-π) π) × ℝ` and shift to `(Ioc 0 (2π)) × ℝ`
  have hslice_ae : ∀ k : Fin 6,
      ∀ᵐ p : ℝ × ℝ ∂(volume.prod (volume.restrict (Ioc (0 : ℝ) (2 * π)))),
      ∀ j : Fin 6,
        Integrable (fun s : ℝ => (nearDom d ρ₂).indicator
          (fun r => (launchAmp pkg c F z k j r : ℂ) * u (curvePt d e r) j) (p.2, p.1, s))
          (volume.restrict (Ioi (0 : ℝ))) ∧
        Integrable (fun s : ℝ => (nearDom d ρ₂).indicator
          (fun r => (launchAmp pkg c F z k j (flipS r) : ℂ) *
            u (e (-diagLin d (launchPt r))) j) (p.2, p.1, s))
          (volume.restrict (Ioi (0 : ℝ))) := fun k => by
    rw [ae_all_iff]; intro j
    have hp1 : Integrable (fun q : (ℝ × ℝ) × ℝ => (nearDom d ρ₂).indicator
        (fun r => (launchAmp pkg c F z k j r : ℂ) * u (curvePt d e r) j) (q.1.1, q.1.2, q.2))
        (((volume.restrict (Ioo (-π) π)).prod volume).prod (volume.restrict (Ioi (0 : ℝ)))) :=
      integrable_launchVol_assoc (hpos_ind k j)
    have hn1 : Integrable (fun q : (ℝ × ℝ) × ℝ => (nearDom d ρ₂).indicator
        (fun r => (launchAmp pkg c F z k j (flipS r) : ℂ) *
          u (e (-diagLin d (launchPt r))) j) (q.1.1, q.1.2, q.2))
        (((volume.restrict (Ioo (-π) π)).prod volume).prod (volume.restrict (Ioi (0 : ℝ)))) :=
      integrable_launchVol_assoc (hneg_ind k j)
    have hae_ioo := (hp1.prod_right_ae).and (hn1.prod_right_ae)
    have hshift : ∀ᵐ q : ℝ × ℝ ∂((volume.restrict (Ioc (0 : ℝ) (2 * π))).prod volume),
        Integrable (fun s : ℝ => (nearDom d ρ₂).indicator
          (fun r => (launchAmp pkg c F z k j r : ℂ) * u (curvePt d e r) j) (q.1, q.2, s))
          (volume.restrict (Ioi (0 : ℝ))) ∧
        Integrable (fun s : ℝ => (nearDom d ρ₂).indicator
          (fun r => (launchAmp pkg c F z k j (flipS r) : ℂ) *
            u (e (-diagLin d (launchPt r))) j) (q.1, q.2, s))
          (volume.restrict (Ioi (0 : ℝ))) := by
      have hsplit_set : Ioc (0 : ℝ) (2 * π) = Ioc 0 π ∪ Ioc π (2 * π) :=
        (Set.Ioc_union_Ioc_eq_Ioc Real.pi_pos.le (by linarith [Real.pi_pos])).symm
      rw [hsplit_set, Measure.restrict_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
        Measure.add_prod, ae_add_measure_iff]
      refine ⟨?_, ?_⟩
      · have hle : (volume.restrict (Ioc (0 : ℝ) π)).prod (volume : Measure ℝ) ≤
            (volume.restrict (Ioo (-π) π)).prod (volume : Measure ℝ) := by
          rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          exact Measure.prod_mono (Measure.restrict_mono
            (Set.Ioo_subset_Ioo (by linarith [Real.pi_pos]) le_rfl) le_rfl) le_rfl
        exact ae_mono hle hae_ioo
      · have hmp_sub : MeasurePreserving (fun q : ℝ × ℝ => (q.1 - 2 * π, q.2))
            ((volume.restrict (Ioc π (2 * π))).prod (volume : Measure ℝ))
            ((volume.restrict (Ioo (-π) 0)).prod (volume : Measure ℝ)) := by
          have h1 : MeasurePreserving (fun θ : ℝ => θ - 2 * π) (volume.restrict (Ioc π (2 * π)))
              (volume.restrict (Ioo (-π) 0)) := by
            rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
            have hsub := measurePreserving_sub_right volume (2 * π)
            have himg : (fun θ : ℝ => θ - 2 * π) ⁻¹' Ioo (-π) 0 = Ioo π (2 * π) := by
              ext θ; simp only [Set.mem_preimage, Set.mem_Ioo]
              exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
                fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
            simpa [himg] using hsub.restrict_preimage (s := Ioo (-π) 0) measurableSet_Ioo
          exact h1.prod (MeasurePreserving.id volume)
        have hle2 : (volume.restrict (Ioo (-π) 0)).prod (volume : Measure ℝ) ≤
            (volume.restrict (Ioo (-π) π)).prod (volume : Measure ℝ) :=
          Measure.prod_mono (Measure.restrict_mono
            (Set.Ioo_subset_Ioo le_rfl Real.pi_pos.le) le_rfl) le_rfl
        filter_upwards [hmp_sub.quasiMeasurePreserving.ae (ae_mono hle2 hae_ioo)]
          with q hq
        have hp_eq : ∀ s : ℝ,
            (nearDom d ρ₂).indicator (fun r => (launchAmp pkg c F z k j r : ℂ) *
              u (curvePt d e r) j) (q.1 - 2 * π, q.2, s) =
            (nearDom d ρ₂).indicator (fun r => (launchAmp pkg c F z k j r : ℂ) *
              u (curvePt d e r) j) (q.1, q.2, s) := fun s => by
          simpa [sub_add_cancel] using (hper_pos k j (q.1 - 2 * π) q.2 s).symm
        have hn_eq : ∀ s : ℝ,
            (nearDom d ρ₂).indicator (fun r => (launchAmp pkg c F z k j (flipS r) : ℂ) *
              u (e (-diagLin d (launchPt r))) j) (q.1 - 2 * π, q.2, s) =
            (nearDom d ρ₂).indicator (fun r => (launchAmp pkg c F z k j (flipS r) : ℂ) *
              u (e (-diagLin d (launchPt r))) j) (q.1, q.2, s) := fun s => by
          simpa [sub_add_cancel] using (hper_neg k j (q.1 - 2 * π) q.2 s).symm
        simp_rw [hp_eq, hn_eq] at hq
        exact hq
    exact (Measure.measurePreserving_swap (μ := volume)
      (ν := volume.restrict (Ioc (0 : ℝ) (2 * π)))).quasiMeasurePreserving.ae hshift
  -- Pointwise inner evaluation on a.e. `q = (l, θ) ∈ ℝ × Ioc 0 (2π)`
  have hinner_ae : ∀ k : Fin 6,
      ∀ᵐ q : ℝ × ℝ ∂(volume.prod (volume.restrict (Ioc (0 : ℝ) (2 * π)))),
      (((wtPsi K c F z q.1 q.2 : ℝ) : ℂ) * fam.BF F u z q.1 q.2) * launchP fam z q.1 q.2 k =
      ∑ j : Fin 6,
        ((∫ s in Ioi (0 : ℝ), (nearDom d ρ₂).indicator
            (fun r => (launchAmp pkg c F z k j r : ℂ) * u (curvePt d e r) j) (q.2, q.1, s)) +
         (∫ s in Ioi (0 : ℝ), (nearDom d ρ₂).indicator
            (fun r => (launchAmp pkg c F z k j (flipS r) : ℂ) *
              u (e (-diagLin d (launchPt r))) j) (q.2, q.1, s))) := fun k => by
    filter_upwards [hslice_ae k] with ⟨l, θ⟩ hslice
    by_cases hwt0 : wtPsi K c F z l θ = 0
    · simp [hwt0, launchAmp, flipS, Set.indicator_apply]
    · have hlam : l ∈ Function.support K.χ := by
        have hψ : psiCut cutEps l ≠ 0 := psiCutWeight_ne_zero hwt0
        have hlt : |l| < 1 / 4 := psiCut_cutEps_ne_zero_imp hψ
        rw [Function.mem_support, hχ, χ₁_ne_zero_iff]; linarith
      obtain ⟨a', b', ha'0, hb'0, hiff1, hiff2, heq, hnorm⟩ :=
        trueFam_eq_canonicalGeo D hR c hη_can hfam hz hlam (θ := θ)
      have hlen := (chord_arclength_le_sqrt_eta D hR).choose_spec.2.choose_spec.2.2
        c hη_len hz hlam ha'0 hb'0 hnorm
      have hclen_pos : 0 < (chord_arclength_le_sqrt_eta D hR).choose :=
        (chord_arclength_le_sqrt_eta D hR).choose_spec.1
      have hbound_rad : (chord_arclength_le_sqrt_eta D hR).choose * √c.η < ρ₂ := by
        have hsq : √c.η ≤ ρ₂ / (2 * (chord_arclength_le_sqrt_eta D hR).choose) := by
          calc √c.η ≤ √((ρ₂ / (2 * (chord_arclength_le_sqrt_eta D hR).choose)) ^ 2) :=
                Real.sqrt_le_sqrt hη_sq
            _ = ρ₂ / (2 * (chord_arclength_le_sqrt_eta D hR).choose) :=
                Real.sqrt_sq (by positivity)
        have hmul := (le_div_iff₀ (by positivity :
          (0 : ℝ) < 2 * (chord_arclength_le_sqrt_eta D hR).choose)).1 hsq
        linarith
      have hP : NormalOpPsiCut3D.launchP fam z l θ k =
          ((kernelTensorVec l (Real.cos θ) (Real.sin θ) k : ℝ) : ℂ) := by
        simp only [NormalOpPsiCut3D.launchP, hfam.2.2.1.2 z l θ,
          symPair_apply_eq_kernelTensorVec]
        simp
      rw [hP]
      unfold CurveFamily.BF
      rw [← integral_const_mul, ← integral_mul_const]
      have hterm : ∀ t : ℝ,
          ((wtPsi K c F z l θ : ℝ) : ℂ) *
            (c.ch.region.indicator (fun _ => (1 : ℂ)) (fam.γ z l θ t) *
              ((rexp (F / c.ch.x (fam.γ z l θ t) - F / c.ch.x z) : ℝ) : ℂ) *
              ⟪symPair (fam.vel z l θ t), u (fam.γ z l θ t)⟫_ℂ) *
            ((kernelTensorVec l (Real.cos θ) (Real.sin θ) k : ℝ) : ℂ) =
          ∑ j : Fin 6,
            (if ‖t • launchW c z l θ‖ < ρ₂ then
              ((launchAmp pkg c F z k j (θ, l, t) : ℝ) : ℂ) * u (e (t • launchW c z l θ)) j
            else 0) := by
        intro t
        by_cases ht : t ∈ Ioo a' b'
        · have hlt : ‖t • launchW c z l θ‖ < ρ₂ := (hlen t ht).trans_lt hbound_rad
          have hmem : fam.γ z l θ t ∈ c.ch.region := (hiff1 t).2 ht
          have hγeq : fam.γ z l θ t = e (t • launchW c z l θ) := by
            rw [(heq t ht).1]
            exact canonicalGeo_eq_expMap D pkg c (le_min hη_can hη_pkg) hz1 (hlt.trans_le hρ₂_le)
          have hmem_e : e (t • launchW c z l θ) ∈ c.ch.region := hγeq ▸ hmem
          have hveq : fam.vel z l θ t = expArrivalVel pkg c z (θ, l, t) :=
            famVel_eq_expArrivalVel D pkg c hη_can hη_pkg hz1 ht
              (fun s hs => (hiff1 s).2 hs) (fun s hs => (heq s hs).1)
              (fun s hs => ((hlen s hs).trans_lt hbound_rad).trans_le hρ₂_le)
          dsimp only [e] at hγeq hmem_e ⊢
          rw [Set.indicator_of_mem hmem, one_mul, hγeq, hveq]
          simp only [hlt, ↓reduceIte, launchAmp, diagLin_scale_lv, Set.indicator_of_mem hmem_e,
            one_mul, PiLp.inner_apply, RCLike.inner_apply',
            symPair_apply_eq_kernelTensorVec, Complex.conj_ofReal]
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          push_cast; ring
        · have hnot : fam.γ z l θ t ∉ c.ch.region := fun h => ht ((hiff1 t).1 h)
          simp only [Set.indicator_of_notMem hnot, zero_mul, mul_zero]
          symm
          refine Finset.sum_eq_zero fun j _ => ?_
          split_ifs with hlt
          · have hnot_e : expAt pkg c z (t • launchW c z l θ) ∉ c.ch.region := by
              rw [← canonicalGeo_eq_expMap D pkg c (le_min hη_can hη_pkg) hz1
                (hlt.trans_le hρ₂_le)]
              exact fun hmem_e => ht ((hiff2 t).1 hmem_e)
            simp [launchAmp, diagLin_scale_lv, Set.indicator_of_notMem hnot_e]
          · rfl
      have hj_int : ∀ j : Fin 6, Integrable (fun t : ℝ =>
          if ‖t • launchW c z l θ‖ < ρ₂ then
            ((launchAmp pkg c F z k j (θ, l, t) : ℝ) : ℂ) * u (e (t • launchW c z l θ)) j
          else 0) := fun j => by
        have hpos_j : IntegrableOn (fun t : ℝ =>
            if ‖t • launchW c z l θ‖ < ρ₂ then
              ((launchAmp pkg c F z k j (θ, l, t) : ℝ) : ℂ) * u (e (t • launchW c z l θ)) j
            else 0) (Ioi (0 : ℝ)) := by
          refine (hslice j).1.congr ((ae_restrict_iff' measurableSet_Ioi).2
            (Filter.Eventually.of_forall fun s _ => by
              simp [Set.indicator_apply, nearDom, launchPt, curvePt, d, diagLin_scale_lv,
                Metric.mem_ball, dist_zero_right, map_smul]))
        have hneg_j : IntegrableOn (fun t : ℝ =>
            if ‖t • launchW c z l θ‖ < ρ₂ then
              ((launchAmp pkg c F z k j (θ, l, t) : ℝ) : ℂ) * u (e (t • launchW c z l θ)) j
            else 0) (Iio (0 : ℝ)) := by
          have h2 : IntegrableOn (fun s : ℝ =>
              if ‖(-s) • launchW c z l θ‖ < ρ₂ then
                ((launchAmp pkg c F z k j (θ, l, -s) : ℝ) : ℂ) *
                  u (e ((-s) • launchW c z l θ)) j
              else 0) (Ioi (0 : ℝ)) :=
            (hslice j).2.congr ((ae_restrict_iff' measurableSet_Ioi).2
              (Filter.Eventually.of_forall fun s _ => by
                simp [Set.indicator_apply, nearDom, launchPt, flipS, d, diagLin_scale_lv,
                  Metric.mem_ball, dist_zero_right, map_smul, neg_smul, norm_neg]))
          have hpre : Neg.neg ⁻¹' Iio (0 : ℝ) = Ioi (0 : ℝ) := by ext t; simp
          exact ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
            (f := fun t : ℝ => if ‖t • launchW c z l θ‖ < ρ₂ then
              ((launchAmp pkg c F z k j (θ, l, t) : ℝ) : ℂ) * u (e (t • launchW c z l θ)) j
            else 0) (s := Iio (0 : ℝ)) (MeasurableEquiv.neg ℝ).measurableEmbedding).1
            (by rw [hpre]; exact h2)
        have hu : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ)) =ᵐ[volume] (univ : Set ℝ) := by
          have : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ)) = ({0} : Set ℝ)ᶜ := by
            ext x
            simp only [Set.mem_union, Set.mem_Ioi, Set.mem_Iio, Set.mem_compl_iff,
              Set.mem_singleton_iff]
            exact ⟨fun h => h.elim ne_of_gt ne_of_lt, fun h => (lt_or_gt_of_ne h).symm⟩
          rw [this, ae_eq_univ, compl_compl]; exact measure_singleton 0
        rw [← integrableOn_univ, ← integrableOn_congr_set_ae hu]
        exact hpos_j.union hneg_j
      simp_rw [hterm]
      rw [integral_finsetSum _ fun j _ => hj_int j]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hu : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ)) =ᵐ[volume] (univ : Set ℝ) := by
        have : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ)) = ({0} : Set ℝ)ᶜ := by
          ext x
          simp only [Set.mem_union, Set.mem_Ioi, Set.mem_Iio, Set.mem_compl_iff,
            Set.mem_singleton_iff]
          exact ⟨fun h => h.elim ne_of_gt ne_of_lt, fun h => (lt_or_gt_of_ne h).symm⟩
        rw [this, ae_eq_univ, compl_compl]; exact measure_singleton 0
      have hneg0 : ∫ x in Iio (0 : ℝ), (if ‖x • launchW c z l θ‖ < ρ₂ then
            ((launchAmp pkg c F z k j (θ, l, x) : ℝ) : ℂ) * u (e (x • launchW c z l θ)) j
          else 0) =
          ∫ x in Ioi (0 : ℝ), (if ‖(-x) • launchW c z l θ‖ < ρ₂ then
            ((launchAmp pkg c F z k j (θ, l, -x) : ℝ) : ℂ) * u (e ((-x) • launchW c z l θ)) j
          else 0) := by
        rw [← integral_Iic_eq_integral_Iio]
        simpa only [neg_zero] using (integral_comp_neg_Ioi (c := (0 : ℝ)) (f := fun x : ℝ =>
          if ‖x • launchW c z l θ‖ < ρ₂ then
            ((launchAmp pkg c F z k j (θ, l, x) : ℝ) : ℂ) * u (e (x • launchW c z l θ)) j
          else 0)).symm
      rw [← setIntegral_univ, ← setIntegral_congr_set hu,
        setIntegral_union (Set.disjoint_left.2 fun _ h1 h2 => lt_asymm h1 h2) measurableSet_Iio
          (hj_int j).integrableOn (hj_int j).integrableOn, hneg0]
      congr 1
      · refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
        simp [Set.indicator_apply, nearDom, launchPt, curvePt, d, diagLin_scale_lv,
          Metric.mem_ball, dist_zero_right, map_smul]
      · refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
        simp [Set.indicator_apply, nearDom, launchPt, flipS, d, diagLin_scale_lv,
          Metric.mem_ball, dist_zero_right, map_smul, neg_smul, norm_neg]
  -- Integrability of the `ℝ × ℝ` integrand on `launchOp` follows from `hpos_ind`/`hneg_ind`
  have houter_int : ∀ k j : Fin 6,
      Integrable (fun q : ℝ × ℝ => (Ioc (0 : ℝ) (2 * π)).indicator (fun _ => (1 : ℂ)) q.2 *
        ((∫ s in Ioi (0 : ℝ), (nearDom d ρ₂).indicator
            (fun r => (launchAmp pkg c F z k j r : ℂ) * u (curvePt d e r) j) (q.2, q.1, s)) +
         (∫ s in Ioi (0 : ℝ), (nearDom d ρ₂).indicator
            (fun r => (launchAmp pkg c F z k j (flipS r) : ℂ) *
              u (e (-diagLin d (launchPt r))) j) (q.2, q.1, s)))) := by
    intro k j
    have hp_out : Integrable (fun p : ℝ × ℝ => ∫ s in Ioi (0 : ℝ), (nearDom d ρ₂).indicator
        (fun r => (launchAmp pkg c F z k j r : ℂ) * u (curvePt d e r) j) (p.1, p.2, s))
        ((volume.restrict (Ioo (-π) π)).prod volume) :=
      (integrable_launchVol_assoc (hpos_ind k j)).integral_prod_left
    have hn_out : Integrable (fun p : ℝ × ℝ => ∫ s in Ioi (0 : ℝ), (nearDom d ρ₂).indicator
        (fun r => (launchAmp pkg c F z k j (flipS r) : ℂ) *
          u (e (-diagLin d (launchPt r))) j) (p.1, p.2, s))
        ((volume.restrict (Ioo (-π) π)).prod volume) :=
      (integrable_launchVol_assoc (hneg_ind k j)).integral_prod_left
    have hsum_ioo : Integrable (fun p : ℝ × ℝ =>
        (∫ s in Ioi (0 : ℝ), (nearDom d ρ₂).indicator
            (fun r => (launchAmp pkg c F z k j r : ℂ) * u (curvePt d e r) j) (p.1, p.2, s)) +
        (∫ s in Ioi (0 : ℝ), (nearDom d ρ₂).indicator
            (fun r => (launchAmp pkg c F z k j (flipS r) : ℂ) *
              u (e (-diagLin d (launchPt r))) j) (p.1, p.2, s)))
        ((volume.restrict (Ioo (-π) π)).prod volume) :=
      hp_out.add hn_out
    have hsum_ioc : Integrable (fun p : ℝ × ℝ =>
        (∫ s in Ioi (0 : ℝ), (nearDom d ρ₂).indicator
            (fun r => (launchAmp pkg c F z k j r : ℂ) * u (curvePt d e r) j) (p.1, p.2, s)) +
        (∫ s in Ioi (0 : ℝ), (nearDom d ρ₂).indicator
            (fun r => (launchAmp pkg c F z k j (flipS r) : ℂ) *
              u (e (-diagLin d (launchPt r))) j) (p.1, p.2, s)))
        ((volume.restrict (Ioc (0 : ℝ) (2 * π))).prod volume) := by
      have hsplit_set : Ioc (0 : ℝ) (2 * π) = Ioc 0 π ∪ Ioc π (2 * π) :=
        (Set.Ioc_union_Ioc_eq_Ioc Real.pi_pos.le (by linarith [Real.pi_pos])).symm
      rw [hsplit_set, Measure.restrict_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
        Measure.add_prod]
      refine Integrable.add_measure ?_ ?_
      · have hle : (volume.restrict (Ioc (0 : ℝ) π)).prod (volume : Measure ℝ) ≤
            (volume.restrict (Ioo (-π) π)).prod (volume : Measure ℝ) := by
          rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          exact Measure.prod_mono (Measure.restrict_mono
            (Set.Ioo_subset_Ioo (by linarith [Real.pi_pos]) le_rfl) le_rfl) le_rfl
        exact hsum_ioo.mono_measure hle
      · have hmp : MeasurePreserving (fun q : ℝ × ℝ => (q.1 + 2 * π, q.2))
            ((volume.restrict (Ioo (-π) 0)).prod (volume : Measure ℝ))
            ((volume.restrict (Ioc π (2 * π))).prod (volume : Measure ℝ)) := by
          have h1 : MeasurePreserving (fun θ : ℝ => θ + 2 * π) (volume.restrict (Ioo (-π) 0))
              (volume.restrict (Ioc π (2 * π))) := by
            rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
            have hadd := measurePreserving_add_right volume (2 * π)
            have himg : (fun θ : ℝ => θ + 2 * π) ⁻¹' Ioo π (2 * π) = Ioo (-π) 0 := by
              ext θ; simp only [Set.mem_preimage, Set.mem_Ioo]
              exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
                fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
            simpa [himg] using hadd.restrict_preimage (s := Ioo π (2 * π)) measurableSet_Ioo
          exact h1.prod (MeasurePreserving.id volume)
        have hle2 : (volume.restrict (Ioo (-π) 0)).prod (volume : Measure ℝ) ≤
            (volume.restrict (Ioo (-π) π)).prod (volume : Measure ℝ) :=
          Measure.prod_mono (Measure.restrict_mono
            (Set.Ioo_subset_Ioo le_rfl Real.pi_pos.le) le_rfl) le_rfl
        exact (hmp.integrable_comp_emb
          ((Homeomorph.addRight (2 * π)).prodCongr (Homeomorph.refl ℝ)).measurableEmbedding).1
          (by simpa only [Function.comp_def, hper_pos, hper_neg] using hsum_ioo.mono_measure hle2)
    have hsw := (Measure.measurePreserving_swap (μ := volume)
      (ν := volume.restrict (Ioc (0 : ℝ) (2 * π)))).integrable_comp_of_integrable hsum_ioc
    have hrest : (volume : Measure ℝ).prod (volume.restrict (Ioc (0 : ℝ) (2 * π))) =
        volume.restrict ((univ : Set ℝ) ×ˢ Ioc (0 : ℝ) (2 * π)) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [hrest] at hsw
    have hind := (integrable_indicator_iff (MeasurableSet.univ.prod measurableSet_Ioc)).2 hsw
    refine hind.congr (Filter.Eventually.of_forall fun q => ?_)
    by_cases hq2 : q.2 ∈ Ioc (0 : ℝ) (2 * π)
    · have hmem : q ∈ (univ : Set ℝ) ×ˢ Ioc (0 : ℝ) (2 * π) := ⟨mem_univ _, hq2⟩
      simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hq2, one_mul,
        Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
    · have hnot : q ∉ (univ : Set ℝ) ×ˢ Ioc (0 : ℝ) (2 * π) := fun h => hq2 h.2
      simp only [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hq2, zero_mul]
  have hcoord : launchOp (wtPsi K c F) (launchP fam) (fun z' l θ => fam.BF F u z' l θ) z i =
      ∫ q : ℝ × ℝ, (Ioc (0 : ℝ) (2 * π)).indicator (fun _ => (1 : ℂ)) q.2 *
        (((wtPsi K c F z q.1 q.2 : ℝ) : ℂ) * fam.BF F u z q.1 q.2) *
          launchP fam z q.1 q.2 i := by
    unfold launchOp
    have hproj : ∀ v : Sym6, v i = (EuclideanSpace.proj (𝕜 := ℂ) i) v := fun _ => rfl
    rw [hproj, ← (EuclideanSpace.proj (𝕜 := ℂ) i).integral_comp_comm]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
      simp only [← hproj, PiLp.smul_apply, smul_eq_mul]
      ring
    · rw [MeasureTheory.integrable_piLp_iff]
      intro k
      have hsum_int : Integrable (fun q : ℝ × ℝ => ∑ j : Fin 6,
          (Ioc (0 : ℝ) (2 * π)).indicator (fun _ => (1 : ℂ)) q.2 *
            ((∫ s in Ioi (0 : ℝ), (nearDom d ρ₂).indicator
                (fun r => (launchAmp pkg c F z k j r : ℂ) * u (curvePt d e r) j) (q.2, q.1, s)) +
             (∫ s in Ioi (0 : ℝ), (nearDom d ρ₂).indicator
                (fun r => (launchAmp pkg c F z k j (flipS r) : ℂ) *
                  u (e (-diagLin d (launchPt r))) j) (q.2, q.1, s)))) :=
        integrable_finsetSum _ fun j _ => houter_int k j
      exact hsum_int.congr (by
        have hrest : (volume : Measure ℝ).prod (volume.restrict (Ioc (0 : ℝ) (2 * π))) =
            volume.restrict ((univ : Set ℝ) ×ˢ Ioc (0 : ℝ) (2 * π)) := by
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
        have hk := hinner_ae k
        rw [hrest, ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioc)] at hk
        filter_upwards [hk] with q hq
        by_cases hq2 : q.2 ∈ Ioc (0 : ℝ) (2 * π)
        · simp only [Set.indicator_of_mem hq2, one_mul]
          have := hq ⟨mem_univ _, hq2⟩
          simp [this]
        · simp [Set.indicator_of_notMem hq2])
  rw [hcoord]
  have hcongr : ∫ q : ℝ × ℝ, (Ioc (0 : ℝ) (2 * π)).indicator (fun _ => (1 : ℂ)) q.2 *
        (((wtPsi K c F z q.1 q.2 : ℝ) : ℂ) * fam.BF F u z q.1 q.2) *
          launchP fam z q.1 q.2 i =
      ∫ q : ℝ × ℝ, ∑ j : Fin 6, (Ioc (0 : ℝ) (2 * π)).indicator (fun _ => (1 : ℂ)) q.2 *
        ((∫ s in Ioi (0 : ℝ), (nearDom d ρ₂).indicator
            (fun r => (launchAmp pkg c F z i j r : ℂ) * u (curvePt d e r) j) (q.2, q.1, s)) +
         (∫ s in Ioi (0 : ℝ), (nearDom d ρ₂).indicator
            (fun r => (launchAmp pkg c F z i j (flipS r) : ℂ) *
              u (e (-diagLin d (launchPt r))) j) (q.2, q.1, s))) := by
    have hrest : (volume : Measure ℝ).prod (volume.restrict (Ioc (0 : ℝ) (2 * π))) =
        volume.restrict ((univ : Set ℝ) ×ˢ Ioc (0 : ℝ) (2 * π)) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    have hi := hinner_ae i
    rw [hrest, ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioc)] at hi
    refine integral_congr_ae ?_
    filter_upwards [hi] with q hq
    by_cases hq2 : q.2 ∈ Ioc (0 : ℝ) (2 * π)
    · simp only [Set.indicator_of_mem hq2, one_mul]
      exact hq ⟨mem_univ _, hq2⟩
    · simp [Set.indicator_of_notMem hq2]
  rw [hcongr, integral_finsetSum _ fun j _ => houter_int i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Measure.volume_eq_prod, integral_prod_symm _ (houter_int i j)]
  have hind_pull : ∀ θ : ℝ,
      ∫ l : ℝ, (Ioc (0 : ℝ) (2 * π)).indicator (fun _ => (1 : ℂ)) θ *
        ((∫ s in Ioi (0 : ℝ), (nearDom d ρ₂).indicator
            (fun r => (launchAmp pkg c F z i j r : ℂ) * u (curvePt d e r) j) (θ, l, s)) +
         (∫ s in Ioi (0 : ℝ), (nearDom d ρ₂).indicator
            (fun r => (launchAmp pkg c F z i j (flipS r) : ℂ) *
              u (e (-diagLin d (launchPt r))) j) (θ, l, s))) =
      (Ioc (0 : ℝ) (2 * π)).indicator (fun θ' => ∫ l : ℝ,
        ((∫ s in Ioi (0 : ℝ), (nearDom d ρ₂).indicator
            (fun r => (launchAmp pkg c F z i j r : ℂ) * u (curvePt d e r) j) (θ', l, s)) +
         (∫ s in Ioi (0 : ℝ), (nearDom d ρ₂).indicator
            (fun r => (launchAmp pkg c F z i j (flipS r) : ℂ) *
              u (e (-diagLin d (launchPt r))) j) (θ', l, s)))) θ := fun θ => by
    by_cases hθ : θ ∈ Ioc (0 : ℝ) (2 * π) <;> simp [hθ]
  simp_rw [hind_pull]
  rw [integral_indicator measurableSet_Ioc]
  have hint_ioc : IntegrableOn (fun θ : ℝ => ∫ l : ℝ,
        ((∫ s in Ioi (0 : ℝ), (nearDom d ρ₂).indicator
            (fun r => (launchAmp pkg c F z i j r : ℂ) * u (curvePt d e r) j) (θ, l, s)) +
         (∫ s in Ioi (0 : ℝ), (nearDom d ρ₂).indicator
            (fun r => (launchAmp pkg c F z i j (flipS r) : ℂ) *
              u (e (-diagLin d (launchPt r))) j) (θ, l, s)))) (Ioc (0 : ℝ) (2 * π)) := by
    have hsw_int : Integrable (fun θ : ℝ => ∫ l : ℝ, (Ioc (0 : ℝ) (2 * π)).indicator
        (fun _ => (1 : ℂ)) θ *
        ((∫ s in Ioi (0 : ℝ), (nearDom d ρ₂).indicator
            (fun r => (launchAmp pkg c F z i j r : ℂ) * u (curvePt d e r) j) (θ, l, s)) +
         (∫ s in Ioi (0 : ℝ), (nearDom d ρ₂).indicator
            (fun r => (launchAmp pkg c F z i j (flipS r) : ℂ) *
              u (e (-diagLin d (launchPt r))) j) (θ, l, s)))) :=
      (Measure.volume_eq_prod ℝ ℝ ▸ (houter_int i j)).swap.integral_prod_left
    exact (integrable_indicator_iff measurableSet_Ioc).1 (hsw_int.congr
      (Filter.Eventually.of_forall hind_pull))
  rw [integral_Ioc_two_pi_eq_Ioo_neg_pi
    (fun θ => by simp_rw [hper_pos, hper_neg]) hint_ioc]
  have hp_assoc := integrable_launchVol_assoc (hpos_ind i j)
  have hn_assoc := integrable_launchVol_assoc (hneg_ind i j)
  have hsplit_inner : ∀ᵐ θ ∂volume.restrict (Ioo (-π) π),
      ∫ l : ℝ, ((∫ s in Ioi (0 : ℝ), (nearDom d ρ₂).indicator
          (fun r => (launchAmp pkg c F z i j r : ℂ) * u (curvePt d e r) j) (θ, l, s)) +
        (∫ s in Ioi (0 : ℝ), (nearDom d ρ₂).indicator
          (fun r => (launchAmp pkg c F z i j (flipS r) : ℂ) *
            u (e (-diagLin d (launchPt r))) j) (θ, l, s))) =
      (∫ l : ℝ, ∫ s in Ioi (0 : ℝ), (nearDom d ρ₂).indicator
          (fun r => (launchAmp pkg c F z i j r : ℂ) * u (curvePt d e r) j) (θ, l, s)) +
      (∫ l : ℝ, ∫ s in Ioi (0 : ℝ), (nearDom d ρ₂).indicator
          (fun r => (launchAmp pkg c F z i j (flipS r) : ℂ) *
            u (e (-diagLin d (launchPt r))) j) (θ, l, s)) := by
    filter_upwards [hp_assoc.integral_prod_left.prod_right_ae,
      hn_assoc.integral_prod_left.prod_right_ae] with θ h1 h2
    exact integral_add h1 h2
  rw [integral_congr_ae hsplit_inner,
    integral_add hp_assoc.integral_prod_left.integral_prod_left
      hn_assoc.integral_prod_left.integral_prod_left]
  congr 1
  · have hpa : ∫ y : ℝ × ℝ × ℝ, (nearDom d ρ₂).indicator
        (fun r => (launchAmp pkg c F z i j r : ℂ) * u (curvePt d e r) j) y
        ∂Measure.map (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ))
          (((volume.restrict (Ioo (-π) π)).prod volume).prod (volume.restrict (Ioi (0 : ℝ)))) =
        ∫ x : (ℝ × ℝ) × ℝ, (nearDom d ρ₂).indicator
        (fun r => (launchAmp pkg c F z i j r : ℂ) * u (curvePt d e r) j) (x.1.1, x.1.2, x.2)
        ∂(((volume.restrict (Ioo (-π) π)).prod volume).prod (volume.restrict (Ioi (0 : ℝ)))) :=
      integral_map_equiv (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ))
        (μ := ((volume.restrict (Ioo (-π) π)).prod volume).prod (volume.restrict (Ioi (0 : ℝ))))
        (fun q => (nearDom d ρ₂).indicator
          (fun r => (launchAmp pkg c F z i j r : ℂ) * u (curvePt d e r) j) q)
    rw [← integral_prod _ hp_assoc.integral_prod_left, ← integral_prod _ hp_assoc,
      ← hpa, Measure.prodAssoc_prod, ← LaunchKernelCoV3D.launchVol,
      integral_indicator (LaunchKernelCoV3D.measurableSet_nearDom d ρ₂)]
    simp only [Complex.real_smul]
  · have hpa : ∫ y : ℝ × ℝ × ℝ, (nearDom d ρ₂).indicator
        (fun r => (launchAmp pkg c F z i j (flipS r) : ℂ) *
          u (e (-diagLin d (launchPt r))) j) y
        ∂Measure.map (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ))
          (((volume.restrict (Ioo (-π) π)).prod volume).prod (volume.restrict (Ioi (0 : ℝ)))) =
        ∫ x : (ℝ × ℝ) × ℝ, (nearDom d ρ₂).indicator
        (fun r => (launchAmp pkg c F z i j (flipS r) : ℂ) *
          u (e (-diagLin d (launchPt r))) j) (x.1.1, x.1.2, x.2)
        ∂(((volume.restrict (Ioo (-π) π)).prod volume).prod (volume.restrict (Ioi (0 : ℝ)))) :=
      integral_map_equiv (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ))
        (μ := ((volume.restrict (Ioo (-π) π)).prod volume).prod (volume.restrict (Ioi (0 : ℝ))))
        (fun q => (nearDom d ρ₂).indicator
          (fun r => (launchAmp pkg c F z i j (flipS r) : ℂ) *
            u (e (-diagLin d (launchPt r))) j) q)
    rw [← integral_prod _ hn_assoc.integral_prod_left, ← integral_prod _ hn_assoc,
      ← hpa, Measure.prodAssoc_prod, ← LaunchKernelCoV3D.launchVol,
      integral_indicator (LaunchKernelCoV3D.measurableSet_nearDom d ρ₂)]
    simp only [Complex.real_smul]

end GlobalKernel

end MathlibExt.Analysis.Scattering.NormalCutFlowKernel3D


