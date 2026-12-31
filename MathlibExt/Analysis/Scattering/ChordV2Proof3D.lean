/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ChordHybridKernel3D
public import MathlibExt.Analysis.Scattering.ChordKernelRegProof3D

/-!
# `V2`: the hybrid form is the two-sheet kernel form (`BR-13c-V2`)

The assembly of `VecThinCapHybrid3D.V2Statement`. At a chart point `x` of a small ball around the
cap point, a chart direction `w` with nonzero cap weight has small chart slope, hence (by
`capChart_slope_small`) a global launch of small radial slope, which `LaunchChordsOn` puts on a
chord with exits on `S_R'`. On the window `|u| ≤ √(g x w w) ρt` the chord is `e⁻¹` of the chart
geodesic (`ChordChartPart3D`), the window lies inside the chord (`window_ge`), the chart geodesic
stays in the chart's target, and the pulled field vanishes on the chord outside it
(`pullField_chord_eq_zero`, no re-entry). So the direction identity of `ChordDirection3D` holds
for every direction, the change of variables of `ChordSheetKernel3D` turns the direction integral
into the kernel integral, and `ChordHybridKernel3D` takes the sums out of the outer integral.
The cut amplitudes are measurable and bounded by `ChordKernelRegProof3D.kernelReg`.

## Main results

* `exists_consts`: the window radius `ρt`, the slope `σ'` and the size `ε` of the cap's preimage.
* `dir_eq`: the per-direction identity at one chart point, from those constants.
* `kernel_form`: `HybridKernelForm` on a ball of radius `ρ₁` around the cap point.
* `v2_of_kernelReg`: `KernelRegStatement → V2Statement`.
* `v2 : V2Statement`.

## References and novelty

No mathematical novelty is claimed: writing the localized normal operator of the X-ray transform
in polar coordinates around a point, as a kernel with the Jacobian of the exponential map, is the
standard step of Uhlmann–Vasy (Invent. Math. 2016) and Stefanov–Uhlmann–Vasy (J. Amer. Math. Soc.
29 (2016)). What is new here is the Lean formalization with the explicit constants below.

## The constants

`d = (R' - r_c) / 2`. `ρt < ρ₂` (the `A2` radius), `√Cg ρt ≤ d √c₀` (the window is inside the
chord) and `√Cg ρt / √cg ≤ ρJ / 4` (the chart geodesic stays in `B(e p, ρJ)`). `σ' ≤ σ` and
`ε ≤ min(d, δ, r_c)` are small enough for the no-re-entry bound `2 s / κ + 2 √(r_c ε / κ) < √cg ρt`
with `s = σ' R' / √c₀`. The ball radius `ρ₁` is at most `ρJ / 4` (so `ρ₁ < ρJ`, as the owner
asked), the `capChart_slope_small` radius for `σ'`, `ρ / 2`, the `SmallInvExp` radius for `1`,
`1 / 4`, `ρt / 4`, and `kernelReg`'s `ρ₀` for exit times `≥ d √c₀` near `p`. Then
`h₀ = min(h₀(kernelReg), (s₀ / S)²)`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.CurvedNoReturnChords3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.VecThinCapDefs3D
open MathlibExt.Analysis.Scattering.VecThinCapHybrid3D
open MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.ChordNoReentry3D
open MathlibExt.Analysis.Scattering.ChordLaunchUnique3D
open MathlibExt.Analysis.Scattering.ChordChartPart3D
open MathlibExt.Analysis.Scattering.ChordKernelRegProof3D
open MathlibExt.Analysis.Scattering.ChordWindow3D
open MathlibExt.Analysis.Scattering.MetricSphereToEuclideanJacobian3D
open MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.ChordCapFormKernel3D
open MathlibExt.Analysis.Scattering.ChordAmpMatch3D
open MathlibExt.Analysis.Scattering.CapChartTangency3D

open MathlibExt.Analysis.Scattering.ChordLaunchChart3D
open MathlibExt.Analysis.Scattering.ChordKernelReg3D
open MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D

open MathlibExt.Analysis.Scattering.ChordDirection3D
open MathlibExt.Analysis.Scattering.CurvedRayIntegralToKernelCoV3D
open MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D

open MathlibExt.Analysis.Scattering.ChordSheetKernel3D


open MathlibExt.Analysis.Scattering.ChordHybridKernel3D
open MathlibExt.Analysis.Scattering.ChordChartPart3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.ChordV2Proof3D

/-- The per-direction identity at one chart point, with the window `√(g x w w) ρt`, from the
numeric conditions on the constants. -/
theorem dir_eq (hA5 : A5GeodesicStatement) {G g : Form3D} {DΦ₂ : Weight}
    {r₀ R' c₀ C M r_c ρ cg Cg Mg Kg σ ρJ δ ρ₂ : ℝ} {p : E3} {e : OpenPartialHomeomorph E3 E3}
    {φ : E3 × E3 → ℝ → E3 × E3} {ψ : E3 × E3 → E3} {exitT : E3 → E3 → ℝ}
    (hS : CapSetting G r₀ R' c₀ C M r_c p e g ρ cg Cg Mg Kg)
    {Cf Sf Pf : Set (E3 × E3)} {δf Tf : ℝ} (hF : IsGeodesicFamily g univ Cf Sf δf Tf φ Pf)
    (hD : ContinuousOn (fun q : (E3 × E3) × ℝ => DΦ₂ q.1 q.2) (univ ×ˢ Ici 0))
    (hδ : δ ≤ r_c - r₀)
    (hLC : LaunchChordsOn G (metricDeriv G) (r_c - δ) R' exitT (e.symm '' ball (e p) ρJ) σ)
    {χ : ℝ → ℝ} {S : ℝ} (hcut : SlopeCut χ S) {ρ₁ ρt ε σ' s₀ h : ℝ} {x : E3}
    (hx : x ∈ ball (e p) ρ₁) (hxJ : x ∈ ball (e p) ρJ) (hxt : x ∈ e.target)
    (hP : ∀ v ∈ ball (0 : E3) ρ₂, (x, v) ∈ Pf)
    (hψ : ∀ v ∈ ball (0 : E3) ρ₂, ψ (x, expMap g φ (x, v)) = v)
    (hρt : 0 < ρt) (hρt₂ : ρt < ρ₂) (hupg : ∀ v : E3, g x v v ≤ Cg * ‖v‖ ^ 2)
    (hkt' : ∀ y : E3, ‖y - x‖ ≤ (√cg)⁻¹ * (√Cg * ρt) → y ∈ e.target)
    (hwin : √Cg * ρt ≤ (R' - r_c) / 2 * √c₀)
    (hε : 0 ≤ ε) (hεd : ε ≤ (R' - r_c) / 2) (hεδ : ε ≤ δ) (hεr : ε ≤ r_c)
    (hxp : ‖e.symm x - p‖ ≤ ε) (hσ'0 : 0 ≤ σ') (hσ' : σ' ≤ σ)
    (hslope : ∀ L : E3, |inner ℝ (x + e p) L| ≤ s₀ * ‖L‖ →
      inner ℝ (e.symm x) (fderiv ℝ e.symm x L) ^ 2 ≤
        σ' ^ 2 * ‖e.symm x‖ ^ 2 * ‖fderiv ℝ e.symm x L‖ ^ 2)
    (hNRb : 2 * (σ' * R' / √c₀) / convexConst c₀ C M R' +
      2 * √(r_c * ε / convexConst c₀ C M R') < √cg * ρt)
    (hh : 0 < h) (hSh : S * √h ≤ s₀) {F : E3 → E3} (hFm : Measurable F) {m : ℝ}
    (hFb : ∀ y, ‖F y‖ ≤ m) (hF0 : ∀ y ∉ ball (e p) ρ₁, F y = 0)
    (hsupp : ∀ y ∈ e.source, F (e y) ≠ 0 → ‖y - p‖ ≤ ε) (w : Dir) :
    inner ℝ (F x) (normL G DΦ₂ (chartChordMaps e g φ ψ exitT) e g χ (e p) ρ₁ h x w
        (vecChordTransform G (metricDeriv G) DΦ₂ (r_c - δ) R' (pullField e F) (e.symm x)
          (chartLaunch e g x w))) =
      ∑ i : Fin 3, ∑ j : Fin 3, F x i * (√(g x w w))⁻¹ *
        ((∫ u in Ioo 0 (√(g x w w) * ρt), cutAmp G DΦ₂ e g φ ψ exitT χ (e p) ρ₁ h true i j
              (x, expMap g φ (x, u • launch g x w)) * F (expMap g φ (x, u • launch g x w)) j) +
          ∫ u in Ioo 0 (√(g x w w) * ρt), cutAmp G DΦ₂ e g φ ψ exitT χ (e p) ρ₁ h false i j
              (x, expMap g φ (x, (-u) • launch g x w)) *
            F (expMap g φ (x, (-u) • launch g x w)) j) := by
  have hG := hS.smooth
  have hg : SmoothMetric g := hS.good.toSmoothMetric
  have hcg : 0 < cg := hS.good.c₀_pos
  have hc₀ : 0 < c₀ := hS.c₀_pos
  have hbnd : CollarMetricBounds G (metricDeriv G) (r_c - δ) R' c₀ C M :=
    MathlibExt.Analysis.Scattering.ChordWindow3D.CollarMetricBounds.mono hS.bounds
      (by linarith)
  have hw1 : ‖(w : E3)‖ = 1 := norm_eq_of_mem_sphere w
  have hgw : cg ≤ g x w w := by
    have := hS.good.lower x w; rwa [hw1, one_pow, mul_one] at this
  have hgw' : g x w w ≤ Cg := by
    have := hupg w; rwa [hw1, one_pow, mul_one] at this
  have hsq : 0 < √(g x w w) := Real.sqrt_pos.2 (by linarith)
  set τ := √(g x w w) * ρt with hτdef
  have hτ : 0 < τ := mul_pos hsq hρt
  have hτL : τ * (√(g x w w))⁻¹ < ρ₂ := by
    rw [hτdef, mul_comm (√(g x w w)) ρt, mul_assoc, mul_inv_cancel₀ hsq.ne', mul_one]
    exact hρt₂
  by_cases hcw : capWeight χ (e p) 1 h x w = 0
  · exact inner_normL_eq_of_capWeight hg hcut.even w hψ hτL hcw F
  -- a nonzero weight: the chart slope is small
  have hl : |inner ℝ (x + e p) (w : E3)| ≤ s₀ := by
    have hsh : 0 < √h := Real.sqrt_pos.2 hh
    have hχ : χ (inner ℝ (x + e p) (w : E3) / √h) ≠ 0 := by
      intro h0
      apply hcw
      simp only [capWeight, gaussCut, one_smul, h0, mul_zero]
    have hlt : |inner ℝ (x + e p) (w : E3) / √h| < S := by
      by_contra hc
      exact hχ (hcut.zero _ (not_lt.1 hc))
    rw [abs_div, abs_of_pos hsh, div_lt_iff₀ hsh] at hlt
    linarith
  set L := launch g x w with hLdef
  have hLn : ‖L‖ = (√(g x w w))⁻¹ := by
    rw [hLdef, launch, norm_smul, hw1, mul_one, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hsq)]
  have hLs : |inner ℝ (x + e p) L| ≤ s₀ * ‖L‖ := by
    rw [hLn, hLdef, launch, inner_smul_right, abs_mul, abs_of_pos (inv_pos.2 hsq), mul_comm s₀]
    exact mul_le_mul_of_nonneg_left hl (inv_pos.2 hsq).le
  have hsl := hslope L hLs
  set z := e.symm x with hz
  set v := chartLaunch e g x w with hv
  have hvL : v = fderiv ℝ e.symm x L := rfl
  have hgL : g x L L = 1 := launch_unit hcg (hS.good.lower x) hw1
  have hGv : G z v v = 1 := by rw [hvL, ← hS.chart.isometry x hxt]; exact hgL
  have hsl' : inner ℝ z v ^ 2 ≤ σ ^ 2 * ‖z‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [hvL]
    refine hsl.trans ?_
    have : σ' ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ hσ'0 hσ' 2
    gcongr
  obtain ⟨γ, γ', γ'', T, t₀, hγ, e₁, e₁', ht₀, h0, h0', hex⟩ := hLC z ⟨x, hxJ, rfl⟩ v hGv hsl'
  have hnp := hS.norm_p
  have hzle : ‖z‖ ≤ r_c + ε := by
    have := norm_le_insert' z p; rw [hnp] at this; linarith
  have hzge : r_c - ε ≤ ‖z‖ := by
    have := norm_le_insert' p z; rw [hnp, norm_sub_rev] at this; linarith
  have hlowG : ∀ y ∈ outerShell3D (r_c - δ) R', ∀ u : E3, c₀ * ‖u‖ ^ 2 ≤ G y u u :=
    hbnd.lower
  have hdz : ‖γ t₀‖ ≤ R' - (R' - r_c) / 2 := by rw [h0]; linarith
  obtain ⟨hT1, hT2⟩ := window_ge hc₀ hlowG hγ e₁ e₁' ht₀ hdz
  have hsqC : √(g x w w) ≤ √Cg := Real.sqrt_le_sqrt hgw'
  have hτC : τ ≤ √Cg * ρt := mul_le_mul_of_nonneg_right hsqC hρt.le
  have hw₁ : -T ≤ t₀ - τ := by linarith
  have hw₂ : t₀ + τ ≤ T := by linarith
  -- the chart geodesic stays in the target
  have hkt : ∀ u ∈ Icc (-τ) τ, expMap g φ (x, u • L) ∈ e.target := by
    have hτL' : τ * ‖L‖ < ρ₂ := by rw [hLn]; exact hτL
    obtain ⟨k', hk, -, -⟩ := chart_geodesicOn hg hF hP hτ hτL' hgL
    intro u hu
    have hd := geodesicOn_dist_le hcg hS.good.lower hk (s := 0) ⟨by linarith, hτ.le⟩ hu
    have hρ₂ : 0 < ρ₂ := hρt.trans hρt₂
    have hx0 : expMap g φ (x, (0 : ℝ) • L) = x := by
      rw [zero_smul]; exact expMap_zero hF (hP 0 (mem_ball_self hρ₂))
    simp only [hx0, sub_zero] at hd
    apply hkt'
    refine hd.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Real.sqrt_nonneg _)))
    exact (abs_le.2 ⟨by linarith [hu.1], hu.2⟩).trans hτC
  -- the pulled field vanishes on the chord far from `t₀`
  have hzS : z ∈ outerShell3D (r_c - δ) R' := ⟨by linarith, by linarith⟩
  have hvb : ‖v‖ ≤ 1 / √c₀ := by
    have h1 := hlowG z hzS v
    rw [hGv] at h1
    have hsc : 0 < √c₀ := Real.sqrt_pos.2 hc₀
    rw [le_div_iff₀ hsc]
    have h2 : (‖v‖ * √c₀) ^ 2 ≤ 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc₀.le]; linarith
    exact (pow_le_pow_iff_left₀ (by positivity) zero_le_one two_ne_zero).1 h2
  have hs : |inner ℝ (γ t₀) (γ' t₀)| ≤ σ' * R' / √c₀ := by
    rw [h0, h0']
    have h1 : |inner ℝ z v| ≤ σ' * ‖z‖ * ‖v‖ := by
      have h2 : |inner ℝ z v| ^ 2 ≤ (σ' * ‖z‖ * ‖v‖) ^ 2 := by
        rw [sq_abs, mul_pow, mul_pow, hvL]; exact hsl
      exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) two_ne_zero).1 h2
    refine h1.trans ?_
    have hzR : ‖z‖ ≤ R' := by linarith
    have hR0 : 0 ≤ σ' * R' := mul_nonneg hσ'0 (by linarith [norm_nonneg z])
    calc σ' * ‖z‖ * ‖v‖ ≤ σ' * R' * (1 / √c₀) := by gcongr
      _ = σ' * R' / √c₀ := by ring
  have hτNR : 2 * (σ' * R' / √c₀) / convexConst c₀ C M R' +
      2 * √(r_c * ε / convexConst c₀ C M R') < τ := by
    refine hNRb.trans_le ?_
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hgw) hρt.le
  have hNR := pullField_chord_eq_zero hc₀ hS.C_pos hS.M_nonneg hS.convex
    hbnd hγ hnp hε hεr hsupp ht₀
    (by rw [h0]; exact hxp) hs hτNR
  exact inner_normL_eq hA5 hG hG.smooth.continuous hg hS.chart hF hD hc₀ hS.C_pos hS.M_nonneg
    hS.convex hbnd hcut.even hx hxt w hP hψ hτ hτL hkt hγ e₁ e₁' ht₀
    h0 h0' hex hw₁ hw₂ hFm hFb hF0 hNR

/-- The constants of the window, the slope and the cap's preimage. -/
lemma exists_consts {ρ₂ ρJ Cg cg c₀ R' r_c δ κ σ : ℝ} (hρ₂ : 0 < ρ₂) (hρJ : 0 < ρJ)
    (hCg : 0 < Cg) (hcg : 0 < cg) (hc₀ : 0 < c₀) (hd : 0 < (R' - r_c) / 2) (hδ : 0 < δ)
    (hrc : 0 < r_c) (hR' : 0 < R') (hκ : 0 < κ) (hσ : 0 < σ) :
    ∃ ρt ε σ' : ℝ, 0 < ρt ∧ ρt < ρ₂ ∧ √Cg * ρt ≤ (R' - r_c) / 2 * √c₀ ∧
      (√cg)⁻¹ * (√Cg * ρt) ≤ ρJ / 4 ∧ 0 < σ' ∧ σ' ≤ σ ∧ 0 < ε ∧ ε ≤ (R' - r_c) / 2 ∧
      ε ≤ δ ∧ ε ≤ r_c ∧
      2 * (σ' * R' / √c₀) / κ + 2 * √(r_c * ε / κ) < √cg * ρt := by
  have ha : 0 < √Cg := Real.sqrt_pos.2 hCg
  have hb : 0 < √cg := Real.sqrt_pos.2 hcg
  have hc : 0 < √c₀ := Real.sqrt_pos.2 hc₀
  set ρt := min (ρ₂ / 2) (min ((R' - r_c) / 2 * √c₀ / √Cg) (ρJ * √cg / (4 * √Cg))) with hρtdef
  have hρt : 0 < ρt := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hρt₂ : ρt < ρ₂ := (min_le_left _ _).trans_lt (by linarith)
  have hwin : √Cg * ρt ≤ (R' - r_c) / 2 * √c₀ := by
    have : ρt ≤ (R' - r_c) / 2 * √c₀ / √Cg := (min_le_right _ _).trans (min_le_left _ _)
    calc √Cg * ρt ≤ √Cg * ((R' - r_c) / 2 * √c₀ / √Cg) := by gcongr
      _ = (R' - r_c) / 2 * √c₀ := by field_simp
  have hdist : (√cg)⁻¹ * (√Cg * ρt) ≤ ρJ / 4 := by
    have : ρt ≤ ρJ * √cg / (4 * √Cg) := (min_le_right _ _).trans (min_le_right _ _)
    calc (√cg)⁻¹ * (√Cg * ρt) ≤ (√cg)⁻¹ * (√Cg * (ρJ * √cg / (4 * √Cg))) := by gcongr
      _ = ρJ / 4 := by field_simp
  set K := 2 * R' / (√c₀ * κ) with hKdef
  have hK : 0 < K := by positivity
  set σ' := min σ (√cg * ρt / (4 * K)) with hσ'def
  have hσ'pos : 0 < σ' := lt_min hσ (by positivity)
  have hσ's : 2 * (σ' * R' / √c₀) / κ ≤ √cg * ρt / 4 := by
    have h1 : 2 * (σ' * R' / √c₀) / κ = σ' * K := by
      rw [hKdef]; field_simp
    rw [h1]
    calc σ' * K ≤ √cg * ρt / (4 * K) * K := by gcongr; exact min_le_right _ _
      _ = √cg * ρt / 4 := by field_simp
  set ε := min (min ((R' - r_c) / 2) δ) (min r_c (κ * (√cg * ρt / 4) ^ 2 / (2 * r_c)))
    with hεdef
  have hε : 0 < ε := lt_min (lt_min hd hδ) (lt_min hrc (by positivity))
  refine ⟨ρt, ε, σ', hρt, hρt₂, hwin, hdist, hσ'pos, min_le_left _ _, hε,
    (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
    (min_le_right _ _).trans (min_le_left _ _), ?_⟩
  have hε' : ε ≤ κ * (√cg * ρt / 4) ^ 2 / (2 * r_c) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have h1 : r_c * ε / κ < (√cg * ρt / 4) ^ 2 := by
    rw [div_lt_iff₀ hκ]
    calc r_c * ε ≤ r_c * (κ * (√cg * ρt / 4) ^ 2 / (2 * r_c)) := by gcongr
      _ = (√cg * ρt / 4) ^ 2 * κ / 2 := by field_simp
      _ < (√cg * ρt / 4) ^ 2 * κ := by
          have : 0 < (√cg * ρt / 4) ^ 2 * κ := by positivity
          linarith
  have h2 := (Real.sqrt_lt' (by positivity)).2 h1
  have : 0 < √cg * ρt := by positivity
  linarith

/-- The kernel form on a ball of radius `ρ₁` around the cap point, from the constants. -/
lemma kernel_form (hA5 : A5GeodesicStatement) {G g : Form3D} {DΦ₂ : Weight}
    {r₀ R' c₀ C M r_c ρ cg Cg Mg Kg σ ρJ δ ρ₂ CJ₂ : ℝ} {p : E3} {e : OpenPartialHomeomorph E3 E3}
    {φ : E3 × E3 → ℝ → E3 × E3} {ψ : E3 × E3 → E3} {exitT : E3 → E3 → ℝ}
    (hS : CapSetting G r₀ R' c₀ C M r_c p e g ρ cg Cg Mg Kg)
    {Cf Sf Pf : Set (E3 × E3)} {δf Tf : ℝ} (hF : IsGeodesicFamily g univ Cf Sf δf Tf φ Pf)
    (hAJ : AmpBounds (e p) ρ₂ CJ₂ 1 (fun q => (expJac g φ (q.1, ψ q))⁻¹)) (hCJ₂ : 0 ≤ CJ₂)
    (hP2 : ∀ z ∈ ball (e p) ρ₂, ∀ w ∈ ball (0 : E3) ρ₂,
      (z, w) ∈ Pf ∧ 0 < expJac g φ (z, w) ∧ ψ (z, expMap g φ (z, w)) = w)
    (hψ2 : ∀ z ∈ ball (e p) ρ₂, ∀ y ∈ ball (e p) ρ₂, (z, ψ (z, y)) ∈ Pf ∧
      expMap g φ (z, ψ (z, y)) = y)
    (hJt : ball (e p) ρJ ⊆ e.target)
    (hD : ContinuousOn (fun q : (E3 × E3) × ℝ => DΦ₂ q.1 q.2) (univ ×ˢ Ici 0))
    (hδr : δ ≤ r_c - r₀)
    (hLC : LaunchChordsOn G (metricDeriv G) (r_c - δ) R' exitT (e.symm '' ball (e p) ρJ) σ)
    {ρt ε σ' ρ₁ ρs s₀ ρI ρe : ℝ} (hρt : 0 < ρt) (hρt₂ : ρt < ρ₂)
    (hwin : √Cg * ρt ≤ (R' - r_c) / 2 * √c₀) (hdist : (√cg)⁻¹ * (√Cg * ρt) ≤ ρJ / 4)
    (hσ'pos : 0 < σ') (hσ'σ : σ' ≤ σ) (hε : 0 < ε) (hεd : ε ≤ (R' - r_c) / 2) (hεδ : ε ≤ δ)
    (hεr : ε ≤ r_c)
    (hNRb : 2 * (σ' * R' / √c₀) / convexConst c₀ C M R' +
      2 * √(r_c * ε / convexConst c₀ C M R') < √cg * ρt)
    (hst : ball (e p) ρs ⊆ e.target)
    (hslope : ∀ x ∈ ball (e p) ρs, ∀ w : E3, |inner ℝ (x + e p) w| ≤ s₀ * ‖w‖ →
      inner ℝ (e.symm x) (fderiv ℝ e.symm x w) ^ 2 ≤
        σ' ^ 2 * ‖e.symm x‖ ^ 2 * ‖fderiv ℝ e.symm x w‖ ^ 2)
    (hnear : ∀ y, dist y (e p) < ρe → ‖e.symm y - p‖ ≤ ε)
    (hI : ∀ q : E3 × E3, q.1 ∈ ball (e p) ρI → q.2 ∈ ball (e p) ρI →
      ContDiffAt ℝ 1 ψ q ∧ ‖ψ q - (q.2 - q.1)‖ ≤ 1 * ‖q.2 - q.1‖ ^ 2 ∧
      ‖fderiv ℝ ψ q - (ContinuousLinearMap.snd ℝ E3 E3 - ContinuousLinearMap.fst ℝ E3 E3)‖ ≤
        1 * ‖q.2 - q.1‖)
    (hρ₁ : 0 < ρ₁) (hρ₁J : ρ₁ ≤ ρJ / 4) (hρ₁s : ρ₁ ≤ ρs) (hρ₁ρ : ρ₁ ≤ ρ / 2) (hρ₁I : ρ₁ ≤ ρI)
    (hρ₁q : ρ₁ ≤ 1 / 4) (hρ₁t : ρ₁ ≤ ρt / 4) (hρ₁e : ρ₁ ≤ ρe) (hρ₁₂ : ρ₁ ≤ ρ₂)
    {χ : ℝ → ℝ} {S η : ℝ} (hcut : SlopeCut χ S)
    (hcap : lensCap (e p) 1 ρ η ⊆ ball (e p) ρ₁) {h₁ B : ℝ} (hh₁ : 0 < h₁) (hs₀ : 0 < s₀)
    (hB : ∀ h ∈ Ioo 0 h₁, ∀ (b : Bool) (i j : Fin 3),
        Measurable (cutAmp G DΦ₂ e g φ ψ exitT χ (e p) ρ₁ h b i j) ∧
        ∀ q, |cutAmp G DΦ₂ e g φ ψ exitT χ (e p) ρ₁ h b i j q| ≤ B) :
    HybridKernelForm G (metricDeriv G) DΦ₂ (r_c - δ) R' e g (e p) ρ η χ
      (normL G DΦ₂ (chartChordMaps e g φ ψ exitT) e g χ (e p) ρ₁) ψ
      (fun q => (expJac g φ (q.1, ψ q))⁻¹) (chartAmp G DΦ₂ (chartChordMaps e g φ ψ exitT) e) := by
  have hρ : 0 < ρ := hS.good.ρ_pos
  have hnx₁ : ‖e p‖ = ρ := hS.good.norm_x₁
  have hb : 0 < √cg := Real.sqrt_pos.2 hS.good.c₀_pos
  have hsub₂ : ball (e p) ρ₁ ⊆ ball (e p) ρ₂ := ball_subset_ball hρ₁₂
  have hsubI : ball (e p) ρ₁ ⊆ ball (e p) ρI := ball_subset_ball hρ₁I
  have hdq : ∀ y z, y ∈ ball (e p) ρ₁ → z ∈ ball (e p) ρ₁ → ‖z - y‖ < 2 * ρ₁ := by
    intro y z hy hz
    rw [mem_ball_iff_norm] at hy hz
    have := norm_sub_le_norm_sub_add_norm_sub z (e p) y
    rw [norm_sub_rev (e p) y] at this
    linarith
  have hSp := hcut.pos
  refine ⟨min h₁ ((s₀ / S) ^ 2), lt_min hh₁ (by positivity), ?_⟩
  rintro h ⟨hh0, hh⟩ F hFm ⟨m, hFb⟩ hFl
  have hhK : h < h₁ := hh.trans_le (min_le_left _ _)
  have hhS : h < (s₀ / S) ^ 2 := hh.trans_le (min_le_right _ _)
  have hSh : S * √h ≤ s₀ := by
    have h1 : √h < s₀ / S := by
      have := Real.sqrt_lt_sqrt hh0.le hhS
      rwa [Real.sqrt_sq (by positivity)] at this
    rw [lt_div_iff₀ hSp] at h1
    linarith
  have hAB := hB h ⟨hh0, hhK⟩
  have hF0 : ∀ y ∉ ball (e p) ρ₁, F y = 0 := fun y hy => hFl y fun h' => hy (hcap h')
  have hsupp : ∀ y ∈ e.source, F (e y) ≠ 0 → ‖y - p‖ ≤ ε := by
    intro y hy hFy
    have hyb : e y ∈ ball (e p) ρ₁ := by
      by_contra hc'; exact hFy (hF0 _ hc')
    have := hnear (e y) (lt_of_lt_of_le hyb hρ₁e)
    rwa [e.left_inv hy] at this
  have hψx : ∀ x ∈ ball (e p) ρ₁, ψ (x, x) = 0 := by
    intro x hx
    have := (hI (x, x) (hsubI hx) (hsubI hx)).2.1
    simpa using this
  have hψb : ∀ q : E3 × E3, q.1 ∈ ball (e p) ρ₁ → q.2 ∈ ball (e p) ρ₁ →
      ‖ψ q - (q.2 - q.1)‖ ≤ ‖q.2 - q.1‖ / 2 := by
    intro q h1 h2
    have h3 := (hI q (hsubI h1) (hsubI h2)).2.1
    have h4 := hdq _ _ h1 h2
    have h5 : ‖q.2 - q.1‖ ^ 2 ≤ ‖q.2 - q.1‖ / 2 := by
      have : ‖q.2 - q.1‖ ≤ 1 / 2 := by linarith
      nlinarith [norm_nonneg (q.2 - q.1)]
    linarith
  refine hybridCapForm_eq (J := fun q => (expJac g φ (q.1, ψ q))⁻¹) (x₁ := e p) (ρ₁ := ρ₁)
    (h := h) (r_in := r_c - δ) (R := R') hFm hFb hF0 (fun b i j => (hAB b i j).1)
    (fun b i j q => (hAB b i j).2 q)
    (fun q hq => ((hI q (hsubI hq.1) (hsubI hq.2.1)).1.continuousAt).continuousWithinAt)
    (fun q hq => (hAJ.smooth q (hsub₂ hq.1) (hsub₂ hq.2.1) hq.2.2).continuousAt.continuousWithinAt)
    ?_ (CJ := 1 + CJ₂ * (2 * ρ₁)) (by positivity) ?_ hψx ?_
  · intro q hq
    have h1 := hψb q hq.1 hq.2.1
    have h2 := norm_le_insert' (q.2 - q.1) (ψ q)
    rw [norm_sub_rev (q.2 - q.1) (ψ q)] at h2
    linarith
  · intro q hq
    have h1 := hAJ.sub_le q (hsub₂ hq.1) (hsub₂ hq.2.1)
    have h2 := hdq _ _ hq.1 hq.2.1
    have h3 := abs_sub_abs_le_abs_sub ((expJac g φ (q.1, ψ q))⁻¹) 1
    rw [abs_one] at h3
    have : CJ₂ * ‖q.2 - q.1‖ ≤ CJ₂ * (2 * ρ₁) := mul_le_mul_of_nonneg_left h2.le hCJ₂
    linarith
  · intro x hx
    have hx₂ : x ∈ ball (e p) ρ₂ := hsub₂ hx
    have hxs : x ∈ ball (e p) ρs := ball_subset_ball hρ₁s hx
    have hxt : x ∈ e.target := hst hxs
    have hxJ : x ∈ ball (e p) ρJ := ball_subset_ball (by linarith) hx
    have hP : ∀ v ∈ ball (0 : E3) ρ₂, (x, v) ∈ Pf := fun v hv => (hP2 x hx₂ v hv).1
    have hψ : ∀ v ∈ ball (0 : E3) ρ₂, ψ (x, expMap g φ (x, v)) = v :=
      fun v hv => (hP2 x hx₂ v hv).2.2
    have hupg : ∀ v : E3, g x v v ≤ Cg * ‖v‖ ^ 2 := by
      have hxr : x ∈ outerShell3D (ρ / 2) (2 * ρ) := by
        rw [mem_ball_iff_norm] at hx
        have h1 := norm_le_insert' x (e p)
        have h2 := norm_le_insert' (e p) x
        rw [hnx₁] at h1 h2; rw [norm_sub_rev] at h2
        exact ⟨by linarith, by linarith⟩
      exact hS.good.bounds.upper x hxr
    have hkt' : ∀ y : E3, ‖y - x‖ ≤ (√cg)⁻¹ * (√Cg * ρt) → y ∈ e.target := by
      intro y hy
      apply hJt
      rw [mem_ball_iff_norm] at hx ⊢
      have := norm_sub_le_norm_sub_add_norm_sub y x (e p)
      linarith
    have hxp : ‖e.symm x - p‖ ≤ ε := hnear x (lt_of_lt_of_le hx hρ₁e)
    have hsubx : ∀ y ∈ ball (e p) ρ₁, ψ (x, y) ∈ ball (0 : E3) ρt ∧
        expMap g φ (x, ψ (x, y)) = y := by
      intro y hy
      refine ⟨?_, (hψ2 x hx₂ y (hsub₂ hy)).2⟩
      have h1 := hψb (x, y) hx hy
      have h2 := hdq _ _ hx hy
      have h3 := norm_le_insert' (ψ (x, y)) (y - x)
      rw [mem_ball_zero_iff]
      simp only at h1 h2
      linarith
    exact direction_integral_eq hS.good.toSmoothMetric hρt
      (fun w hw => (hasFDerivAt_expMap_snd hF (p := (x, w))
        (hP w (ball_subset_ball hρt₂.le hw))).differentiableAt)
      (fun w hw => (hP2 x hx₂ w (ball_subset_ball hρt₂.le hw)).2.1)
      (fun w hw => hψ w (ball_subset_ball hρt₂.le hw)) hb
      (fun u hu => Real.sqrt_le_sqrt (by
        have := hS.good.lower x u; rwa [hu, one_pow, mul_one] at this))
      hx hsubx (hψx x hx) (fun b i j => (hAB b i j).1) (fun b i j q => (hAB b i j).2 q) hFm hFb
      hF0 fun w => dir_eq hA5 hS hF hD hδr hLC hcut hx hxJ hxt hP hψ hρt hρt₂ hupg hkt' hwin
        hε.le hεd hεδ hεr hxp hσ'pos.le hσ'σ (hslope x hxs) hNRb hh0 hSh hFm hFb hF0 hsupp w

/-- **`V2`**, from the regularity of the cut amplitudes. -/
theorem v2_of_kernelReg (hKR : KernelRegStatement) : V2Statement := by
  intro hA5 G DΦ₂ r₀ R' c₀ C M r_c ρ cg Cg Mg Kg σ ρJ δ ρ₂ CJ₂ p e g φ ψ exitT hS hA2 hσ hρJ hρJ₂
    hJt hδ hδr hLC hD hU hexc
  obtain ⟨Cf, Sf, Pf, δf, Tf, hF, hρ₂, hCJ₂, hSI, hAJ, hP2, hψ2⟩ := id hA2
  have hc₀ : 0 < c₀ := hS.c₀_pos
  have hρ : 0 < ρ := hS.good.ρ_pos
  have hrc : 0 < r_c := hS.r₀_pos.trans hS.r₀_lt
  have hd : 0 < (R' - r_c) / 2 := by linarith [hS.lt_R']
  have hκ : 0 < convexConst c₀ C M R' := div_pos (by linarith [hS.convex]) hS.C_pos
  obtain ⟨ρt, ε, σ', hρt, hρt₂, hwin, hdist, hσ'pos, hσ'σ, hε, hεd, hεδ, hεr, hNRb⟩ :=
    exists_consts hρ₂ hρJ hS.good.C_pos hS.good.c₀_pos hc₀ hd hδ hrc
      (hrc.trans hS.lt_R') hκ hσ
  obtain ⟨ρs, hρs, s₀, hs₀, hst, hslope⟩ :=
    capChart_slope_small hS.chart hrc hS.norm_p hρ hS.good.norm_x₁ hσ'pos
  obtain ⟨ρe, hρe, hce⟩ :=
    Metric.continuousAt_iff.1 (e.continuousAt_symm (e.map_source hS.chart.mem)) ε hε
  have hep : e.symm (e p) = p := e.left_inv hS.chart.mem
  have hnear : ∀ y, dist y (e p) < ρe → ‖e.symm y - p‖ ≤ ε := fun y hy => by
    have := hce hy; rw [hep, dist_eq_norm] at this; exact this.le
  obtain ⟨ρI, hρI, hI⟩ := hSI 1 one_pos
  have hlowG : ∀ y ∈ outerShell3D (r_c - δ) R', ∀ u : E3, c₀ * ‖u‖ ^ 2 ≤ G y u u :=
    (MathlibExt.Analysis.Scattering.ChordWindow3D.CollarMetricBounds.mono hS.bounds
      (by linarith)).lower
  have hexit : ∀ q ∈ smallLaunches G (e.symm '' ball (e p) (min ρe ρJ)) σ,
      (R' - r_c) / 2 * √c₀ ≤ exitT q.1 q.2 := by
    intro q hq
    obtain ⟨⟨y, hy, hyq⟩, hq2, hq3⟩ := hq
    have hyp := hnear y (lt_of_lt_of_le hy (min_le_left _ _))
    rw [hyq] at hyp
    have hq1 : ‖q.1‖ ≤ R' - (R' - r_c) / 2 := by
      have := norm_le_insert' q.1 p; rw [hS.norm_p] at this; linarith
    exact exitT_ge hc₀ hlowG hLC
      ⟨⟨y, ball_subset_ball (min_le_right _ _) hy, hyq⟩, hq2, hq3⟩ hq1
  obtain ⟨ρ₀, hρ₀, hρ₀m, hKR'⟩ := hKR G DΦ₂ r₀ R' c₀ C M r_c ρ cg Cg Mg Kg σ ρJ ρ₂ CJ₂
    (min ρe ρJ) ((R' - r_c) / 2 * √c₀) p e g φ ψ exitT hS hA2 hσ hρJ hρJ₂ hJt hD hU hexc
    (lt_min hρe hρJ) (min_le_right _ _) (by positivity) hexit
  set ρ₁ := min (min ρ₀ (ρJ / 4)) (min (min ρs (ρ / 2)) (min ρI (min (1 / 4) (ρt / 4))))
    with hρ₁def
  have hρ₁ : 0 < ρ₁ := lt_min (lt_min hρ₀ (by positivity))
    (lt_min (lt_min hρs (by positivity)) (lt_min hρI (lt_min (by norm_num) (by positivity))))
  have hρ₁0 : ρ₁ ≤ ρ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hρ₁J : ρ₁ ≤ ρJ / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hsub₂ : ball (e p) ρ₁ ⊆ ball (e p) ρ₂ := ball_subset_ball (by linarith)
  refine ⟨fun q => (expJac g φ (q.1, ψ q))⁻¹, ρ₁, CJ₂, hρ₁, by linarith, hCJ₂,
    ⟨fun q h1 h2 h3 => hAJ.smooth q (hsub₂ h1) (hsub₂ h2) h3,
      fun q h1 h2 => hAJ.sub_le q (hsub₂ h1) (hsub₂ h2),
      fun q h1 h2 h3 => hAJ.deriv_le q (hsub₂ h1) (hsub₂ h2) h3⟩, ?_⟩
  intro χ S η hcut hη hηρ hcap
  obtain ⟨h₁, hh₁, B, hB⟩ := hKR' ρ₁ ⟨hρ₁, hρ₁0⟩ χ S hcut
  exact kernel_form hA5 hS hF hAJ hCJ₂ hP2 hψ2 hJt hD hδr hLC hρt hρt₂ hwin hdist hσ'pos hσ'σ hε
    hεd hεδ hεr hNRb hst hslope hnear hI hρ₁ hρ₁J
    ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _))))
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _))))
    (hρ₁0.trans (hρ₀m.trans (min_le_left _ _))) (by linarith) hcut hcap hh₁ hs₀ hB

/-- **`V2` holds.** -/
theorem v2 : V2Statement :=
  v2_of_kernelReg kernelReg

end MathlibExt.Analysis.Scattering.ChordV2Proof3D

