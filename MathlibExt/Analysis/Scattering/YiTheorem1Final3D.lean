/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.YiFocusExists3D
public import MathlibExt.Analysis.Scattering.YiCollar3D
public import MathlibExt.Analysis.Scattering.YiTheorem1Extend3D

/-!
# Yi's Theorem 1, (ii) ⇒ (i), for Yi's map `F` (BR3, final join)

PARTIAL. Yi, arXiv 2612.02842, Theorem 1: for two simple metrics on `M` with the same induced
boundary metric, if the boundary Hessian of `R(x, y, ·)` is semidefinite at every critical point
(Yi's condition (ii)), the metrics are isometric by a map fixing the boundary.

`yi_theorem1_yiF` runs the whole chain for the map `F = yiF` built from one boundary point
`p₀ = φ₀ 0` (`YiFocusPoint3D`):
* `F` maps `M°` into `M°` and is `C¹` there (`yi_focus_all`, `yi_focus_contDiffAt`, Prop 3.4);
* the collar estimate at `p₀` (`yi_collar`, Prop 3.3);
* (9), (10), `dc = 0`, `c = 0`, Lemma 2.1, Lemma 2.2, surjectivity and extension
  (`yi_theorem1_full`).

Its conclusion: `F` preserves the boundary distance functions, `dF` is a linear isometry, `F` is
injective and distance-preserving on `M°`, `F '' M° = M°`, and its extension by the identity on
`∂M` is continuous on `M`, fixes `∂M` and is a bijection of `M`.

Open inputs (named): `YiOnMatchedRays` for `F` (Prop 3.2 over all of `Σ`, step 3 of W3b), and
`hint` (a focus point lying in `M` of an interior point is interior). Everything else is a
geometric condition of Yi's setting at `p₀` or on `M` (convexity, connectedness, charts).

This is a machine check of Yi's Theorem 1 under Yi's condition.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D

variable {d : ℕ}

section Final

variable {G1 G2 : Ed d → Ed d →L[ℝ] Ed d} (hG1 : IsCometric G1) (hG2 : IsCometric G2)
  {R : ℝ} (hR : 0 < R)

/-- **Yi's Theorem 1, (ii) ⇒ (i), for `F = yiF`.** -/
theorem yi_theorem1_yiF {U M : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) (hMc : IsCompact M) (hMU : M ⊆ U)
    (hM1 : IsMetricConvexIn hG1 hR U M) (hM2 : IsMetricConvexIn hG2 hR U M)
    {g1 g2 : AnisoMatR d} (hg1 : ∀ x v, (g1 x).mulVec (G1 x v).ofLp = v.ofLp)
    (hg2 : ∀ x v, (g2 x).mulVec (G2 x v).ofLp = v.ofLp)
    (hΩc : IsPreconnected (interior M)) (hS : IsPreconnected (frontier M))
    (hcov : IsChartCovered (frontier M))
    {φ0 : Ed 2 → Ed d} (hφ0 : ContDiff ℝ 3 φ0) (hp0 : φ0 0 ∈ frontier M) {n : Ed d} (hn : n ≠ 0)
    (hcon : ∀ u, ⟪n, fderiv ℝ φ0 0 u⟫ = 0) (hinj : ∀ v, v ≠ 0 → fderiv ℝ φ0 0 v ≠ 0)
    (hnorm : ∀ v, (∀ u, ⟪v, fderiv ℝ φ0 0 u⟫ = 0) → ∃ c : ℝ, v = c • n)
    (hbd : ∀ u, ⟪n, u⟫ = 0 →
      ⟪(cometricEquiv hG1 (φ0 0)).symm u, u⟫ = ⟪(cometricEquiv hG2 (φ0 0)).symm u, u⟫)
    (hin1 : ∀ x ∈ M, x ≠ φ0 0 → 0 < ⟪n, G1 (φ0 0) (metricInitCovector hG1 hR U (φ0 0) x)⟫)
    (hin2 : ∀ y ∈ M, y ≠ φ0 0 → 0 < ⟪n, G2 (φ0 0) (metricInitCovector hG2 hR U (φ0 0) y)⟫)
    (hII : YiCondII hG1 hG2 hR U M φ0 {0})
    (hint : ∀ x ∈ interior M, ∀ s, IsYiFocusTime hG1 hG2 hR U φ0 n x s →
      (metricFlow hG2 hR s (φ0 0, yiLaunch G2 hG1 hR U φ0 n x)).1 ∈ M →
      (metricFlow hG2 hR s (φ0 0, yiLaunch G2 hG1 hR U φ0 n x)).1 ∈ interior M)
    {ν1 ν2 : Ed d} (hν1 : metricHam G1 (φ0 0, ν1) = 1 / 2) (hν2 : metricHam G2 (φ0 0, ν2) = 1 / 2)
    (hcon1 : ∀ u, ⟪ν1, fderiv ℝ φ0 0 u⟫ = 0) (hcon2 : ∀ u, ⟪ν2, fderiv ℝ φ0 0 u⟫ = 0)
    (hν1in : 0 < ⟪n, G1 (φ0 0) ν1⟫) (hν2in : 0 < ⟪n, G2 (φ0 0) ν2⟫)
    (hMray : ∃ τM > 0, ∀ s ∈ Ioc 0 τM,
      (metricFlow hG1 hR s (φ0 0, ν1)).1 ∈ interior M ∧ (metricFlow hG2 hR s (φ0 0, ν2)).1 ∈ M)
    (hcrit : YiOnMatchedRays hG1 hG2 hR U M (yiF hG1 hG2 hR U φ0 n)) :
    let F := yiF hG1 hG2 hR U φ0 n
    (∀ x ∈ interior M, ∀ p ∈ frontier M,
        metricPolarCalib hG2 hR U p (F x) = metricPolarCalib hG1 hR U p x) ∧
      (∀ x ∈ interior M, ∀ α, metricNorm G1 x (ContinuousLinearMap.adjoint (fderiv ℝ F x) α) =
        metricNorm G2 (F x) α) ∧
      (∀ x ∈ interior M, ∀ x' ∈ interior M, x ≠ x' →
        F x ≠ F x' ∧ metricPolarCalib hG2 hR U (F x') (F x) = metricPolarCalib hG1 hR U x' x) ∧
      F '' interior M = interior M ∧ ContinuousOn (yiExtend M F) M ∧
      (∀ p ∈ frontier M, yiExtend M F p = p) ∧ BijOn (yiExtend M F) M M := by
  intro F
  have hp0U : φ0 0 ∈ U := hMU (hMc.isClosed.frontier_subset hp0)
  have hall := yi_focus_all hG1 hG2 hR hU1 hU2 hMc hMU hM2 hΩc hφ0 hp0 hn hcon hinj hnorm hbd
    hin1 hin2 hII hint hν1 hν2 hcon1 hcon2 hν1in hν2in hMray
  have hsm := yi_focus_contDiffAt hG1 hG2 hR hU1 hU2 hMc hMU hM2 hΩc hφ0 hp0 hn hcon hinj hnorm
    hbd hin1 hin2 hII hint hν1 hν2 hcon1 hcon2 hν1in hν2in hMray
  have hF : ∀ x ∈ interior M, F x ∈ interior M := fun x hx => (hall x hx).2.2
  have hFd : ∀ x ∈ interior M, DifferentiableAt ℝ F x := fun x hx =>
    (hsm x hx).differentiableAt (by norm_num)
  obtain ⟨τM, hτM, hMr⟩ := hMray
  have hspan : ∀ ν : Ed d, (∀ u, ⟪ν, fderiv ℝ φ0 0 u⟫ = 0) → ν ∈ Submodule.span ℝ {n} := by
    intro ν hν
    obtain ⟨c, hc⟩ := hnorm ν hν
    exact Submodule.mem_span_singleton.2 ⟨c, hc.symm⟩
  have hcol : YiCollar hG1 hG2 hR U M F (φ0 0) :=
    yi_collar hG1 hG2 hR hU1 hU2 hφ0 (ν1 := fun _ => ν1) (ν2 := fun _ => ν2) contDiff_const
      contDiff_const isCompact_singleton (mem_singleton 0)
      (by rintro w rfl; exact hp0U) (by rintro w rfl; exact hν1) (by rintro w rfl; exact hν2)
      (by rintro w rfl; exact hcon1) (by rintro w rfl; exact hcon2) (by rintro w rfl; exact hinj)
      (by rintro w rfl v; exact hbd _ (hcon v))
      ⟨τM, hτM, fun w hw s hs => by
        obtain rfl := hw; exact ⟨interior_subset (hMr s hs).1, (hMr s hs).2⟩⟩
      ⟨τM, hτM, fun s hs => (hMr s hs).1⟩ hII hn hbd (hspan ν1 hcon1) (hspan ν2 hcon2)
      hν1in hν2in
  exact yi_theorem1_full hG1 hG2 hR hU1 hU2 hMc hMU hM1 hM2 hg1 hg2 hΩc hS hcov hp0 hF hFd hcrit
    hcol

end Final

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
