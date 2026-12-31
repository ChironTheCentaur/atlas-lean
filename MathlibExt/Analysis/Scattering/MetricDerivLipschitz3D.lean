/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
public import MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D

/-!
# The derivative of a `C²` metric is Lipschitz on balls

`DerivLipschitz (metricDeriv g) r K` asks for
`|Dg y a b d - Dg x a b d| ≤ K ‖y - x‖ ‖a‖ ‖b‖ ‖d‖` on the closed ball of radius `r`. For a metric
`g` that is `C²` (in particular `C³`) on `ℝ³` such a `K ≥ 0` exists for every `r`: `fderiv g` is
`C¹`, hence locally Lipschitz, hence Lipschitz on the compact ball.

## Main results

* `exists_derivLipschitz_metricDeriv`: for `ContDiff ℝ 2 g` and every `r`, some `K ≥ 0` with
  `DerivLipschitz (metricDeriv g) r K`.
* `exists_derivLipschitz_metricDeriv_of_contDiff_three`: the same from `ContDiff ℝ 3 g`.

## Scope

`K` comes from compactness and is not explicit.
-/

@[expose] public section

open Metric
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3

noncomputable section

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- Instance search does not reach the norm on `E3 →L E3 →L E3 →L ℝ` on its own; these two local
instances (the standard ones) let it. -/
noncomputable local instance instNACGBil : NormedAddCommGroup (E3 →L[ℝ] E3 →L[ℝ] ℝ) :=
  inferInstance

noncomputable local instance instNSBil : NormedSpace ℝ (E3 →L[ℝ] E3 →L[ℝ] ℝ) := inferInstance

namespace MathlibExt.Analysis.Scattering.MetricDerivLipschitz3D

/-- `metricDeriv` is evaluation of `fderiv g`, so its difference is bounded by the difference of
`fderiv g`. -/
theorem abs_metricDeriv_sub_le (g : Form3D) (x y a b d : E3) :
    |metricDeriv g y a b d - metricDeriv g x a b d| ≤
      ‖fderiv ℝ g y - fderiv ℝ g x‖ * ‖a‖ * ‖b‖ * ‖d‖ := by
  rw [metricDeriv_apply, metricDeriv_apply, ← Real.norm_eq_abs]
  have e : fderiv ℝ g y d a b - fderiv ℝ g x d a b = (fderiv ℝ g y - fderiv ℝ g x) d a b := by
    simp
  rw [e]
  calc ‖(fderiv ℝ g y - fderiv ℝ g x) d a b‖
      ≤ ‖(fderiv ℝ g y - fderiv ℝ g x) d a‖ * ‖b‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖(fderiv ℝ g y - fderiv ℝ g x) d‖ * ‖a‖ * ‖b‖ := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖fderiv ℝ g y - fderiv ℝ g x‖ * ‖d‖ * ‖a‖ * ‖b‖ := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ = _ := by ring

/-- **The derivative of a `C²` metric is Lipschitz on every closed ball.** -/
theorem exists_derivLipschitz_metricDeriv {g : Form3D} (hg : ContDiff ℝ 2 g) (r : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ DerivLipschitz (metricDeriv g) r K := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  obtain ⟨K, hK⟩ := (h1.locallyLipschitz.locallyLipschitzOn (s := closedBall (0 : E3) r))
    |>.exists_lipschitzOnWith_of_compact (isCompact_closedBall _ _)
  refine ⟨K, K.2, fun x hx y hy a b d => ?_⟩
  refine (abs_metricDeriv_sub_le g x y a b d).trans ?_
  have := hK.norm_sub_le hy hx
  gcongr

/-- The same from `C³`, the regularity of `SmoothMetric`. -/
theorem exists_derivLipschitz_metricDeriv_of_contDiff_three {g : Form3D} (hg : ContDiff ℝ 3 g)
    (r : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ DerivLipschitz (metricDeriv g) r K :=
  exists_derivLipschitz_metricDeriv (hg.of_le (by norm_num)) r

end MathlibExt.Analysis.Scattering.MetricDerivLipschitz3D
