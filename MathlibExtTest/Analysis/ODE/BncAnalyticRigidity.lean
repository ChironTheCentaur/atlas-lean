/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.BncAnalyticRigidity

@[expose] public section

open MathlibExt.Analysis.ODE.BncGeodesicField MathlibExt.Analysis.ODE.BncJetDetermination
  MathlibExt.Analysis.ODE.BncAnalyticRigidity
open scoped RealInnerProductSpace

namespace MathlibExtTest.Analysis.ODE.BncAnalyticRigidity

/-- Local rigidity for 3D metrics (`V = ℝ²`) with real-analytic boundary normal forms, from data
on a ball of boundary points around `y`. -/
example {H Hh : EuclideanSpace ℝ (Fin 2) → ℝ → (EuclideanSpace ℝ (Fin 2) →L[ℝ]
    EuclideanSpace ℝ (Fin 2))} (hH : IsBncMetric H) (hHh : IsBncMetric Hh)
    {y : EuclideanSpace ℝ (Fin 2)} {δ : ℝ} (hδ : 0 < δ)
    (h0 : ∀ a ∈ Metric.ball y δ, Hh a 0 = H a 0)
    (hconv : ∀ a ∈ Metric.ball y δ, ∀ w, w ≠ 0 → ⟪dNor H a 0 w, w⟫ < 0)
    (hlens : ∀ a ∈ Metric.ball y δ, ∀ w, w ≠ 0 → ReturnTimesAgree H Hh a w)
    (hHa : AnalyticAt ℝ (unc2 H) (y, 0)) (hHha : AnalyticAt ℝ (unc2 Hh) (y, 0)) :
    ∃ r > 0, ∀ a, dist a y < r → ∀ x : ℝ, |x| < r → Hh a x = H a x :=
  eq_near_of_analytic_of_returnTimes hH hHh Metric.isOpen_ball h0 hconv hlens
    (Metric.mem_ball_self hδ) hHa hHha

/-- A flat analytic function of one variable vanishes near `0`: the constant `0`. -/
example : ∀ᶠ x in nhds (0 : ℝ), (fun _ : ℝ => (0 : ℝ)) x = 0 :=
  eventually_eq_zero_of_flat analyticAt_const fun _ => ⟨fun _ => 0, continuousAt_const, by simp⟩

end MathlibExtTest.Analysis.ODE.BncAnalyticRigidity
