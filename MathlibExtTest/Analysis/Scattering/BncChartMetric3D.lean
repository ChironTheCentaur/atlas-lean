/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BncChartMetric3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.BncChartMetric3D
open MathlibExt.Analysis.Scattering.BncCoordinates3D
open MathlibExt.Analysis.Scattering.BncBoundaryDistance3D
open MathlibExt.Analysis.Scattering.MetricBoundaryDetermination3D
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.ODE.BncGeodesicField

/--
info: 'MathlibExt.Analysis.Scattering.BncChartMetric3D.exists_bncMetric_of_chart' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_bncMetric_of_chart

/--
info: 'MathlibExt.Analysis.Scattering.BncChartMetric3D.isBncMetric_blendTan' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isBncMetric_blendTan

/--
info: 'MathlibExt.Analysis.Scattering.BncChartMetric3D.inner_chartTan' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inner_chartTan

/-- The hypotheses are satisfiable: the Euclidean metric, boundary point `0`, cut-off radius `1`. -/
example : ∃ H : V2 → ℝ → (V2 →L[ℝ] V2), IsBncMetric H ∧ ∃ ρ > 0, ∀ a : V2, ∀ t : ℝ,
    dist a 0 < ρ → |t| < ρ → ∀ u : Ed 3,
      pb (isCometric_flat 3) one_pos (flatCometric 3) (emb a t) u u =
        quadF (bncMat H) (emb a t) u :=
  exists_bncMetric_of_chart (isCometric_flat 3) one_pos (isCometric_flat 3)
    (fun _ => by ext; simp [flatCometric])
    (by rw [show emb 0 0 = 0 by ext i; fin_cases i <;> simp [emb]]; simp)
