/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BncDistanceTransport3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.BncDistanceTransport3D
open MathlibExt.Analysis.Scattering.BncChartMetric3D
open MathlibExt.Analysis.Scattering.BncCoordinates3D
open MathlibExt.Analysis.Scattering.BncBoundaryDistance3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.MetricBoundaryDetermination3D
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.ODE.BncGeodesicField

/--
info: 'MathlibExt.Analysis.Scattering.BncDistanceTransport3D.pb_eq_near_of_analytic_of_riemDist_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pb_eq_near_of_analytic_of_riemDist_eq

/--
info: 'MathlibExt.Analysis.Scattering.BncDistanceTransport3D.exists_orig_bdist' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_orig_bdist

/--
info: 'MathlibExt.Analysis.Scattering.BncDistanceTransport3D.riemDist_pullback_image' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms riemDist_pullback_image

/-- The hypotheses of `exists_orig_bdist` are satisfiable: the Euclidean metric, the upper half
space `M = {x₀ ≥ 0}`, `V = univ`, boundary point `0`, cut-off radius `1`. -/
example : ∃ H : V2 → ℝ → (V2 →L[ℝ] V2), IsBncMetric H ∧ ∃ ρ₀ > 0,
    (∀ a : V2, ∀ t : ℝ, dist a 0 < ρ₀ → |t| < ρ₀ →
      H a t = chartTan (isCometric_flat 3) one_pos (flatCometric 3) a t) ∧
    (∀ a : V2, ∀ t : ℝ, dist a 0 < ρ₀ → |t| < ρ₀ → ∀ u : Ed 3,
      pb (isCometric_flat 3) one_pos (flatCometric 3) (emb a t) u u = quadF (bncMat H) (emb a t) u) ∧
    ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∃ σ > 0, σ ≤ ρ ∧ ∀ a b : V2, dist a 0 < σ → dist b 0 < σ →
      riemDist {x : Ed 3 | 0 ≤ x 0} (clmMetric (flatCometric 3)) (emb a 0) (emb b 0) =
        bdist (halfBox 0 ρ) H a b :=
  exists_orig_bdist (isCometric_flat 3) one_pos (isCometric_flat 3)
    (fun _ => by ext; simp [flatCometric])
    (by rw [show emb 0 0 = 0 by ext i; fin_cases i <;> simp [emb]]; simp)
    isOpen_univ (Set.mem_univ _) (by simp)
