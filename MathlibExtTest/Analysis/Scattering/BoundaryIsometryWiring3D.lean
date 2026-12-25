/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoundaryIsometryWiring3D
public import MathlibExt.Analysis.Scattering.BncRigidityWitness3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.BoundaryIsometryWiring3D
open MathlibExt.Analysis.Scattering.BncRigidityWitness3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
  MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
  MathlibExt.Analysis.Scattering.BoundaryRigidity3D
  MathlibExt.Analysis.Scattering.MetricBoundaryDetermination3D
  MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
  MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
  MathlibExt.Analysis.Scattering.SemigeodesicGauge3D
  MathlibExt.Analysis.Scattering.BncCoordinates3D
  MathlibExt.Analysis.Scattering.BncBoundaryDistance3D
  MathlibExt.Analysis.Scattering.BncChartMetric3D
  MathlibExt.Analysis.ODE.BncGeodesicField
  MathlibExt.Analysis.Scattering.BncMetricFlow3D
  MathlibExt.Analysis.Scattering.BncDistanceTransport3D
open scoped RealInnerProductSpace
open Metric Set Filter

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryIsometryWiring3D.exists_localIsometry_of_riemDist_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_localIsometry_of_riemDist_eq

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryIsometryWiring3D.metric_eq_pullQuad_isoMap_of_riemDist_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms metric_eq_pullQuad_isoMap_of_riemDist_eq

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryIsometryWiring3D.fderiv_bncMap_e0_pos' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_bncMap_e0_pos

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryIsometryWiring3D.exists_ball_sign_bncMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_ball_sign_bncMap

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryIsometryWiring3D.inner_eq_of_quad_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inner_eq_of_quad_eq

/-- The witness metric `wg` of `BncRigidityWitness3D` is analytic. -/
lemma analyticAt_wg (x : Ed 3) : AnalyticAt ℝ wg x := by
  have hc : AnalyticAt ℝ (fun z : Ed 3 => wf (z 0)) x :=
    (analyticAt_wf _).comp ((EuclideanSpace.proj (0 : Fin 3) : Ed 3 →L[ℝ] ℝ).analyticAt x)
  have : wg = fun z : Ed 3 => P0 + wf (z 0) • (ContinuousLinearMap.id ℝ (Ed 3) - P0) := rfl
  rw [this]
  exact analyticAt_const.add (hc.smul analyticAt_const)

/-- **Non-vacuity of R4a.** The headline applies to the J9 witness pair `g = ĝ = wg`
(`dx₀² + f(x₀)|dx'|²`, `f(t) = 2 - t/(1+t²)`) at `y = 0`, `R = 1`; every hypothesis is
discharged. Same metric twice: a consistency check only. -/
theorem localIsometry_witness :
    ∃ Ψ : Ed 3 → Ed 3, ∃ V : Set (Ed 3), IsOpen V ∧ emb (0 : V2) 0 ∈ V ∧
      Ψ (emb (0 : V2) 0) = emb (0 : V2) 0 ∧
      (∀ n : ℕ, ∀ z ∈ V, ContDiffAt ℝ n Ψ z) ∧
      (∀ z ∈ V, ∀ u u' : Ed 3, ⟪wg z u, u'⟫ = ⟪wg (Ψ z) (fderiv ℝ Ψ z u), fderiv ℝ Ψ z u'⟫) ∧
      (∀ z ∈ V, z 0 = 0 → Ψ z = z) ∧ (∀ z ∈ V, 0 < z 0 → 0 < (Ψ z) 0) ∧
      (∀ z ∈ V, 0 ≤ z 0 → 0 ≤ (Ψ z) 0) :=
  exists_localIsometry_of_riemDist_eq isCometric_wG isCometric_wG one_pos isCometric_wg
    isCometric_wg wg_comp_wG wg_comp_wG (y := 0)
    (by rw [show emb (0 : V2) 0 = 0 by ext i; fin_cases i <;> simp [emb]]; simp)
    (M := {x : Ed 3 | 0 ≤ x 0}) isOpen_univ (mem_univ _) (by simp)
    ⟨1, one_pos, fun _ _ _ _ => rfl⟩
    ⟨1 / 2, by norm_num, fun a ha w hw => by
      rw [dNor_eq_of_agree chartTan_wg_box ha]; exact wH_convex a w hw⟩
    (fun w hw => by
      rw [dNor_eq_of_agree chartTan_wg_box (by simp : dist (0 : V2) 0 < 1 / 2)]
      exact wH_convex 0 w hw)
    (analyticAt_wg _) (analyticAt_wg _)

/--
info: '_private.MathlibExtTest.Analysis.Scattering.BoundaryIsometryWiring3D.0.localIsometry_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms localIsometry_witness
