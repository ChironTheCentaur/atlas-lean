/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricGlobalIsometry3D
public import MathlibExt.Analysis.Scattering.MetricSmallBall3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.MetricGlobalIsometry3D
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.PullbackContinuation
open scoped RealInnerProductSpace
open Metric Set Filter

/--
info: 'MathlibExt.Analysis.Scattering.MetricGlobalIsometry3D.liftL_apply' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms liftL_apply

/--
info: 'MathlibExt.Analysis.Scattering.MetricGlobalIsometry3D.exists_flow_mem_of_small' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_flow_mem_of_small

/--
info: 'MathlibExt.Analysis.Scattering.MetricGlobalIsometry3D.isoMap_eventuallyEq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isoMap_eventuallyEq

/--
info: 'MathlibExt.Analysis.Scattering.MetricGlobalIsometry3D.metric_eq_pullQuad_isoMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms metric_eq_pullQuad_isoMap

/--
info: 'MathlibExt.Analysis.Scattering.MetricGlobalIsometry3D.isoRegion_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isoRegion_eq

lemma flat_comp (x : Ed 3) :
    (flatCometric 3 x).comp (flatCometric 3 x) = ContinuousLinearMap.id ℝ (Ed 3) := by
  ext u; simp [flatCometric]

/-- Non-vacuity: every hypothesis of `metric_eq_pullQuad_isoMap` holds for the flat metric on a
small simple ball around `0` (from `eventually_isMetricSimpleOn_ball`) with `Ψ = id`. -/
example : ∃ δ > 0, ∀ x ∈ isoRegion (isCometric_flat 3) (isCometric_flat 3) one_pos
    (g := flatCometric 3) id 0 (ball 0 δ) (ball 0 1), ∀ u : Ed 3,
      ⟪flatCometric 3 x u, u⟫ = pullQuad (isoMap (isCometric_flat 3) (isCometric_flat 3) one_pos
        (g := flatCometric 3) id 0 (ball 0 δ)) (flatCometric 3) x u := by
  have hev := (eventually_isMetricSimpleOn_ball (isCometric_flat 3) one_pos (p := 0)
    (by simp)).and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))
  obtain ⟨δ, ⟨-, hconj, hconv, T, hNT⟩, hδ⟩ := hev.exists
  have hsub : ball (0 : Ed 3) δ ⊆ closedBall 0 1 :=
    (ball_subset_ball hδ.2.le).trans ball_subset_closedBall
  have hsc : IsSimplyConnected (ball (0 : Ed 3) δ) := by
    have : ContractibleSpace (ball (0 : Ed 3) δ) :=
      (convex_ball (0 : Ed 3) δ).contractibleSpace ⟨0, mem_ball_self hδ.1⟩
    exact (show SimplyConnectedSpace (ball (0 : Ed 3) δ) from inferInstance)
  refine ⟨δ, hδ.1, ?_⟩
  have h := metric_eq_pullQuad_isoMap (isCometric_flat 3) (isCometric_flat 3) one_pos
    (isCometric_flat 3) (isCometric_flat 3) flat_comp flat_comp flat_comp flat_comp isOpen_ball hsub
    hsc hconj hconv hNT analyticOnNhd_const isOpen_ball ball_subset_closedBall analyticOnNhd_const
    (mem_ball_self hδ.1) (Ψ := id) isOpen_univ (mem_univ _) (fun _ _ => contDiff_id.contDiffAt)
    (fun y _ u u' => by simp [flatCometric, fderiv_id]) (by simp)
  exact h.2.2
