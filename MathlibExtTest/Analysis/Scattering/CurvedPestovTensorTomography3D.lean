/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.comm_vgrad_geoX' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms comm_vgrad_geoX

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.comm_divV_divH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms comm_divV_divH

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.comm_covX_hgrad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms comm_covX_hgrad

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.geoX_eq_conformalSpray_pushforward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms geoX_eq_conformalSpray_pushforward

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.sum_xi_vgrad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_xi_vgrad

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.sum_xi_hgrad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_xi_hgrad

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.geoX_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms geoX_inner

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.divV_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms divV_smul

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.divH_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms divH_smul

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.pestov_pointwise' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pestov_pointwise

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.weighted_geoX' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weighted_geoX

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.weighted_divH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weighted_divH

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.weighted_divV' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weighted_divV

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.integral_dd_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_dd_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.pestov_integrated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pestov_integrated

/-- The integrated identity, instantiated at the flat metric (`μ = 0`): a statement check. -/
example {u : Phase 3 → ℝ} (hu : ContDiff ℝ 2 u) (hc : HasCompactSupport u) :
    ∫ p, Real.exp (3 * (fun _ : Ed 3 => (0 : ℝ)) p.1) *
      (∑ i, vgrad (geoX (fun _ => 0) u) p i ^ 2 - ∑ i, covX (fun _ => 0) (vgrad u) p i ^ 2 +
        curvForm (fun _ => 0) p.1 p.2 (vgrad u p) - 2 * nsq p.2 * geoX (fun _ => 0) u p ^ 2) = 0 :=
  pestov_integrated contDiff_const hu hc

/-- The `m = 0` theorem is not vacuous on a non-flat metric: it applies to `e^{2x₀}δ`. -/
example {u : Phase 3 → ℝ} (hu : ContDiff ℝ 2 u) (hc : HasCompactSupport u)
    (hf : ∀ q i, vgrad (geoX coord0 u) q i = 0) : ∀ q, geoX coord0 u q = 0 :=
  geoX_eq_zero_of_pestov contDiff_coord0 curvForm_coord0_nonpos hu hc hf

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.geoX_eq_zero_of_pestov' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms geoX_eq_zero_of_pestov

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.curvForm_coord0_nonpos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curvForm_coord0_nonpos

/-! Rung 3: boundary form on a convex domain. -/

/-- The boundary form applies on the unit ball (open, convex, non-empty frontier). -/
example {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ 2 μ) {u : Phase 3 → ℝ} (hu : ContDiff ℝ 2 u)
    (hc : HasCompactSupport u)
    (hb : ∀ x ∈ frontier (Metric.ball (0 : Ed 3) 1), ∀ ξ, u (x, ξ) = 0) :
    ∫ p in Metric.ball (0 : Ed 3) 1 ×ˢ Set.univ, Real.exp (3 * μ p.1) *
      (∑ i, vgrad (geoX μ u) p i ^ 2 - ∑ i, covX μ (vgrad u) p i ^ 2 +
        curvForm μ p.1 p.2 (vgrad u p) - 2 * nsq p.2 * geoX μ u p ^ 2) = 0 :=
  pestov_integrated_convex hμ Metric.isOpen_ball (convex_ball 0 1) hu hc hb

/-- The boundary hypothesis is not vacuous: the unit sphere is the frontier of the unit ball. -/
example : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : Ed 3) ∈
    frontier (Metric.ball (0 : Ed 3) 1) := by
  rw [frontier_ball (0 : Ed 3) one_ne_zero, mem_sphere_zero_iff_norm]
  simp

/-- The convex-domain `m = 0` theorem on the non-flat `K ≤ 0` metric `e^{2x₀}δ`, unit ball. -/
example {u : Phase 3 → ℝ} (hu : ContDiff ℝ 2 u) (hc : HasCompactSupport u)
    (hb : ∀ x ∈ frontier (Metric.ball (0 : Ed 3) 1), ∀ ξ, u (x, ξ) = 0)
    (hf : ∀ q : Phase 3, q.1 ∈ Metric.ball (0 : Ed 3) 1 → ∀ i, vgrad (geoX coord0 u) q i = 0) :
    ∀ q : Phase 3, q.1 ∈ Metric.ball (0 : Ed 3) 1 → geoX coord0 u q = 0 :=
  geoX_eq_zero_of_pestov_convex contDiff_coord0 curvForm_coord0_nonpos Metric.isOpen_ball
    (convex_ball 0 1) hu hc hb hf

/-- The 1D frontier lemma on an open interval. -/
example : frontier (Set.Ioo (-1 : ℝ) 1) ⊆ {sInf (Set.Ioo (-1 : ℝ) 1), sSup (Set.Ioo (-1 : ℝ) 1)} :=
  frontier_subset_of_ordConnected Set.ordConnected_Ioo isOpen_Ioo

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.frontier_subset_of_ordConnected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms frontier_subset_of_ordConnected

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.integral_indicator_deriv_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_indicator_deriv_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.integral_line_indicator_fderiv_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_line_indicator_fderiv_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.setIntegral_fderiv_single_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setIntegral_fderiv_single_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.setIntegral_dd_ex_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setIntegral_dd_ex_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.setIntegral_dd_eξ_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setIntegral_dd_eξ_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.pestov_integrated_convex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pestov_integrated_convex

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.geoX_eq_zero_of_pestov_convex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms geoX_eq_zero_of_pestov_convex
