/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.ThinCapChart3D

/-!
# Tests for `ThinCapChart3D`

* `euclid_chart`: the hypotheses of `A5ChartStatement` hold for the Euclidean metric on the shell
  `1 ≤ |x| ≤ 3`, at any `p` with `|p| = 2`, so `a5_chart` is not vacuous there.
* `euclid_frame`: `exists_frame` for the form `2 ⟪·, ·⟫`.
* `chr_euclid`: the Christoffel form of a metric with zero derivative is zero.
-/

open Metric
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.FlatCapLineForm3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.ThinCapChart3D

public section

namespace ThinCapChart3DTest

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem metricDeriv_euclid : metricDeriv euclidG = euclidDg := by
  funext x a b
  ext u
  simp [metricDeriv]

theorem smoothMetric_euclid : SmoothMetric euclidG where
  smooth := contDiff_const
  symm _ u w := real_inner_comm w u
  coercive _ := ⟨1, one_pos, fun u => by
    change 1 * ‖u‖ * ‖u‖ ≤ inner ℝ u u
    rw [real_inner_self_eq_norm_sq]; ring_nf; rfl⟩

/-- **Non-vacuous control**: the hypotheses of `A5ChartStatement` hold for the Euclidean metric. -/
theorem euclid_chart (p : E3) (hp : ‖p‖ = 2) :
    ∃ (e : OpenPartialHomeomorph E3 E3) (g : Form3D) (ρ c₀' C' M' K' : ℝ),
      CapChart euclidG 2 p e g ρ ∧ GoodMetric g ρ (e p) c₀' C' M' K' :=
  a5_chart euclidG 1 3 2 1 1 0 p smoothMetric_euclid one_pos (by norm_num) (by norm_num) hp
    one_pos one_pos le_rfl (by rw [metricDeriv_euclid]; exact collarMetricBounds_euclid 1 3)
    (by norm_num)

/-- A point with `|p| = 2`, so `euclid_chart` has an instance. -/
theorem norm_two_single : ‖(2 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 2 := by
  rw [norm_smul]; simp

theorem euclid_frame : ∃ S : E3 ≃L[ℝ] E3, ∀ a b : E3,
    ((2 : ℝ) • (innerSL ℝ : E3 →L[ℝ] E3 →L[ℝ] ℝ)) (S a) (S b) = inner ℝ a b :=
  exists_frame _ (fun u w => by
      change (2 : ℝ) * inner ℝ u w = 2 * inner ℝ w u; rw [real_inner_comm])
    (fun w hw => by
      change (0 : ℝ) < 2 * inner ℝ w w
      rw [real_inner_self_eq_norm_sq]; have := norm_pos_iff.2 hw; positivity)

theorem chr_euclid (S : E3 ≃L[ℝ] E3) (u a : E3) : chr 0 S u a = 0 := by
  simp [chr_apply, chrFun, chrB]

end ThinCapChart3DTest

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapChart3D.a5_chart' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms a5_chart

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapChart3D.a5_geodesic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms a5_geodesic

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapChart3D.exists_frame' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_frame

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapChart3D.fderiv_gp_self' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_gp_self

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapChart3D.norm_le_of_psi' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_le_of_psi

/-- info: 'ThinCapChart3DTest.euclid_chart' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ThinCapChart3DTest.euclid_chart

end
