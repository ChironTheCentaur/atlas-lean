/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.GeodesicFlowSmoothDependence3D

/-!
# Tests for `GeodesicFlowSmoothDependence3D` (FLOW-CN)

A smoke test (the `C^∞` flow theorem fires on the Euclidean metric on all of phase space and all
times, with no compact set), a finite-order instance (`C⁵` from a `C⁶` metric, beyond the old
`C²` ceiling), a negative control (coercivity is load-bearing), and axiom guards.
-/

@[expose] public section

open Set Metric
open scoped ContDiff
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.GeodesicFlowSmoothDependence3D

namespace MathlibExtTest.Analysis.Scattering.GeodesicFlowSmoothDependence3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The Euclidean metric, as a constant metric field. -/
noncomputable def euclid : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  fun _ => conformalMetric (fun _ => 1) 0

lemma euclid_coercive (x : E3) : IsCoercive (euclid x) :=
  ⟨1, one_pos, fun u => by
    simp [euclid, conformalMetric_apply, sq]⟩

set_option maxSynthPendingDepth 2 in
lemma christoffel_euclid (x v : E3) : christoffel euclid (metricDeriv euclid) x v = 0 := by
  rw [christoffel_metricDeriv_eq (euclid_coercive x)]
  have : fderiv ℝ euclid x = 0 := fderiv_const_apply _
  simp [koszulLin, this]

/-- The straight-line phase curves `t ↦ (x + t v, v)` solve the Euclidean geodesic equation. -/
lemma line_hasDerivAt (q : E3 × E3) (s : ℝ) :
    HasDerivAt (fun t : ℝ => (q.1 + t • q.2, q.2))
      (geodesicField euclid (metricDeriv euclid) (q.1 + s • q.2, q.2)) s := by
  have h1 : HasDerivAt (fun t : ℝ => q.1 + t • q.2) q.2 s := by
    simpa using ((hasDerivAt_id s).smul_const q.2).const_add q.1
  have := h1.prodMk (hasDerivAt_const s q.2)
  simpa [geodesicField, christoffel_euclid] using this

/-! ## Smoke test: `C^∞`, all of phase space, all times -/

/-- The `C^∞` theorem fires on the Euclidean metric with `P = univ`, `J = univ`: no compact set
and no `δ`-ball condition is needed. -/
example : ContDiffOn ℝ ∞ (fun z : (E3 × E3) × ℝ => (z.1.1 + z.2 • z.1.2, z.1.2))
    (univ ×ˢ univ) :=
  contDiffOn_geodesic_flow_smooth (g := euclid) (φ := fun q t => (q.1 + t • q.2, q.2))
    isOpen_univ contDiff_const.contDiffOn (fun x _ => euclid_coercive x) isOpen_univ isOpen_univ
    ordConnected_univ (mem_univ 0) (fun q _ => by simp) (fun q _ s _ => line_hasDerivAt q s)
    (fun _ _ _ _ => mem_univ _)

/-! ## Finite order beyond the old ceiling -/

/-- A `C⁶` metric gives a `C⁵` flow (the `C²` file stops at order `2`). -/
example : ContDiffOn ℝ 5 (fun z : (E3 × E3) × ℝ => (z.1.1 + z.2 • z.1.2, z.1.2))
    (ball 0 1 ×ˢ Ioo (-1) 1) :=
  contDiffOn_geodesic_flow_of_le (n := 5) (by norm_num) (g := euclid)
    (φ := fun q t => (q.1 + t • q.2, q.2)) isOpen_univ contDiff_const.contDiffOn
    (fun x _ => euclid_coercive x) isOpen_ball isOpen_Ioo ordConnected_Ioo
    (by norm_num) (fun q _ => by simp) (fun q _ s _ => line_hasDerivAt q s)
    (fun _ _ _ _ => mem_univ _)

/-! ## Negative control -/

/-- **Coercivity is load-bearing.** The zero metric is smooth but not coercive, so the theorems do
not apply to it. -/
example : ¬ IsCoercive (0 : E3 →L[ℝ] E3 →L[ℝ] ℝ) := by
  rintro ⟨C, hC, h⟩
  have := h (EuclideanSpace.single 0 1)
  simp at this
  linarith

/-! ## Axiom guards -/

/--
info: 'ODE.contDiffOn_solutions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ODE.contDiffOn_solutions

/--
info:
'MathlibExt.Analysis.Scattering.GeodesicFlowSmoothDependence3D.contDiffOn_christoffel_of_le'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contDiffOn_christoffel_of_le

/--
info:
'MathlibExt.Analysis.Scattering.GeodesicFlowSmoothDependence3D.contDiffOn_geodesicField_of_le'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contDiffOn_geodesicField_of_le

/--
info:
'MathlibExt.Analysis.Scattering.GeodesicFlowSmoothDependence3D.contDiffOn_geodesic_flow_of_le'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contDiffOn_geodesic_flow_of_le

/--
info:
'MathlibExt.Analysis.Scattering.GeodesicFlowSmoothDependence3D.contDiffOn_geodesic_flow_smooth'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contDiffOn_geodesic_flow_smooth

end MathlibExtTest.Analysis.Scattering.GeodesicFlowSmoothDependence3D
