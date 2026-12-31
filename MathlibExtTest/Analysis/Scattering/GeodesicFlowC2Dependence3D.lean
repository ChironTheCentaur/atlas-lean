/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
import MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D

/-!
# Tests for `GeodesicFlowC2Dependence3D` (`BR-11a-1`)

A smoke test (the geodesic flow theorem fires on the Euclidean metric, whose geodesic flow is
`((x, v), t) ↦ (x + t v, v)`), a negative control (coercivity is load-bearing: the zero metric is
not coercive), and axiom guards.
-/

open Set Metric
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The Euclidean metric, as a constant metric field. -/
private noncomputable def euclid : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  fun _ => conformalMetric (fun _ => 1) 0

private lemma euclid_coercive (x : E3) : IsCoercive (euclid x) :=
  ⟨1, one_pos, fun u => by
    simp [euclid, conformalMetric_apply, sq]⟩

set_option maxSynthPendingDepth 2 in
private lemma christoffel_euclid (x v : E3) : christoffel euclid (metricDeriv euclid) x v = 0 := by
  rw [christoffel_metricDeriv_eq (euclid_coercive x)]
  have : fderiv ℝ euclid x = 0 := fderiv_const_apply _
  simp [koszulLin, this]

/-! ## Smoke test -/

/-- The geodesic flow theorem fires on the Euclidean metric: launch data in `ball 0 1`, times in
`(-1, 1)`, phase curves `t ↦ (x + t v, v)`. -/
example : ContDiffOn ℝ 2 (fun z : (E3 × E3) × ℝ => (z.1.1 + z.2 • z.1.2, z.1.2))
    (ball 0 1 ×ˢ Ioo (-1) 1) := by
  refine contDiffOn_geodesic_flow (g := euclid) (φ := fun q t => (q.1 + t • q.2, q.2))
    (S := closedBall 0 2) (C := closedBall 0 3) isOpen_univ contDiff_const.contDiffOn
    (fun x _ => euclid_coercive x) (isCompact_closedBall 0 3) (fun z _ => ⟨trivial, trivial⟩)
    one_pos ?_ isOpen_ball ?_ ?_ ?_
  · intro z hz
    refine closedBall_subset_closedBall' ?_
    rw [mem_closedBall, dist_zero_right] at hz
    rw [dist_zero_right]; linarith
  · intro q _; simp
  · intro q _ s _
    have h1 : HasDerivAt (fun t : ℝ => q.1 + t • q.2) q.2 s := by
      simpa using ((hasDerivAt_id s).smul_const q.2).const_add q.1
    have := h1.prodMk (hasDerivAt_const s q.2)
    simpa [geodesicField, christoffel_euclid] using this
  · intro q hq s hs
    have hq' : ‖q‖ < 1 := by simpa using hq
    have h1 : ‖q.1‖ ≤ ‖q‖ := norm_fst_le q
    have h2 : ‖q.2‖ ≤ ‖q‖ := norm_snd_le q
    have hs' : |s| ≤ 1 := abs_le.2 ⟨hs.1.le, hs.2.le⟩
    rw [mem_closedBall, dist_zero_right]
    refine norm_prod_le_iff.2 ⟨?_, by linarith⟩
    calc ‖q.1 + s • q.2‖ ≤ ‖q.1‖ + |s| * ‖q.2‖ := by
          simpa [norm_smul] using norm_add_le q.1 (s • q.2)
      _ ≤ 2 := by nlinarith [abs_nonneg s, norm_nonneg q.2]

/-! ## Negative control -/

/-- **Coercivity is load-bearing.** The zero metric is `C³` but not coercive, so the theorems do
not apply to it. -/
example : ¬ IsCoercive (0 : E3 →L[ℝ] E3 →L[ℝ] ℝ) := by
  rintro ⟨C, hC, h⟩
  have := h (EuclideanSpace.single 0 1)
  simp at this
  linarith

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D.christoffel_metricDeriv_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms christoffel_metricDeriv_eq

/--
info: 'MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D.contDiffOn_christoffel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiffOn_christoffel

/--
info: 'MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D.contDiffOn_geodesic_flow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiffOn_geodesic_flow
