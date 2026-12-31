/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
import MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D

/-!
# Tests for `GeodesicExpMapKernelSplit3D` (`BR-11a-2`, rung 1)

Smoke tests (the Taylor formula on `t³`; the Euclidean geodesic family satisfies
`IsGeodesicFamily`, so the inverse exponential map theorem fires on it), a negative control (a
first-order term breaks the quadratic bound that `exists_expG_bound` proves), and axiom guards.
-/

open Set Metric
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## Smoke tests -/

/-- `taylor_two` on `γ t = t³`: `t³ = ∫₀ᵗ (t - u) 6u du`. -/
example (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    t ^ 3 = 0 + t • (3 * 0 ^ 2) + ∫ u in (0 : ℝ)..t, (t - u) • (6 * u) := by
  have h := taylor_two (γ := fun s : ℝ => s ^ 3) (γ' := fun s => 3 * s ^ 2) (A := fun s => 6 * s)
    ht (fun s _ => by simpa using hasDerivAt_pow 3 s)
    (fun s _ => by
      have := (hasDerivAt_pow 2 s).const_mul 3
      convert this using 1; ring)
    (by fun_prop)
  simpa using h

/-- The Euclidean metric, as a constant metric field. -/
noncomputable def euclid : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ := fun _ => conformalMetric (fun _ => 1) 0

lemma euclid_coercive (x : E3) : IsCoercive (euclid x) :=
  ⟨1, one_pos, fun u => by
    simp [euclid, conformalMetric_apply, sq]⟩

set_option maxSynthPendingDepth 2 in
lemma christoffel_euclid (x v : E3) : christoffel euclid (metricDeriv euclid) x v = 0 := by
  rw [christoffel_metricDeriv_eq (euclid_coercive x)]
  have : fderiv ℝ euclid x = 0 := fderiv_const_apply _
  simp [koszulLin, this]

/-- The Euclidean geodesic family `t ↦ (x + t v, v)` on launch data in `ball 0 1`, times in
`(-2, 2)`. -/
lemma euclid_family : IsGeodesicFamily euclid univ (closedBall 0 4) (closedBall 0 3) 1 2
    (fun q t => (q.1 + t • q.2, q.2)) (ball 0 1) where
  isOpen_W := isOpen_univ
  contDiffOn_g := contDiff_const.contDiffOn
  coercive x _ := euclid_coercive x
  isCompact_C := isCompact_closedBall 0 4
  C_subset _ _ := ⟨trivial, trivial⟩
  δ_pos := one_pos
  ball_subset z hz := by
    refine closedBall_subset_closedBall' ?_
    rw [mem_closedBall, dist_zero_right] at hz
    rw [dist_zero_right]; linarith
  isOpen_P := isOpen_ball
  init q _ := by simp
  deriv q _ s _ := by
    have h1 : HasDerivAt (fun t : ℝ => q.1 + t • q.2) q.2 s := by
      simpa using ((hasDerivAt_id s).smul_const q.2).const_add q.1
    have := h1.prodMk (hasDerivAt_const s q.2)
    simpa [geodesicField, christoffel_euclid] using this
  mem q hq s hs := by
    have hq' : ‖q‖ < 1 := by simpa using hq
    have h1 : ‖q.1‖ ≤ ‖q‖ := norm_fst_le q
    have h2 : ‖q.2‖ ≤ ‖q‖ := norm_snd_le q
    have hs' : |s| ≤ 2 := abs_le.2 ⟨hs.1.le, hs.2.le⟩
    rw [mem_closedBall, dist_zero_right]
    refine norm_prod_le_iff.2 ⟨?_, by linarith⟩
    calc ‖q.1 + s • q.2‖ ≤ ‖q.1‖ + |s| * ‖q.2‖ := by
          simpa [norm_smul] using norm_add_le q.1 (s • q.2)
      _ ≤ 3 := by nlinarith [abs_nonneg s, norm_nonneg q.2]
  one_lt := one_lt_two

/-- The inverse exponential map theorem fires on the Euclidean family at `z₀ = 0`. -/
example : ∃ V ∈ nhds ((0 : E3), (0 : E3)), ∃ ψ : E3 × E3 → E3, ∃ Cq, 0 ≤ Cq ∧
    ContDiffOn ℝ 2 ψ V ∧ (∀ y ∈ V, (y.1, ψ y) ∈ ball (0 : E3 × E3) 1 ∧
      expMap euclid (fun q t => (q.1 + t • q.2, q.2)) (y.1, ψ y) = y.2 ∧
      ‖ψ y - (y.2 - y.1)‖ ≤ Cq * ‖y.2 - y.1‖ ^ 2 ∧ ‖ψ y‖ ≤ 2 * ‖y.2 - y.1‖) ∧
      ∃ U ∈ nhds ((0 : E3), (0 : E3)), ∀ p ∈ U,
        (p.1, expMap euclid (fun q t => (q.1 + t • q.2, q.2)) p) ∈ V ∧
        ψ (p.1, expMap euclid (fun q t => (q.1 + t • q.2, q.2)) p) = p.2 :=
  euclid_family.exists_expInv (by simp)

/-! ## Negative control -/

/-- **The quadratic bound is a real restriction.** A first-order term `w ↦ w` admits no bound
`‖w‖ ≤ c ‖w‖²` near `0`, so `exists_expG_bound` (and with it the shear derivative of `expPair`)
says something. -/
example : ¬ ∃ c : ℝ, ∀ w : ℝ, |w| ≤ 1 → |w| ≤ c * |w| ^ 2 := by
  rintro ⟨c, hc⟩
  have hpos : 0 < 1 / (|c| + 2) := by positivity
  have hle : 1 / (|c| + 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [abs_nonneg c]
  have h := hc (1 / (|c| + 2)) (by rw [abs_of_pos hpos]; exact hle)
  rw [abs_of_pos hpos] at h
  have h2 : 1 ≤ c * (1 / (|c| + 2)) := by
    by_contra hh
    rw [not_le] at hh
    nlinarith [mul_pos hpos (sub_pos.2 hh)]
  have h3 : c * (1 / (|c| + 2)) < 1 := by
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith [le_abs_self c]
  linarith

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D.geodesic_taylor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms geodesic_taylor

/--
info: 'MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D.contDiffOn_geodesicG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiffOn_geodesicG

/--
info: 'MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D.exists_christoffel_sq_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_christoffel_sq_bound

/--
info: 'MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D.IsGeodesicFamily.flow_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsGeodesicFamily.flow_zero

/--
info: 'MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D.IsGeodesicFamily.exists_expG_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsGeodesicFamily.exists_expG_bound

/--
info: 'MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D.IsGeodesicFamily.exists_expPair_inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsGeodesicFamily.exists_expPair_inverse

/--
info: 'MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D.IsGeodesicFamily.exists_expInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsGeodesicFamily.exists_expInv
