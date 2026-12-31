/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.MetricSphereToEuclideanJacobian3D

/-!
# Tests for `MetricSphereToEuclideanJacobian3D` (`BR-11a-5`, rung 1)

Flow homogeneity fires on the Euclidean family; the split, the change of variables and the launch
speed fire together on it with weight `cos t`. Negative control: for `g = 4 ⟪·,·⟫` the launch
weight of `1` integrates to `2` over `(0, 1)`, not `1`, so the speed factor `√(g z ω ω)` cannot be
dropped. Axiom guards.
-/

open MeasureTheory Set Metric Filter Topology
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D
open MathlibExt.Analysis.Scattering.MetricSphereToEuclideanJacobian3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## The Euclidean geodesic family (as in the `GeodesicExpMapKernelSplit3D` test) -/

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

/-! ## Smoke tests -/

/-- Flow homogeneity on the Euclidean family. -/
example (v : E3) (hv : ‖v‖ < 1 / 2) (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    (fun q t => (q.1 + t • q.2, q.2)) ((0 : E3), (2 : ℝ) • v) t =
      scaleVel 2 ((fun q t => (q.1 + t • q.2, q.2)) ((0 : E3), v) (2 * t)) := by
  have h2 : ‖(2 : ℝ) • v‖ < 1 := by rw [norm_smul]; norm_num; linarith
  refine flow_smul euclid_family ?_ ?_ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · rw [mem_ball_zero_iff, Prod.norm_def]; simp; linarith [norm_nonneg v]
  · rw [mem_ball_zero_iff, Prod.norm_def]; simpa using h2

/-- The bounded weight `W(z, ω, t) = cos t`. -/
noncomputable def cosW : E3 × E3 × ℝ → ℝ := fun x => Real.cos x.2.2

lemma euclid_apply (z u w : E3) : euclid z u w = inner ℝ u w := by
  simp [euclid, conformalMetric_apply]

lemma launchWeight_euclid (x : E3 × E3 × ℝ) :
    launchWeight euclid cosW x =
      ‖‖x.2.1‖⁻¹ • x.2.1‖ * Real.cos (‖‖x.2.1‖⁻¹ • x.2.1‖ * x.2.2) := by
  simp only [launchWeight, cosW, euclid_apply, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

lemma launchWeight_euclid_eventually {z ω : E3} (hω : ‖ω‖ = 1) :
    launchWeight euclid cosW =ᶠ[𝓝 (z, ω, (0 : ℝ))] fun x => Real.cos x.2.2 := by
  have h : ∀ᶠ x : E3 × E3 × ℝ in 𝓝 (z, ω, (0 : ℝ)), x.2.1 ≠ 0 :=
    (continuous_snd.fst.continuousAt (x := (z, ω, (0 : ℝ)))).eventually_ne
      (by intro h; change ω = 0 at h; rw [h, norm_zero] at hω; exact zero_ne_one hω)
  filter_upwards [h] with x hx
  rw [launchWeight_euclid, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx),
    one_mul, one_mul]

/-- The split, the change of variables and the launch speed fire on the Euclidean family. -/
example : ∃ V : Set (E3 × E3), IsOpen V ∧ ((0 : E3), (0 : E3)) ∈ V ∧ ∃ ψ : E3 × E3 → E3,
    ∃ ρ > 0, ∀ z ∈ ball (0 : E3) ρ, ∀ f : E3 → ℝ, Measurable f → (∃ m, ∀ y, |f y| ≤ m) →
      ∫ ω : sphere (0 : E3) 1, (∫ s in Ioo 0 (√(euclid z ω ω) * ρ), cosW (z, (ω : E3), s) *
          f (expMap euclid (fun q t => (q.1 + t • q.2, q.2)) (z, s • unitLaunch euclid z ω)))
        ∂(volume : Measure E3).toSphere =
      ∫ y in (fun w => expMap euclid (fun q t => (q.1 + t • q.2, q.2)) (z, w)) '' ball 0 ρ,
        curvedKernel euclid (fun q t => (q.1 + t • q.2, q.2)) (launchWeight euclid cosW) ψ (z, y) *
          f y := by
  obtain ⟨V, hV, h0, ψ, -, -, -, -, -, -, -, -, -, ρ, hρ, h⟩ :=
    exists_curvedKernel_split_cov_launch euclid_family (z₀ := 0) (by simp) (Wl := cosW) (B := 1)
      (fun ω hω => ((by fun_prop : ContDiff ℝ 2 fun x : E3 × E3 × ℝ => Real.cos x.2.2).contDiffAt
        |>.congr_of_eventuallyEq (launchWeight_euclid_eventually hω)))
      (by rw [funext launchWeight_euclid]; fun_prop)
      (fun x => by
        rw [launchWeight_euclid, abs_mul, abs_norm]
        have h1 : ‖‖x.2.1‖⁻¹ • x.2.1‖ ≤ 1 := by
          rw [norm_smul, norm_inv, norm_norm]
          rcases eq_or_ne x.2.1 0 with h | h
          · simp [h]
          · rw [inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]
        exact (mul_le_mul h1 (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans
          (by norm_num))
  exact ⟨V, hV, h0, ψ, ρ, hρ, fun z hz f hf hb => (h z hz).2 f hf hb⟩

/-! ## Negative control: the speed factor `√(g z ω ω)` is load-bearing -/

/-- The doubled Euclidean metric, `g z u w = 4 ⟪u, w⟫`. -/
noncomputable def euclid4 : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ := fun _ => conformalMetric (fun _ => 2) 0

/-- With `g = 4 ⟪·,·⟫` the launch weight of `1` is `2`: the ray integral over `(0, 1)` is `2`. -/
theorem launch_one_eq {ω : E3} (hω : ‖ω‖ = 1) :
    ∫ t in Ioo (0 : ℝ) 1, launchWeight euclid4 (fun _ => 1) ((0 : E3), ω, t) * 1 = 2 := by
  have : ∀ _t, launchWeight euclid4 (fun _ => 1) ((0 : E3), ω, _t) = 2 := fun _ => by
    simp [launchWeight, euclid4, conformalMetric_apply, hω]
  simp [this, integral_const]

/-- Without the speed factor the same ray integral would be `1`. -/
example {ω : E3} (hω : ‖ω‖ = 1) :
    ∫ t in Ioo (0 : ℝ) 1, launchWeight euclid4 (fun _ => 1) ((0 : E3), ω, t) * 1 ≠
      ∫ _ in Ioo (0 : ℝ) 1, (1 : ℝ) * 1 := by
  rw [launch_one_eq hω]; simp

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.MetricSphereToEuclideanJacobian3D.flow_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms flow_smul

/--
info: 'MathlibExt.Analysis.Scattering.MetricSphereToEuclideanJacobian3D.fst_flow_eq_expMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fst_flow_eq_expMap

/--
info: 'MathlibExt.Analysis.Scattering.MetricSphereToEuclideanJacobian3D.integral_Ioo_launch_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_Ioo_launch_eq

/--
info: 'MathlibExt.Analysis.Scattering.MetricSphereToEuclideanJacobian3D.exists_curvedKernel_split_cov_launch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_curvedKernel_split_cov_launch
