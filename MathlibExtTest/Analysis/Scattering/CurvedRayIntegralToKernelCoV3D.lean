/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CurvedRayIntegralToKernelCoV3D

/-!
# Tests for `CurvedRayIntegralToKernelCoV3D` (`BR-11a-4`)

The split with the change of variables fires on the Euclidean family with the bounded weight
`cos t`. Polar coordinates give `∫_{B_1} 1 = ∫_{S²} ∫_0^1 t² dt dω`. Negative control: without the
radial density `t²`, the sphere-ray integral of `1` over `(0, 1)` is `3 |B_1|`, not `|B_1|`, so
the weight `|w|⁻²` of the kernel cannot be dropped. Axiom guards.
-/

open MeasureTheory Set Metric Filter Topology
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D
open MathlibExt.Analysis.Scattering.CurvedRayIntegralToKernelCoV3D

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

/-- The bounded weight `W(z, ω, t) = cos t`. -/
noncomputable def cosWeight : E3 × E3 × ℝ → ℝ := fun x => Real.cos x.2.2

/-- The split and the change of variables fire on the Euclidean family with weight `cos t`. -/
example : ∃ V : Set (E3 × E3), IsOpen V ∧ ((0 : E3), (0 : E3)) ∈ V ∧ ∃ ψ : E3 × E3 → E3,
    ∃ ρ > 0, ∀ z ∈ ball (0 : E3) ρ, ∀ f : E3 → ℝ, Measurable f → (∃ m, ∀ y, |f y| ≤ m) →
      ∫ ω : sphere (0 : E3) 1, (∫ t in Ioo 0 ρ, cosWeight (z, (ω : E3), t) *
          f (expMap euclid (fun q t => (q.1 + t • q.2, q.2)) (z, t • ω)))
        ∂(volume : Measure E3).toSphere =
      ∫ y in (fun w => expMap euclid (fun q t => (q.1 + t • q.2, q.2)) (z, w)) '' ball 0 ρ,
        curvedKernel euclid (fun q t => (q.1 + t • q.2, q.2)) cosWeight ψ (z, y) * f y := by
  obtain ⟨V, hV, h0, ψ, -, -, -, -, -, -, -, -, -, ρ, hρ, h⟩ :=
    exists_curvedKernel_split_cov euclid_family (z₀ := 0) (by simp) (W := cosWeight) (B := 1)
      (fun ω _ => by unfold cosWeight; fun_prop) (by unfold cosWeight; fun_prop)
      (fun x => Real.abs_cos_le_one _)
  exact ⟨V, hV, h0, ψ, ρ, hρ, fun z hz f hf hb => (h z hz).2 f hf hb⟩

/-- Polar coordinates fire on the indicator of the unit ball. -/
example : ∫ x, (ball (0 : E3) 1).indicator (fun _ => (1 : ℝ)) x =
    ∫ ω : sphere (0 : E3) 1, (∫ t in Ioi (0 : ℝ),
      t ^ 2 * (ball (0 : E3) 1).indicator (fun _ => (1 : ℝ)) (t • (ω : E3)))
      ∂(volume : Measure E3).toSphere :=
  integral_eq_integral_sphere_Ioi
    ((integrable_indicator_iff measurableSet_ball).2 (integrableOn_const measure_ball_lt_top.ne))

/-! ## Negative control: the radial density is load-bearing -/

/-- Without the density `t²`, the sphere-ray integral of `1` is `3 |B_1|`. -/
theorem sphere_ray_one_eq :
    ∫ _ : sphere (0 : E3) 1, (∫ _ in Ioo (0 : ℝ) 1, (1 : ℝ)) ∂(volume : Measure E3).toSphere =
      3 * (volume : Measure E3).real (ball 0 1) := by
  simp [integral_const, Measure.toSphere_real_apply_univ, finrank_euclideanSpace]

/-- ... which is not `|B_1| = ∫_{B_1} 1`. -/
example : ∫ _ : sphere (0 : E3) 1, (∫ _ in Ioo (0 : ℝ) 1, (1 : ℝ))
      ∂(volume : Measure E3).toSphere ≠ ∫ _ in ball (0 : E3) 1, (1 : ℝ) := by
  rw [sphere_ray_one_eq, setIntegral_const, smul_eq_mul, mul_one]
  have : 0 < (volume : Measure E3).real (ball 0 1) :=
    by rw [measureReal_def]
       exact ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  intro h; linarith

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.CurvedRayIntegralToKernelCoV3D.integral_eq_integral_sphere_Ioi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_eq_integral_sphere_Ioi

/--
info: 'MathlibExt.Analysis.Scattering.CurvedRayIntegralToKernelCoV3D.integral_ball_eq_integral_sphere_Ioo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_ball_eq_integral_sphere_Ioo

/--
info: 'MathlibExt.Analysis.Scattering.CurvedRayIntegralToKernelCoV3D.integral_sphere_ray_eq_curvedKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_sphere_ray_eq_curvedKernel

/--
info: 'MathlibExt.Analysis.Scattering.CurvedRayIntegralToKernelCoV3D.exists_curvedKernel_split_cov' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_curvedKernel_split_cov
