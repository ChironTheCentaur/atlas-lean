/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CapFormStraightLineSplit3D

/-!
# Tests for `CapFormStraightLineSplit3D` (`BR-11a-7`, piece S1)

The headline fires on the Euclidean family with every hypothesis discharged, for a nonzero `F`
and `W_d ≡ 1`. Controls: for `g = 4 ⟪·,·⟫` the straight-line amplitude is `2`, not `1`, so the
frozen speed `√(g z u u)` is load-bearing; for the hemisphere weight the backward amplitude at `u`
is the weight at `-u`. Axiom guards.
-/

open MeasureTheory Set Metric Filter Topology
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D
open MathlibExt.Analysis.Scattering.MetricSphereToEuclideanJacobian3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.ChordCapFormKernel3D

open MathlibExt.Analysis.Scattering.CapFormStraightLineSplit3D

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

/-! ## A Euclidean instance: every hypothesis discharged for a nonzero `F` -/

lemma euclid_apply (z u w : E3) : euclid z u w = inner ℝ u w := by
  simp [euclid, conformalMetric_apply]

lemma metricDeriv_euclid : metricDeriv euclid = fun _ _ _ => 0 := by
  funext x a b
  have : fderiv ℝ euclid x = 0 := fderiv_const_apply _
  simp [metricDeriv, this]

lemma euclid_bounds : CollarMetricBounds euclid (metricDeriv euclid) 0 1 1 1 0 := by
  rw [metricDeriv_euclid]
  refine ⟨fun x _ u w => ?_, continuousOn_const, fun x _ a b => ?_, fun x _ w => ?_,
    fun x _ w => ?_, fun x _ u v w => by simp⟩
  · rw [euclid_apply, euclid_apply, real_inner_comm]
  · simpa [euclid_apply] using hasFDerivWithinAt_const (inner ℝ a b) x (closedBall (0 : E3) 1)
  · rw [euclid_apply, real_inner_self_eq_norm_sq, one_mul]
  · rw [euclid_apply, real_inner_self_eq_norm_sq, one_mul]

lemma euclid_lip : DerivLipschitz (metricDeriv euclid) 1 0 := by
  rw [metricDeriv_euclid]; intro x _ y _ a b d; simp

/-- The straight chord through `z` in direction `ω`, from the unit sphere back to it. -/
lemma noReturn_euclid {ρ' : ℝ} (hρ' : 0 < ρ') (hρ8 : ρ' ≤ 1 / 8) {z : E3} (hz : ‖z‖ < ρ') :
    NoReturnChords euclid 0 1 (fun _ _ => 1) ((ball (0 : E3) ρ').indicator 1) z (3 * ρ') := by
  intro ω _
  have hω : ‖(ω : E3)‖ = 1 := by simp
  set p := inner ℝ z (ω : E3)
  have hp : |p| ≤ ‖z‖ := by
    simpa [hω] using abs_real_inner_le_norm z (ω : E3)
  have hq : 0 ≤ p ^ 2 - ‖z‖ ^ 2 + 1 := by nlinarith [sq_abs p, abs_nonneg p, norm_nonneg z]
  set s := √(p ^ 2 - ‖z‖ ^ 2 + 1)
  have hs2 : s ^ 2 = p ^ 2 - ‖z‖ ^ 2 + 1 := Real.sq_sqrt hq
  have hs : 3 / 4 < s := by
    rw [show (3 / 4 : ℝ) = √((3 / 4) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith [sq_nonneg p, norm_nonneg z])
  have hnorm : ∀ t : ℝ, ‖z + t • (ω : E3)‖ ^ 2 = (t + p) ^ 2 - s ^ 2 + 1 := fun t => by
    rw [hs2, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, hω, Real.norm_eq_abs,
      sq_abs]
    ring
  have hpz : |p| < 1 / 8 := hp.trans_lt (hz.trans_le hρ8)
  have hpa := abs_lt.1 hpz
  have hR : ∀ t, (t + p) ^ 2 = s ^ 2 → ‖z + t • (ω : E3)‖ = 1 := fun t ht => by
    have h := hnorm t
    rw [ht, sub_self, zero_add] at h
    nlinarith [norm_nonneg (z + t • (ω : E3))]
  refine ⟨fun t => z + t • (ω : E3), fun _ => (ω : E3), fun _ => 0, -p - s, -p + s,
    by linarith, by linarith, ⟨fun t ht => ?_, fun t _ => ?_, fun t _ => ?_, fun t _ w => ?_,
      fun t _ => ?_⟩, by simp, ?_, hR _ (by ring), hR _ (by ring), ?_, ?_, fun t _ ht => ?_⟩
  · refine ⟨norm_nonneg _, ?_⟩
    have h := hnorm t
    have : (t + p) ^ 2 ≤ s ^ 2 := by nlinarith [ht.1, ht.2]
    nlinarith [norm_nonneg (z + t • (ω : E3))]
  · exact (((hasDerivAt_id t).smul_const (ω : E3)).const_add z).hasDerivWithinAt.congr_deriv
      (by simp)
  · exact hasDerivWithinAt_const _ _ _
  · rw [metricDeriv_euclid]; simp [koszulForm]
  · rw [euclid_apply, real_inner_self_eq_norm_sq, hω]; norm_num
  · simp [launch, euclid_apply, hω]
  · rw [euclid_apply, real_inner_self_eq_norm_sq, hω]; norm_num; linarith
  · rw [euclid_apply, real_inner_self_eq_norm_sq, hω]; norm_num; linarith
  · rw [euclid_apply, real_inner_self_eq_norm_sq, hω] at ht; norm_num at ht
    refine indicator_of_notMem (fun hm => ?_) _
    have h1 : ‖z + t • (ω : E3)‖ < ρ' := mem_ball_zero_iff.1 hm
    have h2 : |t| ≤ ‖z + t • (ω : E3)‖ + ‖z‖ := by
      have := norm_sub_le (z + t • (ω : E3)) z
      rw [add_sub_cancel_left, norm_smul, hω, mul_one, Real.norm_eq_abs] at this
      exact this
    linarith

/-- **Non-vacuity.** For the Euclidean family, the indicator of a small ball and `W_d ≡ 1`, the
cap form is the straight-line kernel form plus the diagonal remainders. -/
example : ∃ ψ : E3 × E3 → E3, ∃ ρ' > 0, (ball (0 : E3) ρ').indicator 1 (0 : E3) = (1 : ℝ) ∧
    ∀ (x₀ : E3) (d r η h : ℝ),
      capForm euclid (metricDeriv euclid) 0 1 x₀ d r η (fun _ _ _ => 1) h
          ((ball (0 : E3) ρ').indicator 1) =
        ∫ z in ball (0 : E3) ρ', Real.exp (2 * capDepth x₀ d r η z / h) *
          (ball (0 : E3) ρ').indicator 1 z *
          ((∫ y in (fun w => expMap euclid (fun q t => (q.1 + t • q.2, q.2)) (z, w)) ''
              ball (0 : E3) (3 * ρ'), (sheetW euclid (fun _ _ => 1) 1 (z, ‖y - z‖⁻¹ • (y - z), 0) +
                cDiag euclid (fun q t => (q.1 + t • q.2, q.2)) (sheetW euclid (fun _ _ => 1) 1) ψ
                  (z, y)) * (‖y - z‖ ^ 2)⁻¹ * (ball (0 : E3) ρ').indicator 1 y) +
          ∫ y in (fun w => expMap euclid (fun q t => (q.1 + t • q.2, q.2)) (z, w)) ''
              ball (0 : E3) (3 * ρ'),
                (sheetW euclid (fun _ _ => 1) (-1) (z, ‖y - z‖⁻¹ • (y - z), 0) +
                cDiag euclid (fun q t => (q.1 + t • q.2, q.2)) (sheetW euclid (fun _ _ => 1) (-1))
                  ψ (z, y)) * (‖y - z‖ ^ 2)⁻¹ * (ball (0 : E3) ρ').indicator 1 y) := by
  obtain ⟨ψ, C₀, C₁, -, -, ρ, hρ, -, h⟩ := exists_capForm_eq_straight_add_diag euclid_family
    (z₀ := 0) (by simp) (Wd := fun _ _ => 1) (fun _ _ => contDiffAt_const)
  set ρ' := min (ρ / 3) (1 / 8)
  have hρ'0 : 0 < ρ' := lt_min (by linarith) (by norm_num)
  refine ⟨ψ, ρ', hρ'0, indicator_of_mem (mem_ball_self hρ'0) _, fun x₀ d r η hh => ?_⟩
  exact h ρ' ⟨hρ'0, min_le_left _ _⟩ one_pos one_pos one_pos le_rfl le_rfl (by norm_num)
    euclid_bounds euclid_lip (subset_univ _) x₀ d r η hh (fun _ _ _ => 1) 1 (fun _ _ => rfl)
    (fun _ => measurable_const) (fun _ _ => by simp) _ 1
    (measurable_one.indicator measurableSet_ball)
    (fun y => by by_cases hy : y ∈ ball (0 : E3) ρ' <;> simp [hy])
    (fun y hy => indicator_of_notMem hy _)
    (fun z hz _ => noReturn_euclid hρ'0 (min_le_right _ _) (by simpa using hz))

/-! ## Controls on the straight-line amplitude -/

/-- The doubled Euclidean metric, `g z u w = 4 ⟪u, w⟫`. -/
noncomputable def euclid4 : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ := fun _ => conformalMetric (fun _ => 2) 0

/-- With `g = 4 ⟪·,·⟫` and `W_d ≡ 1` the straight-line amplitude at a unit `u` is `2`. -/
theorem sheetW_euclid4 {u : E3} (hu : ‖u‖ = 1) (z : E3) (σ : ℝ) :
    sheetW euclid4 (fun _ _ => 1) σ (z, u, 0) = 2 := by
  simp [sheetW, euclid4, conformalMetric_apply, hu]

/-- The hemisphere weight `W_d(z, w) = 1_{w₀ > 0}`. -/
noncomputable def hemiD : E3 → E3 → ℝ := fun _ w => if 0 < w 0 then 1 else 0

/-- The backward amplitude at `e₀` sees `-e₀`, outside the hemisphere; the forward one sees it. -/
theorem sheetW_hemi (z : E3) :
    sheetW euclid hemiD 1 (z, EuclideanSpace.single 0 1, 0) = 1 ∧
      sheetW euclid hemiD (-1) (z, EuclideanSpace.single 0 1, 0) = 0 := by
  constructor <;> simp [sheetW, hemiD, euclid_apply]

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.CapFormStraightLineSplit3D.curvedKernel_fwd_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curvedKernel_fwd_eq

/--
info: 'MathlibExt.Analysis.Scattering.CapFormStraightLineSplit3D.curvedKernel_bwd_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curvedKernel_bwd_eq

/--
info: 'MathlibExt.Analysis.Scattering.CapFormStraightLineSplit3D.contDiffAt_sheetW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiffAt_sheetW

/--
info: 'MathlibExt.Analysis.Scattering.CapFormStraightLineSplit3D.exists_capForm_eq_straight_add_diag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_capForm_eq_straight_add_diag
