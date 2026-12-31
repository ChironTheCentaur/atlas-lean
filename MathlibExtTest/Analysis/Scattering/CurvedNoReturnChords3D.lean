/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CurvedNoReturnChords3D

/-!
# Tests for `CurvedNoReturnChords3D`

Both headlines fire on the Euclidean metric with every hypothesis discharged: the two-sided one
reproduces `#1576`'s `noReturn_euclid` call (`F` the indicator of `ball 0 ρ'`, radius `3ρ'`,
`W_h ≡ 1`), now with the no-return part PROVED by `noReturnChords_of_bounds` and only chord
existence supplied (`chord_euclid`, the straight chord); the one-sided one gives
`OuterNoReturn` with `τ = √1 · (2 − 1)` from the bounds on the ball of radius `2`. Axiom guards.
-/

open MeasureTheory Set Metric Filter Topology
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.ChordCapFormKernel3D
open MathlibExt.Analysis.Scattering.CurvedNoReturnChords3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The Euclidean metric, as a constant metric field. -/
noncomputable def euclidT : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ := fun _ => conformalMetric (fun _ => 1) 0

lemma euclidT_apply (z u w : E3) : euclidT z u w = inner ℝ u w := by
  simp [euclidT, conformalMetric_apply]

lemma metricDeriv_euclidT : metricDeriv euclidT = fun _ _ _ => 0 := by
  funext x a b
  have : fderiv ℝ euclidT x = 0 := fderiv_const_apply _
  simp [metricDeriv, this]

lemma euclidT_bounds (R : ℝ) : CollarMetricBounds euclidT (metricDeriv euclidT) 0 R 1 1 0 := by
  rw [metricDeriv_euclidT]
  refine ⟨fun x _ u w => ?_, continuousOn_const, fun x _ a b => ?_, fun x _ w => ?_,
    fun x _ w => ?_, fun x _ u v w => by simp⟩
  · rw [euclidT_apply, euclidT_apply, real_inner_comm]
  · simpa [euclidT_apply] using hasFDerivWithinAt_const (inner ℝ a b) x (closedBall (0 : E3) R)
  · rw [euclidT_apply, real_inner_self_eq_norm_sq, one_mul]
  · rw [euclidT_apply, real_inner_self_eq_norm_sq, one_mul]

/-- **Chord existence only**: the straight chord through `z` in direction `ω`, from the unit sphere
back to it. (No no-return claim here: that is what `noReturnChords_of_bounds` proves.) -/
lemma chord_euclid {z : E3} (hz : ‖z‖ < 1 / 8) (F : E3 → ℝ) (ω : sphere (0 : E3) 1) :
    ∃ I, IsChordIntegral euclidT (metricDeriv euclidT) 0 1 F z (launch euclidT z ω) I := by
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
  have hpz : |p| < 1 / 8 := hp.trans_lt hz
  have hpa := abs_lt.1 hpz
  have hR : ∀ t, (t + p) ^ 2 = s ^ 2 → ‖z + t • (ω : E3)‖ = 1 := fun t ht => by
    have h := hnorm t
    rw [ht, sub_self, zero_add] at h
    nlinarith [norm_nonneg (z + t • (ω : E3))]
  refine ⟨_, fun t => z + t • (ω : E3), fun _ => (ω : E3), fun _ => 0, -p - s, -p + s,
    by linarith, by linarith, ⟨fun t ht => ?_, fun t _ => ?_, fun t _ => ?_, fun t _ w => ?_,
      fun t _ => ?_⟩, by simp, ?_, hR _ (by ring), hR _ (by ring), rfl⟩
  · refine ⟨norm_nonneg _, ?_⟩
    have h := hnorm t
    have : (t + p) ^ 2 ≤ s ^ 2 := by nlinarith [ht.1, ht.2]
    nlinarith [norm_nonneg (z + t • (ω : E3))]
  · exact (((hasDerivAt_id t).smul_const (ω : E3)).const_add z).hasDerivWithinAt.congr_deriv
      (by simp)
  · exact hasDerivWithinAt_const _ _ _
  · rw [metricDeriv_euclidT]; simp [koszulForm]
  · rw [euclidT_apply, real_inner_self_eq_norm_sq, hω]; norm_num
  · simp [launch, euclidT_apply, hω]

/-- **Two-sided, Euclidean instance**: `#1576`'s call shape (`ρs = ρ'`, `ρ = 3ρ'`, `W_h ≡ 1`), every
hypothesis discharged and the no-return part proved by the curved lemma. -/
theorem noReturn_euclid_of_bounds {ρ' : ℝ} (hρ8 : ρ' ≤ 1 / 8) {z : E3} (hz : ‖z‖ < ρ') :
    NoReturnChords euclidT 0 1 (fun _ _ => 1) ((ball (0 : E3) ρ').indicator 1) z (3 * ρ') :=
  noReturnChords_of_bounds (z₀ := 0) (ρs := ρ') one_pos one_pos le_rfl (euclidT_bounds 1)
    (by norm_num) (fun y hy => indicator_of_notMem hy _) (by simpa using hz) le_rfl
    (by simp only [mul_zero, zero_mul]; positivity)
    (by simp only [Real.sqrt_one, mul_one, one_mul, norm_zero, sub_zero]; linarith)
    (fun ω _ => chord_euclid (hz.trans_le hρ8) _ ω)

/-- **One-sided, Euclidean instance**, with `R = 1`, `R' = 2`. -/
theorem outerNoReturn_euclid : OuterNoReturn euclidT (metricDeriv euclidT) 0 1 (√1 * (2 - 1)) :=
  outerNoReturn_of_extension one_pos one_pos le_rfl
    (fun x w => by rw [euclidT_apply, real_inner_self_eq_norm_sq, one_mul]) (by norm_num)
    (r₁ := 0) le_rfl (by norm_num) (euclidT_bounds 2) (by norm_num)

/--
info: 'MathlibExt.Analysis.Scattering.CurvedNoReturnChords3D.noReturnChords_of_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noReturnChords_of_bounds

/--
info: 'MathlibExt.Analysis.Scattering.CurvedNoReturnChords3D.outerNoReturn_of_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms outerNoReturn_of_extension

/--
info: '_private.MathlibExtTest.Analysis.Scattering.CurvedNoReturnChords3D.0.noReturn_euclid_of_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noReturn_euclid_of_bounds

/--
info: '_private.MathlibExtTest.Analysis.Scattering.CurvedNoReturnChords3D.0.outerNoReturn_euclid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms outerNoReturn_euclid
