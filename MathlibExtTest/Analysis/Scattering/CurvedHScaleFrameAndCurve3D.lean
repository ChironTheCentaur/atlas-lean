/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import Mathlib
import MathlibExt.Analysis.Scattering.CurvedHScaleFrameAndCurve3D

/-!
# Tests for `CurvedHScaleFrameAndCurve3D`

Smoke tests (the frame and the headline fire at `z₀ = (0, 0, 1)` with `e₁, e₂` the first two
basis vectors, on a Euclidean geodesic family whose launch set holds unit speeds), negative
controls (projection against a non-unit vector is not orthogonal; the bend is really in the frozen
curve), and axiom guards.
-/

open Set Metric
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.CurvedHScalePhasePerturbation3D
open MathlibExt.Analysis.Scattering.CurvedHScaleFrameAndCurve3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## A Euclidean geodesic family with unit-speed launches -/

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

/-- Straight lines `t ↦ (x + t v, v)` on launch data in `ball 0 4`, times in `(-2, 2)`. -/
lemma euclid_family4 : IsGeodesicFamily euclid univ (closedBall 0 13) (closedBall 0 12) 1 2
    (fun q t => (q.1 + t • q.2, q.2)) (ball 0 4) where
  isOpen_W := isOpen_univ
  contDiffOn_g := contDiff_const.contDiffOn
  coercive x _ := euclid_coercive x
  isCompact_C := isCompact_closedBall 0 13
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
    have hq' : ‖q‖ < 4 := by simpa using hq
    have h1 : ‖q.1‖ ≤ ‖q‖ := norm_fst_le q
    have h2 : ‖q.2‖ ≤ ‖q‖ := norm_snd_le q
    have hs' : |s| ≤ 2 := abs_le.2 ⟨hs.1.le, hs.2.le⟩
    rw [mem_closedBall, dist_zero_right]
    refine norm_prod_le_iff.2 ⟨?_, by linarith⟩
    calc ‖q.1 + s • q.2‖ ≤ ‖q.1‖ + |s| * ‖q.2‖ := by
          simpa [norm_smul] using norm_add_le q.1 (s • q.2)
      _ ≤ 12 := by nlinarith [abs_nonneg s, norm_nonneg q.2]
  one_lt := one_lt_two

/-! ## Smoke tests -/

lemma he₁ : ‖(!₂[1, 0, 0] : E3)‖ = 1 := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
lemma he₂ : ‖(!₂[0, 1, 0] : E3)‖ = 1 := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
lemma h12 : ⟪(!₂[1, 0, 0] : E3), !₂[0, 1, 0]⟫ = 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
lemma h1p : ⟪(!₂[1, 0, 0] : E3), !₂[0, 0, 1] + 0⟫ = 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
lemma h2p : ⟪(!₂[0, 1, 0] : E3), !₂[0, 0, 1] + 0⟫ = 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
lemma hp : (!₂[0, 0, 1] : E3) + 0 ≠ 0 := by
  intro h; have := congrArg (fun v : E3 => v 2) h; simp at this

/-- The frame exists around the north pole of the unit sphere. -/
example : ∃ r L : ℝ, 0 < r ∧ 0 ≤ L ∧ ∀ z ∈ closedBall (!₂[0, 0, 1] : E3) r,
    (z + 0 ≠ 0 ∧ perpTo (nrm 0 z) !₂[1, 0, 0] ≠ 0 ∧
      perpTo (frame₁ 0 !₂[1, 0, 0] z) (perpTo (nrm 0 z) !₂[0, 1, 0]) ≠ 0) ∧
    ‖(!₂[0, 0, 1] : E3) + 0‖ / 2 ≤ ‖z + 0‖ ∧
      ‖frame₁ 0 !₂[1, 0, 0] z - !₂[1, 0, 0]‖ ≤ L * ‖z - !₂[0, 0, 1]‖ ∧
      ‖frame₂ 0 !₂[1, 0, 0] !₂[0, 1, 0] z - !₂[0, 1, 0]‖ ≤ L * ‖z - !₂[0, 0, 1]‖ ∧
      ‖nrm 0 z - nrm 0 !₂[0, 0, 1]‖ ≤ L * ‖z - !₂[0, 0, 1]‖ :=
  exists_frame_ball hp he₁ he₂ h12 h1p h2p

lemma hQP : closedBall (!₂[0, 0, 1] : E3) (1 / 2) ×ˢ closedBall (0 : E3) 2 ⊆ ball 0 4 := by
  rintro ⟨z, v⟩ ⟨hz, hv⟩
  rw [mem_closedBall, dist_eq_norm] at hz
  rw [mem_closedBall, dist_zero_right] at hv
  have hn : ‖(!₂[0, 0, 1] : E3)‖ = 1 := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hz' : ‖z‖ ≤ 3 / 2 := by
    calc ‖z‖ = ‖(z - !₂[0, 0, 1]) + !₂[0, 0, 1]‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ 3 / 2 := by rw [hn]; linarith
  rw [mem_ball, dist_zero_right]
  exact lt_of_le_of_lt (norm_prod_le_iff.2 ⟨by linarith, hv⟩) (by norm_num : (2 : ℝ) < 4)

/-- The headline fires on straight lines at the north pole, with slopes `|l| ≤ 1`, `t₁ = 1`. -/
example (ρ : ℝ) := IsGeodesicFamily.exists_scaled_curve_bound euclid_family4 0 ρ hp he₁ he₂ h12 h1p h2p
  (by norm_num : (0 : ℝ) < 1 / 2) hQP 1 one_lt_two

/-! ## Negative controls -/

/-- Projecting against a vector that is not a unit vector does not give orthogonality: the
hypothesis `‖n‖ = 1` of `inner_perpTo` is needed. -/
example : ⟪perpTo (!₂[2, 0, 0] : E3) !₂[1, 0, 0], !₂[2, 0, 0]⟫ ≠ 0 := by
  simp [perpTo, PiLp.inner_apply, Fin.sum_univ_three]; norm_num

/-- The bend is really in the frozen curve: at `τ = 1`, `l = 0` its normal coordinate is `α`. -/
example : frozenCurve 1 0 0 1 2 ≠ frozenCurve 0 0 0 1 2 := by
  rw [frozenCurve_two, frozenCurve_two]; norm_num

/-! ## Axioms -/

/-- info: 'MathlibExt.Analysis.Scattering.CurvedHScaleFrameAndCurve3D.frame_orthonormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frame_orthonormal

/-- info: 'MathlibExt.Analysis.Scattering.CurvedHScaleFrameAndCurve3D.frame_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frame_base

/-- info: 'MathlibExt.Analysis.Scattering.CurvedHScaleFrameAndCurve3D.exists_frame_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_frame_ball

/-- info: 'MathlibExt.Analysis.Scattering.CurvedHScaleFrameAndCurve3D.inner_launchVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inner_launchVec

/-- info: 'MathlibExt.Analysis.Scattering.CurvedHScaleFrameAndCurve3D.launchSlope_launchVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms launchSlope_launchVec

/-- info: 'MathlibExt.Analysis.Scattering.CurvedHScaleFrameAndCurve3D.norm_launchVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_launchVec

/-- info: 'MathlibExt.Analysis.Scattering.CurvedHScaleFrameAndCurve3D.norm_launchVec_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_launchVec_sub_le

/-- info: 'MathlibExt.Analysis.Scattering.CurvedHScaleFrameAndCurve3D.launch_err_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms launch_err_le

/-- info: 'MathlibExt.Analysis.Scattering.CurvedHScaleFrameAndCurve3D.tangential_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tangential_le

/-- info: 'MathlibExt.Analysis.Scattering.CurvedHScaleFrameAndCurve3D.IsGeodesicFamily.exists_bend_lipschitzOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsGeodesicFamily.exists_bend_lipschitzOn

/-- info: 'MathlibExt.Analysis.Scattering.CurvedHScaleFrameAndCurve3D.IsGeodesicFamily.exists_scaled_curve_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsGeodesicFamily.exists_scaled_curve_bound
