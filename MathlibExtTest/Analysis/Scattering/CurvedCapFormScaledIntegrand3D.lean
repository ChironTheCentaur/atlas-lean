/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import Mathlib
import MathlibExt.Analysis.Scattering.CurvedCapFormScaledIntegrand3D

/-!
# Tests for `CurvedCapFormScaledIntegrand3D`

Smoke tests (the real-variable lemmas at concrete values; the frozen bend of straight lines
is `1/2`, so the weight headline fires at `z₀ = (0, 0, 1)` on the Euclidean geodesic family of the
#1565 twin with no open hypothesis), negative controls (the curved and frozen weights really differ; the Gaussian
majorant really decays), and axiom guards.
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
open MathlibExt.Analysis.Scattering.CurvedHScaleFrameAndCurve3D.IsGeodesicFamily (frozenBend)
open MathlibExt.Analysis.Scattering.CurvedCapFormScaledIntegrand3D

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

/-- `|e^1 - 1| ≤ e`. -/
example : |Real.exp 1 - 1| ≤ |(1 : ℝ)| * Real.exp |(1 : ℝ)| := abs_exp_sub_one_le 1

/-- Completing the square at `l = 1`, `a = 2`, `c = 0`. -/
example (τ : ℝ) : -(1 * τ + 2 / 2 * τ ^ 2) + 0 * |τ| ≤ -(2 / 4 * τ ^ 2) + (|(1 : ℝ)| + 0) ^ 2 / 2 :=
  exponent_le_gauss (by norm_num)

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

/-- On straight lines the frozen bend is `1/2` in every direction: the spray vanishes, so
`G₀ = 0`, and `bend = ‖baseLaunch‖² / 2 = 1/2`. -/
lemma frozenBend_euclid (θ : ℝ) : frozenBend euclid (fun q t => (q.1 + t • q.2, q.2))
    0 !₂[1, 0, 0] !₂[0, 1, 0] !₂[0, 0, 1] θ = 1 / 2 := by
  have hG : geodesicG euclid (fun q t => (q.1 + t • q.2, q.2))
      (!₂[0, 0, 1], baseLaunch !₂[1, 0, 0] !₂[0, 1, 0] θ) 0 = 0 := by
    simp [geodesicG, hadamardG, sprayAlong, christoffel_euclid]
  have hn : ‖baseLaunch (!₂[1, 0, 0] : E3) !₂[0, 1, 0] θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp [baseLaunch, Fin.sum_univ_three, Real.cos_sq_add_sin_sq]
  rw [frozenBend, hG, bend, inner_zero_right, hn, zero_add]

/-- The weight headline fires on straight lines at the north pole with `a = 1/2` and no open
hypothesis. -/
example (ρ : ℝ) :=
  IsGeodesicFamily.exists_scaled_weight_bound euclid_family4 0 ρ hp he₁ he₂ h12 h1p h2p
    (by norm_num : (0 : ℝ) < 1 / 2) hQP 1 one_lt_two (by norm_num : (0 : ℝ) < 1 / 2)
    (fun θ => (frozenBend_euclid θ).ge)

/-! ## Negative controls -/

/-- The curved and frozen weights really differ when the phases do: the left side of
`abs_exp_neg_sub_le` is not identically zero. -/
example : |Real.exp (-1) - Real.exp (-0)| ≠ 0 := by
  rw [neg_zero, Real.exp_zero, abs_ne_zero, sub_ne_zero]
  exact (Real.exp_lt_one_iff.2 (by norm_num)).ne

/-- The Gaussian majorant really decays: at `a = 4`, `τ = 1` it is `e^{-1} < 1`. -/
example : Real.exp (-((4 : ℝ) / 4 * 1 ^ 2)) < 1 := Real.exp_lt_one_iff.2 (by norm_num)

/-! ## Axioms -/

/-- info: 'MathlibExt.Analysis.Scattering.CurvedCapFormScaledIntegrand3D.abs_exp_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms abs_exp_sub_one_le

/-- info: 'MathlibExt.Analysis.Scattering.CurvedCapFormScaledIntegrand3D.abs_exp_neg_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms abs_exp_neg_sub_le

/-- info: 'MathlibExt.Analysis.Scattering.CurvedCapFormScaledIntegrand3D.abs_exp_phase_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms abs_exp_phase_sub_le

/-- info: 'MathlibExt.Analysis.Scattering.CurvedCapFormScaledIntegrand3D.exponent_le_gauss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exponent_le_gauss

/-- info: 'MathlibExt.Analysis.Scattering.CurvedCapFormScaledIntegrand3D.abs_exp_phase_sub_le_gauss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms abs_exp_phase_sub_le_gauss

/-- info: 'MathlibExt.Analysis.Scattering.CurvedCapFormScaledIntegrand3D.abs_amp_exp_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms abs_amp_exp_sub_le

/-- info: 'MathlibExt.Analysis.Scattering.CurvedCapFormScaledIntegrand3D.IsGeodesicFamily.exists_scaled_weight_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsGeodesicFamily.exists_scaled_weight_bound
