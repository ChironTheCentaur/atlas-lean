/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import Mathlib
import MathlibExt.Analysis.Scattering.CurvedHScalePhasePerturbation3D

/-!
# Tests for `CurvedHScalePhasePerturbation3D`

Smoke tests (straight lines have no remainder; the headline fires on the Euclidean geodesic family),
negative controls (dropping `‖v‖²/2` from the bend breaks the identity; a nonzero `G` gives a
nonzero remainder), and axiom guards.
-/

open Set Metric
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.CurvedHScalePhasePerturbation3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## Smoke tests -/

/-- On a straight line (`G = G₀ = 0`) the remainder vanishes: the phase is exactly
`l τ + (‖v‖² / 2) τ²`. -/
example {h : ℝ} (hh : 0 < h) (c z v : E3) (ρ τ : ℝ) :
    (depth c ρ (z + (√h * τ) • v) - depth c ρ z) / h =
      launchSlope h c z v * τ + ‖v‖ ^ 2 / 2 * τ ^ 2 := by
  have := depth_scaled hh c ρ z v 0 0 τ
  simp only [smul_zero, add_zero] at this
  rw [this]
  simp [bend, phaseRem]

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

/-- The headline fires on the Euclidean family, on the launch set `closedBall 0 (1/2)`. -/
example (c : E3) (ρ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ q ∈ closedBall (0 : E3 × E3) (1 / 2), ∀ h : ℝ, 0 < h → ∀ τ : ℝ,
      √h * |τ| ≤ 1 →
      |(depth c ρ (q.1 + (√h * τ) • q.2) - depth c ρ q.1) / h -
          (launchSlope h c q.1 q.2 * τ +
            bend c q.1 q.2 (geodesicG euclid (fun q t => (q.1 + t • q.2, q.2)) q 0) * τ ^ 2)| ≤
        K * √h * |τ| ^ 3 :=
  IsGeodesicFamily.exists_scaled_phase_bound euclid_family c ρ (isCompact_closedBall _ _)
    (closedBall_subset_ball (by norm_num)) one_lt_two

/-! ## Negative controls -/

/-- Dropping `‖v‖² / 2` from the bend breaks the identity (`c = 0`, `z = v = 1`, `G = 0`,
`h = τ = 1`: the change of depth is `3/2`, the truncated leading term is `1`). -/
example : ¬ ∀ (z v : ℝ),
    (depth (0 : ℝ) 0 (z + (√1 * 1) • v + (√1 * 1) ^ 2 • (0 : ℝ)) - depth 0 0 z) / 1 =
      launchSlope 1 0 z v * 1 + ⟪z + 0, (0 : ℝ)⟫ * 1 ^ 2 := by
  intro hall
  have := hall 1 1
  norm_num [depth, launchSlope] at this

/-- A nonzero Taylor coefficient gives a nonzero remainder: the `√h` term is really there. -/
example : phaseRem 1 (0 : ℝ) 0 0 1 1 1 ≠ 0 := by
  norm_num [phaseRem]

/-! ## Axioms -/

/-- info: 'MathlibExt.Analysis.Scattering.CurvedHScalePhasePerturbation3D.depth_taylor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms depth_taylor

/-- info: 'MathlibExt.Analysis.Scattering.CurvedHScalePhasePerturbation3D.depth_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms depth_scaled

/-- info: 'MathlibExt.Analysis.Scattering.CurvedHScalePhasePerturbation3D.abs_phaseRem_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms abs_phaseRem_le

/-- info: 'MathlibExt.Analysis.Scattering.CurvedHScalePhasePerturbation3D.sq_launchSlope_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sq_launchSlope_le_iff

/-- info: 'MathlibExt.Analysis.Scattering.CurvedHScalePhasePerturbation3D.IsGeodesicFamily.exists_G_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsGeodesicFamily.exists_G_bounds

/-- info: 'MathlibExt.Analysis.Scattering.CurvedHScalePhasePerturbation3D.IsGeodesicFamily.exists_scaled_phase_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsGeodesicFamily.exists_scaled_phase_bound

/-- info: 'MathlibExt.Analysis.Scattering.CurvedHScalePhasePerturbation3D.IsGeodesicFamily.contDiffOn_bend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsGeodesicFamily.contDiffOn_bend

/-- info: 'MathlibExt.Analysis.Scattering.CurvedHScalePhasePerturbation3D.IsGeodesicFamily.exists_bend_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsGeodesicFamily.exists_bend_lipschitz

/-- info: 'MathlibExt.Analysis.Scattering.CurvedHScalePhasePerturbation3D.IsGeodesicFamily.exists_bend_box_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsGeodesicFamily.exists_bend_box_le

