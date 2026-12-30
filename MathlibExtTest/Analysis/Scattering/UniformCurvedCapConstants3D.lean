/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import Mathlib
import MathlibExt.Analysis.Scattering.UniformCurvedCapConstants3D

/-!
# Tests for `UniformCurvedCapConstants3D`

Smoke tests (on the Euclidean geodesic family of the #1565 twin: the uniform exponential-map inverse
over the closed unit ball, and the uniform bend bounds with the bend positivity discharged, since
straight lines have `G = 0` and bend `1/2`), negative controls (a launch that is not tangent is not
in `tangentUnits`; `ExpInvOn` forces `Cq ≥ 0`), and axiom guards.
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
open MathlibExt.Analysis.Scattering.UniformCurvedCapConstants3D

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

/-- The uniform exponential-map inverse fires over the closed unit ball. -/
example : ∃ ρ > 0, ∃ Cq : ℝ, ∀ z₀ ∈ closedBall (0 : E3) 1,
    ExpInvOn euclid (fun q t => (q.1 + t • q.2, q.2)) (ball 0 4) z₀ ρ Cq :=
  exists_uniform_expInv euclid_family4 (isCompact_closedBall 0 1) fun z hz => by
    rw [mem_ball, dist_zero_right, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg z)]
    rw [mem_closedBall, dist_zero_right] at hz
    linarith

lemma tangentUnits_sub : tangentUnits 0 (closedBall (0 : E3) 1) ⊆ ball 0 4 := by
  rintro ⟨z, v⟩ ⟨hz, hv, -⟩
  rw [mem_closedBall, dist_zero_right] at hz
  rw [mem_ball, dist_zero_right, Prod.norm_def]
  exact max_lt (by simp only; linarith) (by simp only [hv]; norm_num)

/-- On straight lines `G = 0`, so the bend of a unit launch is `1/2`. -/
lemma bend_euclid (q : E3 × E3) (hq : ‖q.2‖ = 1) :
    bend 0 q.1 q.2 (geodesicG euclid (fun q t => (q.1 + t • q.2, q.2)) q 0) = 1 / 2 := by
  have hG : geodesicG euclid (fun q t => (q.1 + t • q.2, q.2)) q 0 = 0 := by
    simp [geodesicG, hadamardG, sprayAlong, christoffel_euclid]
  rw [hG, bend, inner_zero_right, hq]; norm_num

/-- The uniform frozen-bend bounds fire over the closed unit ball with no open hypothesis. -/
example : ∃ α₀ > 0, ∃ α₁ : ℝ, ∀ z₀ ∈ closedBall (0 : E3) 1, ∀ e₁ e₂ : E3, ‖e₁‖ = 1 → ‖e₂‖ = 1 →
    ⟪e₁, e₂⟫ = 0 → ⟪e₁, z₀ + 0⟫ = 0 → ⟪e₂, z₀ + 0⟫ = 0 → ∀ θ : ℝ,
      α₀ ≤ IsGeodesicFamily.frozenBend euclid (fun q t => (q.1 + t • q.2, q.2)) 0 e₁ e₂ z₀ θ ∧
        IsGeodesicFamily.frozenBend euclid (fun q t => (q.1 + t • q.2, q.2)) 0 e₁ e₂ z₀ θ ≤ α₁ :=
  exists_uniform_frozenBend_bounds euclid_family4 0 (isCompact_closedBall 0 1) tangentUnits_sub
    fun q hq => by rw [bend_euclid q hq.2.1]; norm_num

/-! ## Negative controls -/

/-- A normal launch is not a tangent unit: `tangentUnits` really imposes `v ⟂ z + c`. -/
example : ((!₂[0, 0, 1] : E3), (!₂[0, 0, 1] : E3)) ∉ tangentUnits 0 univ := by
  rintro ⟨-, -, h⟩
  simp at h

/-- `ExpInvOn` with a negative defect constant is false. -/
example (z₀ : E3) (r : ℝ) :
    ¬ ExpInvOn euclid (fun q t => (q.1 + t • q.2, q.2)) (ball 0 4) z₀ r (-1) :=
  fun h => by have := h.1; norm_num at this

/-! ## Overlaps: the inverses of two centres agree on their common launches -/

example {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {φ : E3 × E3 → ℝ → E3 × E3} {P : Set (E3 × E3)}
    {z₀ z₁ : E3} {ρ Cq : ℝ} (h₀ : ExpInvOn g φ P z₀ ρ Cq) (h₁ : ExpInvOn g φ P z₁ ρ Cq) :
    ∃ ψ₀ ψ₁ : E3 × E3 → E3, ∀ z ∈ ball z₀ ρ ∩ ball z₁ ρ, ∀ w ∈ ball (0 : E3) ρ,
      ψ₀ (z, expMap g φ (z, w)) = ψ₁ (z, expMap g φ (z, w)) := by
  obtain ⟨-, ψ₀, -, -, hi₀⟩ := h₀
  obtain ⟨-, ψ₁, -, -, hi₁⟩ := h₁
  exact ⟨ψ₀, ψ₁, fun z hz w hw => ExpInvOn.eq_of_overlap hi₀ hi₁ hz.1 hz.2 hw hw⟩

/-! ## Axioms -/

/-- info: 'MathlibExt.Analysis.Scattering.UniformCurvedCapConstants3D.exists_uniform_of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_uniform_of_local

/-- info: 'MathlibExt.Analysis.Scattering.UniformCurvedCapConstants3D.ExpInvOn.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ExpInvOn.mono

/-- info: 'MathlibExt.Analysis.Scattering.UniformCurvedCapConstants3D.exists_uniform_expInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_uniform_expInv

/-- info: 'MathlibExt.Analysis.Scattering.UniformCurvedCapConstants3D.isCompact_tangentUnits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isCompact_tangentUnits

/-- info: 'MathlibExt.Analysis.Scattering.UniformCurvedCapConstants3D.exists_uniform_bend_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_uniform_bend_bounds

/-- info: 'MathlibExt.Analysis.Scattering.UniformCurvedCapConstants3D.baseLaunch_mem_tangentUnits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms baseLaunch_mem_tangentUnits

/-- info: 'MathlibExt.Analysis.Scattering.UniformCurvedCapConstants3D.exists_uniform_frozenBend_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_uniform_frozenBend_bounds

/-- info: 'MathlibExt.Analysis.Scattering.UniformCurvedCapConstants3D.ExpInvOn.eq_of_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ExpInvOn.eq_of_overlap
