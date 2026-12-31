/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ChordLaunchExitTime3D
import MathlibExt.Analysis.Scattering.FlatCapLineForm3D

/-!
# Tests for `ChordLaunchExitTime3D`

* A computed exit time: for the Euclidean metric, the cut-off flow from `p₀ = (3/2) e₂` with
  velocity `e₀` first reaches `S₂` at time `√7 / 2`, for EVERY Lipschitz constant of the cut-off
  spray (`exitT_line`, from `exitT_eq_chord` on the line chord).
* Non-vacuity of `exists_launchChords` and `exists_smooth_launchChords` at the same launch.
* Axiom audits.
-/

open Set Metric
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.ChordExitTimeSmooth3D
open MathlibExt.Analysis.Scattering.FlatCapLineForm3D
open MathlibExt.Analysis.Scattering.ChordLaunchExitTime3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExtTest.Analysis.Scattering.ChordLaunchExitTime3D

/-- The launch point `(3/2) e₂`. -/
noncomputable abbrev p₀ : E3 := (3 / 2 : ℝ) • EuclideanSpace.single 2 1

/-- The launch direction `e₀`. -/
noncomputable abbrev e₀ : E3 := EuclideanSpace.single 0 1

/-- The half-length `√7 / 2` of the chord. -/
noncomputable abbrev τ : ℝ := √7 / 2

theorem norm_p₀ : ‖p₀‖ = 3 / 2 := by rw [norm_smul]; simp

theorem norm_e₀ : ‖e₀‖ = 1 := by simp

theorem inner_p₀_e₀ : inner ℝ p₀ e₀ = 0 := by simp [EuclideanSpace.inner_single_right]

theorem τ_sq : τ ^ 2 = 7 / 4 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem τ_pos : 0 < τ := by positivity

theorem norm_line_sq (t : ℝ) : ‖p₀ + t • e₀‖ ^ 2 = 9 / 4 + t ^ 2 := by
  rw [norm_add_smul_sq _ norm_e₀, norm_p₀, inner_p₀_e₀]; ring

theorem euclid_coercive : PointwiseCoercive euclidG := fun _ => ⟨1, one_pos, fun w => by
  change 1 * ‖w‖ ^ 2 ≤ inner ℝ w w; rw [real_inner_self_eq_norm_sq, one_mul]⟩

theorem euclid_contDiff : ContDiff ℝ 2 euclidG := contDiff_const

/-- The line chord `t ↦ p₀ + t e₀` on `[-√7/2, √7/2]`, a unit geodesic of the shell `1 .. 2`. -/
theorem line_chord :
    IsUnitShellGeodesic3D euclidG euclidDg (fun t => p₀ + t • e₀) (fun _ => e₀) (fun _ => 0) 1 2
      τ := by
  refine (shellGeodesicOn_line p₀ norm_e₀ fun t ht => ⟨?_, ?_⟩).toUnit τ_pos
  · have h := norm_line_sq t
    nlinarith [norm_nonneg (p₀ + t • e₀), sq_nonneg t]
  · have h := norm_line_sq t
    have h2 : t ^ 2 ≤ τ ^ 2 := by nlinarith [ht.1, ht.2, τ_pos]
    nlinarith [norm_nonneg (p₀ + t • e₀), τ_sq]

/-- **A computed exit time.** The cut-off flow of the Euclidean spray from `(p₀, e₀)` reaches
`S₂` first at `√7 / 2`. -/
theorem exitT_line {K : NNReal} (hX : LipschitzWith K (geoField (cutAccel 2 (chordSpeed 1) euclidG))) :
    exitT hX 2 (p₀, e₀) = √7 / 2 := by
  have h := exitT_eq_chord hX two_pos one_pos (collarMetricBounds_euclid 1 2) euclid_contDiff
    euclid_coercive line_chord (t₀ := 0) ⟨by linarith [τ_pos], τ_pos⟩
    (by
      have h := norm_line_sq τ
      rw [τ_sq] at h
      exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1 (by rw [h]; norm_num))
    (fun t ht => by
      have h := norm_line_sq t
      have h2 : t ^ 2 < τ ^ 2 := by nlinarith [ht.1, ht.2, τ_pos]
      nlinarith [norm_nonneg (p₀ + t • e₀), τ_sq])
  simpa using h

/-- A Lipschitz constant exists, so `exitT_line` is not vacuous. -/
theorem exists_lipschitz_line :
    ∃ K, LipschitzWith K (geoField (cutAccel 2 (chordSpeed 1) euclidG)) :=
  exists_lipschitz_geoField_cutAccel euclid_contDiff euclid_coercive

/-- **Non-vacuity** of `exists_launchChords`: the launch `(p₀, e₀)` gets its chord and exit time. -/
theorem launch_line :
    ∃ (σ ρ₀ : ℝ) (exitT' : E3 → E3 → ℝ), 0 < σ ∧ 0 < ρ₀ ∧
      ∃ (γ γ' γ'' : ℝ → E3) (T t₀ : ℝ),
        IsUnitShellGeodesic3D euclidG euclidDg γ γ' γ'' (3 / 2 - 1 / 4) 2 T ∧
        ‖γ (-T)‖ = 2 ∧ ‖γ T‖ = 2 ∧ t₀ ∈ Icc (-T) T ∧ γ t₀ = p₀ ∧ γ' t₀ = e₀ ∧
        exitT' p₀ e₀ = T - t₀ := by
  obtain ⟨σ, ρ₀, ex, hσ, hρ, h⟩ := exists_launchChords (r₀ := 1) one_pos one_pos le_rfl
    (by norm_num) (collarMetricBounds_euclid 1 2) euclid_contDiff euclid_coercive zero_le_one
    norm_p₀ (by norm_num) (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  refine ⟨σ, ρ₀, ex, hσ, hρ, h (ball p₀ ρ₀) subset_rfl p₀ (mem_ball_self hρ) e₀ ?_ ?_⟩
  · change inner ℝ e₀ e₀ = (1 : ℝ); rw [real_inner_self_eq_norm_sq, norm_e₀, one_pow]
  · rw [inner_p₀_e₀, zero_pow two_ne_zero]; positivity

/-- **Non-vacuity** of `exists_smooth_launchChords`: a `C²` exit time with a positive floor that is
the chord's at the launch `(p₀, e₀)`. -/
theorem smooth_line :
    ∃ (exitT' : E3 → E3 → ℝ) (τmin : ℝ), 0 < τmin ∧
      ContDiff ℝ 2 (fun q : E3 × E3 => exitT' q.1 q.2) ∧ (∀ z v, τmin ≤ exitT' z v) ∧
      ∃ (γ γ' γ'' : ℝ → E3) (T t₀ : ℝ),
        IsUnitShellGeodesic3D euclidG euclidDg γ γ' γ'' (3 / 2 - 1 / 4) 2 T ∧
        ‖γ (-T)‖ = 2 ∧ ‖γ T‖ = 2 ∧ t₀ ∈ Icc (-T) T ∧ γ t₀ = p₀ ∧ γ' t₀ = e₀ ∧
        exitT' p₀ e₀ = T - t₀ := by
  obtain ⟨ex, σ, r, τm, hσ, hr, hτ, h, hc, hfl⟩ := exists_smooth_launchChords (r₀ := 1) one_pos
    one_pos le_rfl (by norm_num) (collarMetricBounds_euclid 1 2) contDiff_const euclid_coercive
    zero_le_one norm_p₀ (by norm_num) (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  refine ⟨ex, τm, hτ, hc, hfl, h (ball p₀ r) subset_rfl p₀ (mem_ball_self hr) e₀ ?_ ?_⟩
  · change inner ℝ e₀ e₀ = (1 : ℝ); rw [real_inner_self_eq_norm_sq, norm_e₀, one_pow]
  · rw [inner_p₀_e₀, zero_pow two_ne_zero]; positivity

/-! ### Axiom audits -/

/--
info: 'MathlibExt.Analysis.Scattering.ChordLaunchExitTime3D.exists_smooth_launchChords' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_smooth_launchChords

/--
info: 'MathlibExt.Analysis.Scattering.ChordLaunchExitTime3D.exists_launchChords' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_launchChords

/--
info: 'MathlibExt.Analysis.Scattering.ChordLaunchExitTime3D.launchChords_exitT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms launchChords_exitT

/--
info: 'MathlibExt.Analysis.Scattering.ChordLaunchExitTime3D.exitT_eq_chord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exitT_eq_chord

/--
info: '_private.MathlibExtTest.Analysis.Scattering.ChordLaunchExitTime3D.0.MathlibExtTest.Analysis.Scattering.ChordLaunchExitTime3D.exitT_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exitT_line

end MathlibExtTest.Analysis.Scattering.ChordLaunchExitTime3D
