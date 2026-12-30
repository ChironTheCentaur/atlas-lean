/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
import MathlibExt.Analysis.Scattering.TwoSidedGrazingAsymmetricExit3D

/-!
# Tests for `TwoSidedGrazingAsymmetricExit3D` (`NC-16b`, `BR-8d`)

Smoke tests (the witness has distinct exit times and is not symmetric), negative controls (false
instances showing the exit window and positivity hypotheses are sharp), and axiom guards.
-/

open Set Metric
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonRadialGrazingJetRigidity3D
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.TwoSidedGrazingAsymmetricExit3D

/-! ## Smoke tests -/

/-- The headline produces a geodesic with different exit times. -/
example : ∃ tm tp : ℝ, tm ≠ tp ∧ 0 < tm ∧ 0 < tp := by
  obtain ⟨_, _, _, _, _, _, _, tm, tp, -, -, -, h, hne, -⟩ :=
    exists_twoSided_grazing_geodesic_distinct_exit_times
  exact ⟨tm, tp, hne, h.htm, h.htp⟩

/-- The witness geodesic is not symmetric for the shell it lives in. -/
example : ¬ IsNonRadialGrazingGeodesic3D shearMetric shearMetricDeriv γs γs' γs'' 2 (√17) 1 :=
  not_symmetric_γs 2 (√17) 1

/-- The metric is positive at a sample point and vector. -/
example : 0 < shearMetric (γs 0) (γs' 0) (γs' 0) :=
  shearMetric_pos _ (by
    intro h
    have := congrArg (fun v => inner ℝ e1 v) h
    simp only [γs', inner_add_right, real_inner_smul_right, inner_e1_e0, inner_e1_e1,
      inner_zero_right] at this
    norm_num at this)

/-! ## Negative controls -/

/-- At `t = ±1` the radii differ (`√17` vs `3`): the curve is genuinely asymmetric. -/
example : ‖γs 1‖ ≠ ‖γs (-1)‖ := by
  intro h
  have := congrArg (· ^ 2) h
  simp only [norm_sq_γs] at this
  norm_num at this

/-- The exit window is sharp: just past `tp = 1` the curve is outside `S²_{√17}`. -/
example : √17 < ‖γs (3 / 2)‖ := by
  rw [norm_γs]; apply Real.sqrt_lt_sqrt (by norm_num); norm_num

/-- `shearMetric_pos` needs `u ≠ 0`. -/
example (x : EuclideanSpace ℝ (Fin 3)) : ¬ (0 < shearMetric x 0 0) := by simp

/-- Swapping the exit times is rejected: the structure fixes which side exits when. -/
example : True := by
  fail_if_success
    have := (isTwoSided_γs :
      IsTwoSidedGrazingGeodesic3D shearMetric shearMetricDeriv γs γs' γs'' 2 (√17) 1 2)
  trivial

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.TwoSidedGrazingAsymmetricExit3D.exists_twoSided_grazing_geodesic_distinct_exit_times' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_twoSided_grazing_geodesic_distinct_exit_times

/--
info: 'MathlibExt.Analysis.Scattering.TwoSidedGrazingAsymmetricExit3D.isTwoSided_γs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isTwoSided_γs

/--
info: 'MathlibExt.Analysis.Scattering.TwoSidedGrazingAsymmetricExit3D.not_symmetric_γs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_symmetric_γs

/--
info: 'MathlibExt.Analysis.Scattering.TwoSidedGrazingAsymmetricExit3D.ode_γs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ode_γs

/--
info: 'MathlibExt.Analysis.Scattering.TwoSidedGrazingAsymmetricExit3D.shearMetric_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shearMetric_pos

/--
info: 'MathlibExt.Analysis.Scattering.TwoSidedGrazingAsymmetricExit3D.shearMetric_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shearMetric_self

/--
info: 'MathlibExt.Analysis.Scattering.TwoSidedGrazingAsymmetricExit3D.shearMetric_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shearMetric_symm

/--
info: 'MathlibExt.Analysis.Scattering.TwoSidedGrazingAsymmetricExit3D.hasFDerivAt_shearMetric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_shearMetric

/--
info: 'MathlibExt.Analysis.Scattering.TwoSidedGrazingAsymmetricExit3D.norm_sq_γs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sq_γs
