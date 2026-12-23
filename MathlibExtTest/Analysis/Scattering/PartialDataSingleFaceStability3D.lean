/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.PartialDataSingleFaceStability3D
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open MathlibExt.Analysis.Scattering.PartialDataSingleFaceStability3D
open scoped ContDiff

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceStability3D.ballWeight_lipschitz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ballWeight_lipschitz

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceStability3D.integral_inner_mul_ballWeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_inner_mul_ballWeight

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceStability3D.integral_euler_mul_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_euler_mul_eq

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceStability3D.pd_pd_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_pd_comm

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceStability3D.laplacian_euler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_euler

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceStability3D.laplacian_euler_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_euler_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceStability3D.hasDerivAt_J' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_J

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceStability3D.hasDerivAt_J_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_J_exp

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceStability3D.J_eq_setIntegral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms J_eq_setIntegral

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceStability3D.J_euler_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms J_euler_symm

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceStability3D.J_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms J_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceStability3D.convexOn_log_J' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms convexOn_log_J

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceStability3D.J_three_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms J_three_ball

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceStability3D.threeBallExponent_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms threeBallExponent_mem

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceStability3D.harmonic_three_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms harmonic_three_ball

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceStability3D.laplacian_comp_add_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_comp_add_left

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceStability3D.setIntegral_closedBall_translate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setIntegral_closedBall_translate

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceStability3D.harmonic_three_ball_centre' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms harmonic_three_ball_centre

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSingleFaceStability3D.harmonic_propagation_of_smallness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms harmonic_propagation_of_smallness

/-- Non-vacuity in `ℝ³`: the constant `1` satisfies every hypothesis of the three-ball
inequality, so the statement is not vacuous. -/
example :
    ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2, (fun _ ↦ (1 : ℝ)) x ^ 2 ≤
      (∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, (fun _ ↦ (1 : ℝ)) x ^ 2) ^
          threeBallExponent 1 2 3 *
        (∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 3, (fun _ ↦ (1 : ℝ)) x ^ 2) ^
          (1 - threeBallExponent 1 2 3) :=
  harmonic_three_ball (R := 4) contDiff_const (fun _ _ ↦ by simp) one_pos one_lt_two
    (by norm_num) (by norm_num)

/-- The Hadamard exponent at radii `1, 2, 4` is `1 / 2`. -/
example : threeBallExponent 1 2 4 = 1 / 2 := by
  unfold threeBallExponent
  rw [show (4 : ℝ) / 2 = 2 by norm_num, show (4 : ℝ) / 1 = 2 ^ 2 by norm_num, Real.log_pow]
  have : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp
  norm_num
