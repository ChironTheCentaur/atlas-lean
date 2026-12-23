/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoxMollifierCaccioppoli3D

set_option autoImplicit false

/-! # Tests for `BoxMollifierCaccioppoli3D`

Axiom guards for the main results, and instantiations in dimension `3`.
-/

open MeasureTheory Filter Topology Metric
open MathlibExt.Analysis.Scattering.BoxMollifierCaccioppoli3D

/--
info: 'MathlibExt.Analysis.Scattering.BoxMollifierCaccioppoli3D.integral_moll' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_moll

/--
info: 'MathlibExt.Analysis.Scattering.BoxMollifierCaccioppoli3D.contDiff_mollify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_mollify

/--
info: 'MathlibExt.Analysis.Scattering.BoxMollifierCaccioppoli3D.fderiv_mollify_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_mollify_apply

/--
info: 'MathlibExt.Analysis.Scattering.BoxMollifierCaccioppoli3D.fderiv_mollify_apply_of_contDiff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_mollify_apply_of_contDiff

/--
info: 'MathlibExt.Analysis.Scattering.BoxMollifierCaccioppoli3D.mollify_congr_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mollify_congr_ball

/--
info: 'MathlibExt.Analysis.Scattering.BoxMollifierCaccioppoli3D.memLp_mollify_and_integral_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_mollify_and_integral_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.BoxMollifierCaccioppoli3D.tendsto_integral_norm_sq_mollify_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_integral_norm_sq_mollify_sub

/--
info: 'MathlibExt.Analysis.Scattering.BoxMollifierCaccioppoli3D.tendsto_setIntegral_norm_sq_mollify_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_setIntegral_norm_sq_mollify_sub

/--
info: 'MathlibExt.Analysis.Scattering.BoxMollifierCaccioppoli3D.laplacian_conv_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_conv_apply

/--
info: 'MathlibExt.Analysis.Scattering.BoxMollifierCaccioppoli3D.laplacian_comp_sub_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_comp_sub_left

/--
info: 'MathlibExt.Analysis.Scattering.BoxMollifierCaccioppoli3D.laplacian_mollify_eq_zero_of_weaklyHarmonic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_mollify_eq_zero_of_weaklyHarmonic

/--
info: 'MathlibExt.Analysis.Scattering.BoxMollifierCaccioppoli3D.laplacian_mollify_eq_zero_of_weaklyHarmonicOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_mollify_eq_zero_of_weaklyHarmonicOn

/--
info: 'MathlibExt.Analysis.Scattering.BoxMollifierCaccioppoli3D.laplacian_re_mollify_eq_zero_of_weaklyHarmonic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_re_mollify_eq_zero_of_weaklyHarmonic

/--
info: 'MathlibExt.Analysis.Scattering.BoxMollifierCaccioppoli3D.caccioppoli_pointwise' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms caccioppoli_pointwise

/--
info: 'MathlibExt.Analysis.Scattering.BoxMollifierCaccioppoli3D.caccioppoli_ineq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms caccioppoli_ineq

/--
info: 'MathlibExt.Analysis.Scattering.BoxMollifierCaccioppoli3D.caccioppoli_of_contDiff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms caccioppoli_of_contDiff

/-- The mollifier on `ℝ³` has unit mass. -/
example : (∫ z : EuclideanSpace ℝ (Fin 3), moll 1 z) = 1 := integral_moll one_pos

/-- Local `L²` convergence on `ℝ³`, instantiated on the unit ball inside the ball of radius 2. -/
example {f : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf : MemLp f 2 (volume.restrict (ball 0 2))) :
    Tendsto (fun ε : ℝ ↦ ∫ z in closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ‖mollify ε f z - f z‖ ^ 2) (𝓝[>] 0) (𝓝 0) :=
  tendsto_setIntegral_norm_sq_mollify_sub isOpen_ball (isCompact_closedBall 0 1)
    (closedBall_subset_ball (by norm_num)) hf
