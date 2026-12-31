/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ScatBoxCoordChange3D
import MathlibExt.Analysis.Scattering.ScatBoxOverlapOp3D

/-!
# Tests for the 4f-A overlap term (`ScatBoxCoordChange3D`, `ScatBoxOverlapOp3D`)
-/

open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (E3)
open MathlibExt.Analysis.Scattering.ScatBoxCoordChange3D
open MathlibExt.Analysis.Scattering.ScatBoxOverlapOp3D

/-- The smallness hypothesis of the overlap bound is met by the identity frame change (`ε = 0`),
and then the difference symbol vanishes. -/
example : ‖ContinuousLinearMap.id ℝ E3 - ContinuousLinearMap.id ℝ E3‖ ≤ 0 := by simp

example (F : ℝ) (ν : E3) : cDiff F (ContinuousLinearMap.id ℝ E3) ν = 0 := by
  simp [cDiff]

/-- A non-trivial frame change: the dilation `(1 + 1/8) · id` has `‖G − 1‖ ≤ 1/8 ≤ 1/4`. -/
example : ‖((1 + 1 / 8 : ℝ) • ContinuousLinearMap.id ℝ E3) - ContinuousLinearMap.id ℝ E3‖ ≤
    1 / 8 := by
  rw [show ((1 + 1 / 8 : ℝ) • ContinuousLinearMap.id ℝ E3) - ContinuousLinearMap.id ℝ E3 =
    (1 / 8 : ℝ) • ContinuousLinearMap.id ℝ E3 by module]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E3)
  nlinarith

/--
info: 'MathlibExt.Analysis.Scattering.ScatBoxCoordChange3D.compAff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms compAff

/--
info: 'MathlibExt.Analysis.Scattering.ScatBoxCoordChange3D.norm_compAff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_compAff

/--
info: 'MathlibExt.Analysis.Scattering.ScatBoxCoordChange3D.fourier_comp_aff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fourier_comp_aff

/--
info: 'MathlibExt.Analysis.Scattering.ScatBoxCoordChange3D.fourier_compAff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fourier_compAff

/--
info: 'MathlibExt.Analysis.Scattering.ScatBoxCoordChange3D.mOp_compAff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mOp_compAff

/--
info: 'MathlibExt.Analysis.Scattering.ScatBoxOverlapOp3D.boxMiddle_in_j' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms boxMiddle_in_j

/--
info: 'MathlibExt.Analysis.Scattering.ScatBoxOverlapOp3D.trueOp_eq_trueOpM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms trueOp_eq_trueOpM

/--
info: 'MathlibExt.Analysis.Scattering.ScatBoxOverlapOp3D.h1_trueOpM_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms h1_trueOpM_le

/--
info: 'MathlibExt.Analysis.Scattering.ScatBoxOverlapOp3D.trueOpM_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms trueOpM_sub

/--
info: 'MathlibExt.Analysis.Scattering.ScatBoxOverlapOp3D.norm_cDiff_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_cDiff_le

/--
info: 'MathlibExt.Analysis.Scattering.ScatBoxOverlapOp3D.h1_overlap_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms h1_overlap_le

/--
info: 'MathlibExt.Analysis.Scattering.ScatBoxOverlapOp3D.overlap_gauge_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms overlap_gauge_shape
