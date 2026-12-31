/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ScatCommutatorBound3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ScatCommutatorBound3D`

* The hypothesis classes are inhabited: the zero kernel is a `FrozenKernel` and a constant is a
  `CutOff` with `G = 0`; for a constant cut-off the commutator bound gives `[φ, T] = 0`.
* Axiom guards for every theorem of the module.
-/

open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (E3)
open MathlibExt.Analysis.Scattering.ScatCommutatorBound3D
open MeasureTheory Real

local notation "L2" => Lp (α := E3) ℂ 2

theorem zero_frozen : FrozenKernel (fun _ _ => 0) (fun _ _ => 0) 0 1 where
  c_pos := one_pos
  A_nonneg := le_rfl
  meas := measurable_const
  meas' _ := measurable_const
  deriv _ _ _ := hasFDerivAt_const _ _
  le _ _ := by simp
  le' _ _ _ := by simp

theorem const_cutOff : CutOff (fun _ => (1 : ℝ)) 1 0 where
  diff := differentiable_const _
  bound _ := by simp
  grad _ := by simp

example {K : E3 → E3 → ℂ} {K' : E3 → E3 → (E3 →L[ℝ] ℂ)} {A c : ℝ} (h : FrozenKernel K K' A c)
    (u : L2) : h.comm const_cutOff u = 0 := by
  have := h.norm_commutator_le const_cutOff u
  rw [mul_zero, zero_mul, mul_zero, zero_mul] at this
  exact norm_le_zero_iff.1 this

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.schur_op_commutator'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.schur_op_commutator

/--
info: 'MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.schur_op_congr'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.schur_op_congr

/--
info: 'MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.norm_mul_decayProf_three'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.norm_mul_decayProf_three

/--
info: 'MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.CutOff.G_nonneg'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.CutOff.G_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.CutOff.measurable'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.CutOff.measurable

/--
info: 'MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.CutOff.lipschitz'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.CutOff.lipschitz

/--
info: 'MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.FrozenKernel.schurRe'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.FrozenKernel.schurRe

/--
info: 'MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.FrozenKernel.schurIm'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.FrozenKernel.schurIm

/--
info: 'MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.FrozenKernel.commK_cexp'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.FrozenKernel.commK_cexp

/--
info: 'MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.FrozenKernel.commK_op_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.FrozenKernel.commK_op_eq

/--
info: 'MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.cexp_h1_bound'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.cexp_h1_bound

/--
info: 'MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.sum_sq_matrix_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.sum_sq_matrix_le

/--
info: 'MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.FrozenKernel.norm_commutator_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.FrozenKernel.norm_commutator_le

/--
info: 'MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.FrozenKernel.weak_commutator_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.FrozenKernel.weak_commutator_le

/--
info: 'MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.FrozenKernel.h1_commutator_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.FrozenKernel.h1_commutator_le

/--
info: 'MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.boxMap_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.boxMap_zero

/--
info: 'MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.boxMap_one'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.boxMap_one

/--
info: 'MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.boxMap_two'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.boxMap_two

/--
info: 'MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.hasFDerivAt_boxMap'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.hasFDerivAt_boxMap

/--
info: 'MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.norm_sq_E3''
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.norm_sq_E3'

/--
info: 'MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.dsc_boxMap_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.dsc_boxMap_le

/--
info: 'MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.fderiv_boxLin_apply'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.fderiv_boxLin_apply

/--
info: 'MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.cutOff_boxMap'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.cutOff_boxMap

/--
info: 'MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.abs_phiOf_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.abs_phiOf_le

/--
info: 'MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.exists_cutOff_phiOf'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.exists_cutOff_phiOf

/--
info: 'MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.scat_commutator_bound'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.scat_commutator_bound
