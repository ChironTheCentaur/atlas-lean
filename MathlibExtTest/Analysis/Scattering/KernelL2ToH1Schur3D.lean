/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D`

* The control: the profile `e^{-c|z|} |z|^{-p}` is integrable on `ℝ³` exactly when `p < 3`; at
  `p = 3` it is not.
* The two radial constants, `4π / c²` and `4π / c`.
* Axiom guards for every theorem of the module.
-/

open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (E3)
open MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D
open MeasureTheory Real

example {c p : ℝ} (hc : 0 < c) : Integrable (decayProf c p) ↔ p < 3 :=
  integrable_decayProf_iff hc

example {c : ℝ} (hc : 0 < c) : ¬ Integrable (decayProf c 3) := by
  rw [integrable_decayProf_iff hc]; norm_num

example {c : ℝ} (hc : 0 < c) : ∫ z, decayProf c 1 z = 4 * π / c ^ 2 := integral_decayProf_one hc

example {c : ℝ} (hc : 0 < c) : ∫ z, decayProf c 2 z = 4 * π / c := integral_decayProf_two hc

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.decayProf_nonneg'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.decayProf_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.finrank_E3'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.finrank_E3

/--
info: 'MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.radial_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.radial_eq

/--
info: 'MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.integrable_decayProf_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.integrable_decayProf_iff

/--
info: 'MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.integral_decayProf'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.integral_decayProf

/--
info: 'MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.integral_decayProf_one'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.integral_decayProf_one

/--
info: 'MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.integral_decayProf_two'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.integral_decayProf_two

/--
info: 'MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.integral_deriv_mul_singular_prof'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.integral_deriv_mul_singular_prof

/--
info: 'MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.decayProf_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.decayProf_zero

/--
info: 'MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.decayProf_one_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.decayProf_one_eq

/--
info: 'MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.ExpKernel.schur'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.ExpKernel.schur

/--
info: 'MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.ExpKernel.measurable_dK'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.ExpKernel.measurable_dK

/--
info: 'MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.ExpKernel.dK_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.ExpKernel.dK_le

/--
info: 'MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.ExpKernel.schur_deriv'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.ExpKernel.schur_deriv

/--
info: 'MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.ExpKernel.op_ae'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.ExpKernel.op_ae

/--
info: 'MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.ExpKernel.norm_op_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.ExpKernel.norm_op_le

/--
info: 'MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.ExpKernel.norm_derivOp_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.ExpKernel.norm_derivOp_le

/--
info: 'MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.ExpKernel.inner_op_lineDeriv'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.ExpKernel.inner_op_lineDeriv

/--
info: 'MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.ExpKernel.weak_bound'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.ExpKernel.weak_bound

/--
info: 'MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.CExpKernel.re'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.CExpKernel.re

/--
info: 'MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.CExpKernel.im'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.CExpKernel.im

/--
info: 'MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.CExpKernel.op_ae'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.CExpKernel.op_ae

/--
info: 'MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.CExpKernel.norm_op_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.CExpKernel.norm_op_le

/--
info: 'MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.CExpKernel.weak_bound'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.CExpKernel.weak_bound

/--
info: 'MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.matrix_bounds'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D.matrix_bounds
