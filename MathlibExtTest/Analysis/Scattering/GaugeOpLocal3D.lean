/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.GaugeOpLocal3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.GaugeOpLocal3D`
-/

open MathlibExt.Analysis.Scattering.GaugeOpLocal3D

/-- The uniform constant is nonnegative for `F > 0`, `B ≥ 0`. -/
example (F B : ℝ) (hF : 0 < F) (hB : 0 ≤ B) : 0 ≤ gaugeA F B := by
  unfold gaugeA; positivity

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOpLocal3D.fourier_op_toLp'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fourier_op_toLp

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOpLocal3D.fourier_op'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fourier_op

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOpLocal3D.fourier_op_ae'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fourier_op_ae

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOpLocal3D.fourier_gaugeOp_ae'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fourier_gaugeOp_ae

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOpLocal3D.gaugeKer_neg'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gaugeKer_neg

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOpLocal3D.frozenKernel_gaugeKer_corr'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frozenKernel_gaugeKer_corr

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOpLocal3D.abs_le_of_bend'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_le_of_bend

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOpLocal3D.kerConst_gaugeQP_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kerConst_gaugeQP_le

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOpLocal3D.frozenKernel_gaugeKerMat_unif'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frozenKernel_gaugeKerMat_unif

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOpLocal3D.frozenKernel_op_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frozenKernel_op_eq

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOpLocal3D.h1_gaugeComm_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms h1_gaugeComm_le

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOpLocal3D.negSob1_coordDeriv_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms negSob1_coordDeriv_le

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOpLocal3D.negSob1_coeff_deriv_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms negSob1_coeff_deriv_le

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOpLocal3D.dM_symbol_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dM_symbol_le

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOpLocal3D.negSob1_errOp_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms negSob1_errOp_le

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOpLocal3D.h1_dM_errOp_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms h1_dM_errOp_le
