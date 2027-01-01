/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.GaugeOpTrue3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.GaugeOpTrue3D`
-/

open MathlibExt.Analysis.Scattering.GaugeOpTrue3D

/-- The bound on the frozen entries is positive. -/
example (F κ : ℝ) (hF : 0 ≤ F) (hκ : 0 ≤ κ) : 0 < dFr F κ := by
  unfold dFr; have := Real.pi_pos; positivity

open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (E3) in
/-- Prepending a direction to the multi-index multiplies the symbol by `2πi ν_m`. -/
example (F : ℝ) (m : Fin 3) (ν : E3) :
    msym F [m] ν = 2 * Real.pi * Complex.I * ((ν m : ℝ) : ℂ) * msym F [] ν :=
  msym_cons F m [] ν

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOpTrue3D.inner_toLp_deriv'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inner_toLp_deriv

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOpTrue3D.weak_mul_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weak_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOpTrue3D.fourier_pOp_cons'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fourier_pOp_cons

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOpTrue3D.norm_pOp_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_pOp_le

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOpTrue3D.hasD_wv'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasD_wv

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOpTrue3D.norm_wv_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_wv_le

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOpTrue3D.h1_trueOp_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms h1_trueOp_le

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOpTrue3D.sum_alphaF'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_alphaF

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOpTrue3D.sum_betaF'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_betaF

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOpTrue3D.trueOp_frozen'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms trueOp_frozen

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOpTrue3D.trueOp_add_left'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms trueOp_add_left

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOpTrue3D.trueOp_add_right'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms trueOp_add_right

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOpTrue3D.mulOp_trueOp'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mulOp_trueOp

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOpTrue3D.wSq_add3'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wSq_add3

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOpTrue3D.cutOff_mul_const'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cutOff_mul_const

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOpTrue3D.h1_locErr_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms h1_locErr_le

/--
info: 'MathlibExt.Analysis.Scattering.GaugeOpTrue3D.inner_conj_mul_deriv'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inner_conj_mul_deriv
