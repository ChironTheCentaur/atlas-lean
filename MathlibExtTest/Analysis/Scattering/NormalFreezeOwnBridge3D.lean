/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NormalFreezeOwnBridge3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.NormalFreezeOwnBridge3D`
-/

open Real MathlibExt.Analysis.Scattering.NormalFreezeOwnBridge3D

/-- The constant is the brief's `6 opConst (c/4) F (C_B + 8 C_ε)(M + 4G/c)`. -/
example (c F M G Cε CB : ℝ) (hc : 0 < c) :
    freezeOwnConst c F M G Cε CB = 6 * opConst (c / 4) F * ((CB + 8 * Cε) * (M + 4 * G / c)) := by
  unfold freezeOwnConst
  have : c / 2 / 2 = c / 4 := by ring
  rw [this]; field_simp; ring

/-- `opConst c F = 4πF/c² + 8π/c`. -/
example (c F : ℝ) : opConst c F = 4 * π * F / c ^ 2 + 8 * π / c := by
  unfold opConst; ring

/-- The weight of `h1FSq` is `F² + 4π²|ξ|²` (`‖∇f‖² + F² ‖f‖²` for Mathlib's `𝓕`). -/
example (F t : ℝ) (ht : 0 ≤ t) :
    4 * (√(F ^ 2 / 4 + π ^ 2 * t)) ^ 2 = F ^ 2 + 4 * π ^ 2 * t := by
  rw [Real.sq_sqrt (by positivity)]; ring

/-! Axiom guards. -/

/-- info: 'MathlibExt.Analysis.Scattering.NormalFreezeOwnBridge3D.normalFreezeOwn_of_rate' depends
on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms normalFreezeOwn_of_rate

/-- info: 'MathlibExt.Analysis.Scattering.NormalFreezeOwnBridge3D.RateNumerator.expKernel' depends
on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RateNumerator.expKernel

/-- info: 'MathlibExt.Analysis.Scattering.NormalFreezeOwnBridge3D.expKernel_cutoff' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms expKernel_cutoff

/-- info: 'MathlibExt.Analysis.Scattering.NormalFreezeOwnBridge3D.cutoff_op_ae' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cutoff_op_ae

/-- info: 'MathlibExt.Analysis.Scattering.NormalFreezeOwnBridge3D.h1FNorm_sum_le' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms h1FNorm_sum_le

/-- info: 'MathlibExt.Analysis.Scattering.NormalFreezeOwnBridge3D.kernel_cut_eq' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms kernel_cut_eq
