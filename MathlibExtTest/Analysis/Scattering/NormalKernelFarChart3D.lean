/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NormalKernelFarChart3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.NormalKernelFarChart3D`
-/

namespace MathlibExtTest.NormalKernelFarChart3D

open Real MathlibExt.Analysis.Scattering.NormalKernelFarChart3D

/-- The profile bound at a sample far pair: `r = 1`, `L = 1`, `D = 4`, `d = 1`, `ρ = 1`. -/
example : (1 : ℝ) ^ 0 * exp (-1 * 1) ≤
    farConst 1 1 0 1 * exp (-(1 / 8) * 4) * exp (-(1 / (4 * 1)) * 1) / 1 ^ 1 :=
  far_profile_le 0 1 one_pos one_pos (by norm_num) one_pos (by norm_num)

/-- The ruled pair rate. -/
example : 2 * (104 : ℝ) / 13 / 8 = 2 := by rw [ruled_pair_rate]; norm_num

/-- Control: without `D/4 ≤ d` there is no uniform bound: at `d = 0` the left side is `1`, while
`e^{-(1/8) D} → 0`. -/
example : ¬ ∀ D : ℝ, (0 : ℝ) ^ 0 * exp (-1 * 0) ≤ farConst 1 1 0 0 * exp (-(1 / 8) * D) := by
  intro h
  have := h 80
  simp [farConst] at this
  have h2 : exp (-(1 / 8) * 80 : ℝ) < exp 0 := exp_lt_exp.2 (by norm_num)
  rw [exp_zero] at h2
  norm_num at h2 this

/-- info: 'MathlibExt.Analysis.Scattering.NormalKernelFarChart3D.far_profile_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms far_profile_le

/-- info: 'MathlibExt.Analysis.Scattering.NormalKernelFarChart3D.cExpKernel_of_far' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cExpKernel_of_far

/-- info: 'MathlibExt.Analysis.Scattering.NormalKernelFarChart3D.trueNormalKernelDecay_of_far'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms trueNormalKernelDecay_of_far

end MathlibExtTest.NormalKernelFarChart3D
