/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NormalKernelFarDecay3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.NormalKernelFarDecay3D`
-/

namespace MathlibExtTest.NormalKernelFarDecay3D

open Real MathlibExt.Analysis.Scattering.NormalKernelFarDecay3D

/-- The quadratic inequality at a sample point (`κ = 2`, `μ = -3`, `s = 1`, `ε = 1/20`). -/
example : (1 / 5 : ℝ) * (|(-3) * 1| + 2 * 1 ^ 2) + (1 / 100) * (2 * 1 ^ 2 + (-3) ^ 2 / 2) ≤
    (-3) * 1 + (1 - 1 / 20) * 2 * 1 ^ 2 + (-3) ^ 2 / (2 * 2) :=
  quad_lower (by norm_num) (by norm_num)

/-- Control: the rate `1/4` (above the threshold `√5 - 2`) fails the homogeneous form. -/
example : ¬ ∀ a b : ℝ, (1 / 4) * (|a * b| + b ^ 2) ≤ a * b + b ^ 2 + a ^ 2 / 2 := by
  intro h
  have := h (-5 / 4) 1
  rw [show (-5 / 4 : ℝ) * 1 = -(5 / 4) by norm_num, abs_neg, abs_of_pos (by norm_num)] at this
  norm_num at this

/-- Control: bend slack `ε = 1/4` with rate `1/5` fails (it needs `ε ≤ 1/20`-type smallness). -/
example : ¬ ∀ a b : ℝ, (1 / 5) * (|a * b| + b ^ 2) ≤ a * b + (1 - 1 / 4) * b ^ 2 + a ^ 2 / 2 := by
  intro h
  have := h (-6 / 5) 1
  rw [show (-6 / 5 : ℝ) * 1 = -(6 / 5) by norm_num, abs_neg, abs_of_pos (by norm_num)] at this
  norm_num at this

/-- info: 'MathlibExt.Analysis.Scattering.NormalKernelFarDecay3D.quad_lower_hom' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms quad_lower_hom

/-- info: 'MathlibExt.Analysis.Scattering.NormalKernelFarDecay3D.quad_lower' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms quad_lower

/-- info: 'MathlibExt.Analysis.Scattering.NormalKernelFarDecay3D.quad_absorb_linear' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms quad_absorb_linear

/-- info: 'MathlibExt.Analysis.Scattering.NormalKernelFarDecay3D.weight_conj_le' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms weight_conj_le

/-- info: 'MathlibExt.Analysis.Scattering.NormalKernelFarDecay3D.quarter_gaussian_no_decay' depends
on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms quarter_gaussian_no_decay

end MathlibExtTest.NormalKernelFarDecay3D
