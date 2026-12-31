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

/-- Control: without the Gaussian in `μ` the `1/s²` factor is unbounded under the same lower
bound on `|μ s| + κ s² + |s|` (take `s → 0`, `μ = 1/s`). -/
example : ¬ ∃ C : ℝ, ∀ μ s : ℝ, s ≠ 0 → 1 ≤ |μ * s| + 1 * s ^ 2 + |s| → (s ^ 2)⁻¹ ≤ C := by
  rintro ⟨C, hC⟩
  set s : ℝ := 1 / (|C| + 1) with hs
  have hs0 : 0 < s := by positivity
  have h := hC (1 / s) s hs0.ne' (by
    rw [show 1 / s * s = 1 by field_simp, abs_one]; nlinarith [abs_nonneg s, sq_nonneg s])
  have : (s ^ 2)⁻¹ = (|C| + 1) ^ 2 := by rw [hs]; field_simp
  rw [this] at h
  nlinarith [le_abs_self C, abs_nonneg C]

/-- info: 'MathlibExt.Analysis.Scattering.NormalKernelFarDecay3D.inv_sq_gauss_le' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms inv_sq_gauss_le

/-- info: 'MathlibExt.Analysis.Scattering.NormalKernelFarDecay3D.sheet_le' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sheet_le

/-- info: 'MathlibExt.Analysis.Scattering.NormalKernelFarDecay3D.launchKernel_abs_le' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms launchKernel_abs_le

/-- info: 'MathlibExt.Analysis.Scattering.NormalKernelFarDecay3D.sheet_le_slack' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sheet_le_slack

/-- info: 'MathlibExt.Analysis.Scattering.NormalKernelFarDecay3D.inv_abs_s_le' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms inv_abs_s_le

/-- info: 'MathlibExt.Analysis.Scattering.NormalKernelFarDecay3D.poly_gauss_le' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms poly_gauss_le

/-- info: 'MathlibExt.Analysis.Scattering.NormalKernelFarDecay3D.sq_gauss_le' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sq_gauss_le

/-- info: 'MathlibExt.Analysis.Scattering.NormalKernelFarDecay3D.poly_sheet_le' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms poly_sheet_le

/-- info: 'MathlibExt.Analysis.Scattering.NormalKernelFarDecay3D.hasFDerivAt_sheet_quot' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hasFDerivAt_sheet_quot

/-- info: 'MathlibExt.Analysis.Scattering.NormalKernelFarDecay3D.sheet_hasFDerivAt_le' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sheet_hasFDerivAt_le

/-- info: 'MathlibExt.Analysis.Scattering.NormalKernelFarDecay3D.sheet_hasFDerivAt_le_ruled' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sheet_hasFDerivAt_le_ruled

/-- info: 'MathlibExt.Analysis.Scattering.NormalKernelFarDecay3D.twoSheet_hasFDerivAt_le' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms twoSheet_hasFDerivAt_le

/-- The ruled slack holds at `ε₁ = 1/20` and fails at `ε₁ = 1/12`. -/
example : SlackRuled (1 / 20) := ⟨by norm_num, le_refl _⟩

example : ¬ SlackRuled (1 / 12) := fun h => by have := h.2; norm_num at this

/-- Control: the ruled rate `2F/13` (pair rate `F/52`) is not available at slack `ε₁ = 1/4`:
`2/13 > 1/(6 · 5/4)`. -/
example : ¬ (2 / 13 : ℝ) ≤ 1 / (6 * (1 + 1 / 4)) := by norm_num

end MathlibExtTest.NormalKernelFarDecay3D
