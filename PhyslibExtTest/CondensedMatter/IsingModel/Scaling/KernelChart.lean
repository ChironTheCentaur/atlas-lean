/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.KernelChart
public import Mathlib

/-!
# Tests for `Scaling.KernelChart`

* The comparison `|log|sin z| - |Im z|| ≤ log 4 + 1 - log sin(Re z)` at the real point `z = π/2`
  and at `z = π/4 + i/2` (inside `|Im z| < 1`, where `KernelGaussian` gives nothing).
* `weightConst` is `weightConstL` at `L = log 4`.
* Axiom audit of the headlines.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.KernelChart

open Complex
open StatMech.Ising.Scaling.KernelChart StatMech.Ising.Scaling.KernelGaussian
open scoped Real

example : abs (Real.log ‖Complex.sin ((π / 2 : ℝ) : ℂ)‖ - |(((π / 2 : ℝ) : ℂ)).im|) ≤
    Real.log 4 + 1 - Real.log (Real.sin (((π / 2 : ℝ) : ℂ)).re) :=
  abs_log_norm_sin_sub_le_of_sin_re (by simp)

example : abs (Real.log ‖Complex.sin ((π / 4 : ℝ) + (1 / 2 : ℝ) * I)‖ -
      |(((π / 4 : ℝ) : ℂ) + (1 / 2 : ℝ) * I).im|) ≤
    Real.log 4 + 1 - Real.log (Real.sin (((π / 4 : ℝ) : ℂ) + (1 / 2 : ℝ) * I).re) := by
  refine abs_log_norm_sin_sub_le_of_sin_re ?_
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero,
    add_zero]
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

example (σ m κ : ℝ) (l : ℕ) : weightConst σ m κ l = weightConstL σ m κ (Real.log 4) l :=
  weightConst_eq σ m κ l

/--
info: 'StatMech.Ising.Scaling.KernelChart.abs_log_norm_sin_sub_le_of_sin_re' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms abs_log_norm_sin_sub_le_of_sin_re

/--
info: 'StatMech.Ising.Scaling.KernelChart.kernelWeight_le_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms kernelWeight_le_of

/--
info: 'StatMech.Ising.Scaling.KernelChart.kbound_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms kbound_of

/--
info: 'StatMech.Ising.Scaling.KernelChart.kbound_qiu_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms kbound_qiu_chart

/--
info: 'StatMech.Ising.Scaling.KernelChart.kbound_qiu_offRect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms kbound_qiu_offRect

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.KernelChart
