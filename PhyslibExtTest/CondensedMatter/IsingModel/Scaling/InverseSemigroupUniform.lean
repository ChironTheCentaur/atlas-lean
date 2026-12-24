/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.InverseSemigroupUniform
public import Mathlib

/-!
# Tests for `Scaling.InverseSemigroupUniform`

Necessity controls (each backs a FALSE-statement plant of the gate):
* the constant `1` in `domR`: at `b = 0`, `x = 1`, `n = 1` the first piece is `1` and the
  Stieltjes sum is `0`.
* the direction of `cutR_anti`: `cutR 1 (1/2) = 0 < cutR 0 (1/2)`.

Axiom audit of the headlines.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.InverseSemigroupUniform

open StatMech.Ising.Scaling.ReflectionSemigroup

/-- Control: without the `1`, the dominating function fails at `b = 0`, `x = 1`, `n = 1`. -/
example : ¬ pieceR 0 0 1 ≤ stCoef 0 0 * cutR (((0 : ℕ) : ℝ) - 1) 1 := by
  have h1 : cutR (((0 : ℕ) : ℝ) - 1) 1 = 1 :=
    cutR_eq_one (by rw [show -(((0 : ℕ) : ℝ) - 1) - 1 = 0 by norm_num, Real.exp_zero])
  have h0 : cutR ((0 : ℕ) : ℝ) 1 = 0 := cutR_eq_zero (by simp)
  rw [pieceR_zero, difR, h1, h0, stCoef]
  norm_num

/-- Control: the cutoffs do not increase in `L`. -/
example : ¬ cutR 0 (1 / 2) ≤ cutR 1 (1 / 2) := by
  have h1 : cutR 1 (1 / 2) = 0 := cutR_eq_zero (by
    have := Real.exp_neg_one_lt_half; linarith)
  rw [h1, cutR_eq_clamp]
  have he : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hpos : 0 < (1 - 1 / 2 * Real.exp 0) / (1 - Real.exp (-1)) := by
    rw [Real.exp_zero]; apply div_pos <;> linarith
  intro h
  have : 0 < min 1 ((1 - 1 / 2 * Real.exp 0) / (1 - Real.exp (-1))) := lt_min one_pos hpos
  linarith [le_max_right (0 : ℝ) (min 1 ((1 - 1 / 2 * Real.exp 0) / (1 - Real.exp (-1))))]

/--
info: 'StatMech.Ising.Scaling.ReflectionSemigroup.cutR_eq_clamp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cutR_eq_clamp

/--
info: 'StatMech.Ising.Scaling.ReflectionSemigroup.cutR_anti' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cutR_anti

/--
info: 'StatMech.Ising.Scaling.ReflectionSemigroup.difR_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms difR_nonneg

/--
info: 'StatMech.Ising.Scaling.ReflectionSemigroup.pieceR_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms pieceR_le

/--
info: 'StatMech.Ising.Scaling.ReflectionSemigroup.sum_exp_difR_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms sum_exp_difR_add

/--
info: 'StatMech.Ising.Scaling.ReflectionSemigroup.sum_pieceR_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms sum_pieceR_le

/--
info: 'StatMech.Ising.Scaling.ReflectionSemigroup.norm_cfc_apply_le_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_cfc_apply_le_of_le

/--
info: 'StatMech.Ising.Scaling.ReflectionSemigroup.cfc_dom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cfc_dom

/--
info: 'StatMech.Ising.Scaling.ReflectionSemigroup.norm_invSemi_le_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_invSemi_le_uniform

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.InverseSemigroupUniform
