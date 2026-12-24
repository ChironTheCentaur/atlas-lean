/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.BubbleUrsell
public import Mathlib

/-!
# Tests for `Scaling.BubbleUrsell`

Axiom audit (standard axioms only) and the meaning of the bubble bound.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.BubbleUrsell

/--
info: 'StatMech.Ising.Scaling.Field.critG_le_of_far' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.critG_le_of_far

/--
info: 'StatMech.Ising.Scaling.Field.exists_critG_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.exists_critG_ge

/--
info: 'StatMech.Ising.Scaling.Field.exists_defect_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.exists_defect_ge

open StatMech.Lattice StatMech.Ising.Scaling StatMech.Ising.Scaling.Field in
/-- The bubble bound written out. -/
example (C : ℝ) (n : ℕ) : BubbleBound C n ↔
    (n : ℝ) ^ 3 * ∑ x ∈ symBox 3 n, critG 3 x ^ 2 ≤ C * (∑ x ∈ symBox 3 n, critG 3 x) ^ 2 :=
  Iff.rfl

open StatMech.Ising.Scaling.Field StatMech.Ising.Scaling.AngularInduction in
/-- At a single scale the bubble bound holds with some constant: the content of the hypothesis is
one constant for infinitely many scales. -/
example (n : ℕ) : ∃ C, BubbleBound C n :=
  ⟨(n : ℝ) ^ 3 * critBubble n / chi 3 n ^ 2, by
    unfold BubbleBound
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 (chi_pos two_lt_three n).ne')]⟩

/-- When all four sites agree the defect is `3 - 1 = 2`. -/
example (x : StatMech.Lattice.Site 3) : StatMech.Ising.Scaling.Field.defect x x x x = 2 := by
  simp only [StatMech.Ising.Scaling.Field.defect, StatMech.Ising.Scaling.Field.critG_self,
    StatMech.Ising.Scaling.Field.fourCorr, StatMech.Ising.spin_sq, one_mul]
  norm_num

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.BubbleUrsell
