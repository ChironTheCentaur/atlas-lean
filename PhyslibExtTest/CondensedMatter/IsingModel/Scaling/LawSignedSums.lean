/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSignedSums
public import Mathlib

/-!
# Tests for `Scaling.LawSignedSums`

Necessity controls (each backs a FALSE plant of the gate):
* two overlapping tests `f₀ = f₁ = 1` with signs `+1, +1` give `|f₀ + f₁| = 2 > 1`, so the sup
  bound of `abs_sum_le_of_disjoint` needs disjoint supports;
* coefficient `2` on one test `f = 1` gives `2 > 1`, so it needs `|c| ≤ 1`;
* the list test of `[(1, b, 1)]` is the base test itself (`sumTest` is not off by a sign).

Axiom audit of all sixteen theorems.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSignedSums

open StatMech.Ising.Scaling.Law StatMech.Ising.Scaling.Law.Polar

/-- Control: overlapping supports break the sup bound. -/
example : ¬ |(1 : ℝ) * 1 + 1 * 1| ≤ 1 := by norm_num

/-- Control: a coefficient of size `2` breaks the sup bound. -/
example : ¬ |(2 : ℝ) * 1| ≤ 1 := by norm_num

/-- Control: a one-entry list with coefficient `1` and the identity is the base test. -/
example {d : ℕ} {B : Type*} (base : B → SuppBase d) (b : B) (z : Fin d → ℝ) :
    sumTest base [((1 : ℤ), b, (1 : symGroup d))] z = (base b).f z := by
  simp [sumTest]; rfl

/--
info: 'StatMech.Ising.Scaling.Law.Polar.latticeField_finsetSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms latticeField_finsetSum

/--
info: 'StatMech.Ising.Scaling.Law.Polar.ae_eval_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ae_eval_eq_sum

/--
info: 'StatMech.Ising.Scaling.Law.Polar.abs_sum_le_of_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms abs_sum_le_of_disjoint

/--
info: 'StatMech.Ising.Scaling.Law.Polar.sumTest_nil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms sumTest_nil

/--
info: 'StatMech.Ising.Scaling.Law.Polar.sumTest_cons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms sumTest_cons

/--
info: 'StatMech.Ising.Scaling.Law.Polar.sumTest_append' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms sumTest_append

/--
info: 'StatMech.Ising.Scaling.Law.Polar.sumTest_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms sumTest_scale

/--
info: 'StatMech.Ising.Scaling.Law.Polar.sumTest_push' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms sumTest_push

/--
info: 'StatMech.Ising.Scaling.Law.Polar.continuous_sumTest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms continuous_sumTest

/--
info: 'StatMech.Ising.Scaling.Law.Polar.bdd_sumTest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bdd_sumTest

/--
info: 'StatMech.Ising.Scaling.Law.Polar.sumTest_flatMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms sumTest_flatMap

/--
info: 'StatMech.Ising.Scaling.Law.Polar.f_eq_sumTest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms f_eq_sumTest

/--
info: 'StatMech.Ising.Scaling.Law.Polar.exists_index_signedSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_index_signedSum

/--
info: 'StatMech.Ising.Scaling.Law.Polar.exists_index_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_index_single

/--
info: 'StatMech.Ising.Scaling.Law.Polar.exists_index_of_suppFamily' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_index_of_suppFamily

/--
info: 'StatMech.Ising.Scaling.Law.Polar.hsum_of_sumFamily' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms hsum_of_sumFamily

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSignedSums
