/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SeparatedMoment
public import Mathlib

/-!
# Tests for `Scaling.SeparatedMoment`

Axiom audit of 6 declarations (standard axioms only), and the explicit bound `1/512` on `ℤ³`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.SeparatedMoment

/--
info: 'StatMech.Ising.Scaling.Transfer.fieldMoment_two_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Transfer.fieldMoment_two_eq

/--
info: 'StatMech.Ising.Scaling.Transfer.fieldMoment_two_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Transfer.fieldMoment_two_ge

/--
info: 'StatMech.Ising.Scaling.Transfer.isingMoment_two_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Transfer.isingMoment_two_ge

/--
info: 'StatMech.Ising.Scaling.Transfer.dist_of_innerTest_annulusTest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Transfer.dist_of_innerTest_annulusTest

/--
info: 'StatMech.Ising.Scaling.Transfer.isingMoment_separated_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Transfer.isingMoment_separated_pos

/--
info: 'StatMech.Ising.Scaling.Transfer.fieldMoment_separated_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Transfer.fieldMoment_separated_ge

open Filter StatMech.Ising.Scaling StatMech.Ising.Scaling.Transfer in
/-- On `ℤ³` the bound is `1/512`, for scales infinitely many of which are spread. -/
example [MomentScales 3]
    (hs : ∃ᶠ n in atTop, SpreadScale 3 (isingSubseq (by norm_num : 2 < 3) n))
    {t : Fin 2 → (Fin 3 → ℝ) → ℝ} (ht : ∀ i, Continuous (t i)) (h0 : ∀ i y, 0 ≤ t i y)
    (hf : ∀ y, ‖y‖ ≤ 1 / 8 → t 0 y = 1) (hg : ∀ y, 3 / 4 ≤ ‖y‖ → ‖y‖ ≤ 5 → t 1 y = 1) :
    (1 / 512 : ℝ) ≤ isingMoment (by norm_num : 2 < 3) 2 (fun _ => 6) t := by
  have h := isingMoment_two_ge (by norm_num : 2 < 3) hs (A := fun _ => 6) (by norm_num)
    (by norm_num) ht h0 hf hg
  norm_num at h ⊢
  exact h

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.SeparatedMoment
