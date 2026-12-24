/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.FourCurrents.Bridge
public import Mathlib

/-!
# Tests for `FourCurrents.Bridge`

Axiom audit (standard axioms only) and a count.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.FourCurrents.Bridge

/--
info: 'StatMech.Ising.FourCurrents.weight_mul_card' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.FourCurrents.weight_mul_card

/--
info: 'StatMech.Ising.FourCurrents.hasSum_quad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.FourCurrents.hasSum_quad

/--
info: 'StatMech.Ising.FourCurrents.hasSum_colourings' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.FourCurrents.hasSum_colourings

open StatMech.Ising.FourCurrents in
/-- With no edges there is one colouring, and it has no sources. -/
example : pairCount (V := Bool) (ι := Empty) (fun e => e.elim) (fun _ => ∅)
    (fun _ _ => True) = 1 := by
  have h : ∀ A : Finset Empty, StatMech.Sharpness.RandomCurrent.sources (V := Bool)
      (fun e => e.elim) A = ∅ := fun A => by
    rw [Finset.eq_empty_of_isEmpty A]; decide +kernel
  simp [pairCount, h, Finset.filter_singleton]

end PhyslibExtTest.CondensedMatter.IsingModel.FourCurrents.Bridge
