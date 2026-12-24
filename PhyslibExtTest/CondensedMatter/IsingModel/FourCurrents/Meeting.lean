/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.FourCurrents.Meeting
public import Mathlib

/-!
# Tests for `FourCurrents.Meeting`

Axiom audit (standard axioms only), and the counts on a star, where all marks meet and all four
numbers are equal, so that the constant in `colourCount_mul_le` cannot be lowered below one half.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.FourCurrents.Meeting

open StatMech.Ising.FourCurrents

/--
info: 'StatMech.Ising.FourCurrents.meetCount_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.FourCurrents.meetCount_split

/--
info: 'StatMech.Ising.FourCurrents.meetCount_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.FourCurrents.meetCount_le

/--
info: 'StatMech.Ising.FourCurrents.colourCount_together_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.FourCurrents.colourCount_together_add

/--
info: 'StatMech.Ising.FourCurrents.colourCount_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.FourCurrents.colourCount_mul_le

/-- The marks, as vertices of a graph with one more vertex. -/
def x : Colour → Option Colour := some

/-- The star: every mark is joined to the extra vertex. -/
def u : Colour → Option Colour := some

/-- The centre of the star. -/
def v : Colour → Option Colour := fun _ => none

lemma ne (e : Colour) : u e ≠ v e := by simp [u, v]

lemma inj : Function.Injective x := Option.some_injective _

example : colourCount u v x together = 1 := by decide +kernel

lemma star_split : ∀ h : Colour, h ≠ (false, false) → colourCount u v x (split h) = 1 := by
  decide +kernel

/-- On the star the four marks always meet. -/
lemma star_meet : meetCount u v x = 1 := by
  have h := colourCount_together_add ne inj
  rw [star_split _ (by decide), star_split _ (by decide), star_split _ (by decide),
    show colourCount u v x together = 1 by decide +kernel] at h
  omega

/-- The bound with half the constant holds with equality on the star. -/
example : 2 * (colourCount u v x (split (true, false)) * colourCount u v x (split (false, true)))
    = meetCount u v x * (colourCount u v x (split (true, false))
      + colourCount u v x (split (false, true))) := by
  rw [star_meet, star_split _ (by decide), star_split _ (by decide)]

end PhyslibExtTest.CondensedMatter.IsingModel.FourCurrents.Meeting
