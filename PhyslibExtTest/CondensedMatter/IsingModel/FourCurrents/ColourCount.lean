/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.FourCurrents.ColourCount
public import Mathlib

/-!
# Tests for `FourCurrents.ColourCount`

Axiom audit (standard axioms only), and the counts on two disjoint edges joining the marks in
pairs: there the inequality is an equality, and it fails without the matching pairing.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.FourCurrents.ColourCount

open StatMech.Ising.FourCurrents

/--
info: 'StatMech.Ising.FourCurrents.moment_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.FourCurrents.moment_eq

/--
info: 'StatMech.Ising.FourCurrents.sq_colourCount_together_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.FourCurrents.sq_colourCount_together_le

/-- The first edge starts at the first mark, the second at the third one. -/
def u : Bool → Colour := fun e => (false, e)

/-- The first edge ends at the second mark, the second at the last one. -/
def v : Bool → Colour := fun e => (true, e)

example : colourCount u v id together = 1 := by decide +kernel
example : colourCount u v id (split (true, false)) = 1 := by decide +kernel
example : colourCount u v id (split (false, true)) = 0 := by decide +kernel
example : colourCount u v id (split (true, true)) = 0 := by decide +kernel

/-- The matching pairing cannot be dropped. -/
example : ¬ colourCount u v id together ^ 2 ≤ colourCount u v id (split (false, true)) ^ 2
    + colourCount u v id (split (true, true)) ^ 2 := by decide +kernel

/-- Two marks may coincide. -/
example (x : Colour → Colour) : colourCount u v x together ^ 2
    ≤ colourCount u v x (split (true, false)) ^ 2 + colourCount u v x (split (false, true)) ^ 2
      + colourCount u v x (split (true, true)) ^ 2 :=
  sq_colourCount_together_le u v x

end PhyslibExtTest.CondensedMatter.IsingModel.FourCurrents.ColourCount
