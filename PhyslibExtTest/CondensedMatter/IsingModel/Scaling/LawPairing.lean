/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawPairing
public import Mathlib

/-!
# Tests for `Scaling.LawPairing`

Necessity control (backs the FALSE plant "conjugate the left vector in `lawB_coe`" of the gate):
the pairing `𝓑` is bilinear; with the conjugate in the left slot it would be sesquilinear, and
`conj I * 1 ≠ I * 1`.

Axiom audit of the headlines.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawPairing

open StatMech.Ising.Scaling.LawPairing Complex
open scoped ComplexConjugate

/-- Control: conjugating the left entry changes the value at `I`. -/
example : conj I * 1 ≠ I * 1 := by
  rw [conj_I, mul_one, mul_one]
  intro h
  have := congrArg Complex.im h
  norm_num at this

/--
info: 'StatMech.Ising.Scaling.LawPairing.inner_reflL2_star' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms inner_reflL2_star

/--
info: 'StatMech.Ising.Scaling.LawPairing.norm_pairOf_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_pairOf_le

/--
info: 'StatMech.Ising.Scaling.LawPairing.conjOS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms conjOS

/--
info: 'StatMech.Ising.Scaling.LawPairing.lawB_coe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms lawB_coe

/--
info: 'StatMech.Ising.Scaling.LawPairing.lawB_truncSlab' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms lawB_truncSlab

/--
info: 'StatMech.Ising.Scaling.LawPairing.offsetCoeff_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms offsetCoeff_map

/--
info: 'StatMech.Ising.Scaling.LawPairing.offsetFourierDecay_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms offsetFourierDecay_map

/--
info: 'StatMech.Ising.Scaling.LawPairing.lawChartPairing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms lawChartPairing

/--
info: 'StatMech.Ising.Scaling.LawPairing.cost_real_of_polar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cost_real_of_polar

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawPairing
