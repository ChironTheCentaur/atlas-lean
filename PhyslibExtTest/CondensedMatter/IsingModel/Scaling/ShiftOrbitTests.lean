/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ShiftOrbitTests
public import Mathlib

/-!
# Tests for `Scaling.ShiftOrbitTests`

Necessity control (backs a FALSE-statement plant of the gate): `rectRate_le` needs `0 ≤ Y`; at
`Y = -1` (with `a = 1`, `a₁ = 0`, `c = 1`) the rate is `e^{π/2} > 1`.

Consistency control: the hypotheses of `shiftOrbit_invSemi` are jointly satisfiable (`S = 1`,
`U = 1`, `v = 0`).

Axiom audit of 9 headlines.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ShiftOrbitTests

open StatMech.Ising.Scaling.ShiftOrbitTests StatMech.Ising.Scaling.OddOrder
open StatMech.Ising.Scaling.OffsetDerivsMove StatMech.Ising.Scaling.ReflectionSemigroup
open Complex Set
open scoped Real

/-- Control: `rectRate_le` fails at negative height. -/
example : ¬ rectRate 1 0 1 (-1) ≤ 1 := by
  rw [rectRate, not_le]
  simp only [mul_zero, Real.cos_zero, mul_one, one_mul]
  exact Real.one_lt_exp_iff.2 (by have := Real.pi_pos; linarith)

/-- Consistency control: `shiftOrbit_invSemi` applies to the zero test orbit. -/
example :
    ShiftOrbit (fun _ => (1 : ℂ →L[ℂ] ℂ)) (fun j => invSemi (1 : ℂ →L[ℂ] ℂ) 0 ((fun _ => 0) j)) :=
  shiftOrbit_invSemi (C := 0) (κ := 1) ⟨fun _ _ => le_rfl, fun _ _ => by simp⟩
    ⟨fun _ _ => by simp⟩ le_rfl zero_lt_one (fun _ _ => ⟨by simp, fun _ _ => by simp⟩)
    (fun _ _ y => by simpa using hasDerivAt_const y (0 : ℂ)) (by simpa using continuous_const)

/--
info: 'StatMech.Ising.Scaling.ShiftOrbitTests.shiftCommutes_of_commute' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms shiftCommutes_of_commute

/--
info: 'StatMech.Ising.Scaling.ShiftOrbitTests.tangentialShift_of_commute' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms tangentialShift_of_commute

/--
info: 'StatMech.Ising.Scaling.ShiftOrbitTests.hasDerivAt_shift_invSemi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms hasDerivAt_shift_invSemi

/--
info: 'StatMech.Ising.Scaling.ShiftOrbitTests.continuous_shift_invSemi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms continuous_shift_invSemi

/--
info: 'StatMech.Ising.Scaling.ShiftOrbitTests.shiftOrbit_invSemi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms shiftOrbit_invSemi

/--
info: 'StatMech.Ising.Scaling.ShiftOrbitTests.rectRate_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms rectRate_le

/--
info: 'StatMech.Ising.Scaling.ShiftOrbitTests.norm_invSemi_rect_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_invSemi_rect_le

/--
info: 'StatMech.Ising.Scaling.ShiftOrbitTests.eq_one_of_tests' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eq_one_of_tests

/--
info: 'StatMech.Ising.Scaling.ShiftOrbitTests.eventually_eight_mul_le_rectRate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eventually_eight_mul_le_rectRate

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ShiftOrbitTests
