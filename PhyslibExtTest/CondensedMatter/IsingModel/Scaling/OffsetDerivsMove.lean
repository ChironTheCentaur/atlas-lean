/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.OffsetDerivsMove
public import Mathlib

/-!
# Tests for `Scaling.OffsetDerivsMove`

Necessity controls (each backs a FALSE-statement plant of the gate):
* the strict margin `a₁ < a_V` in `eventually_four_mul_lt_rectRate`: at `a₁ = a_V` the rate is `0`,
  so `4h < rectRate` fails for every `h ≥ 0`.
* the strict `|x| < 2` in `expo_pos`: at `σ = 1`, `x = -2` the exponent is `0`.

Consistency controls: `ShiftOrbit` holds for the identity shift on a constant orbit, and
`Cutoff1` holds for the zero cutoff.

Axiom audit of 15 headlines.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.OffsetDerivsMove

open StatMech.Ising.Scaling.OffsetDerivsMove StatMech.Ising.Scaling.OddOrder
open Complex Set
open scoped Real

/-- Control: at `a₁ = a_V` the rectangle rate vanishes, so the margin needs `a₁ < a_V`. -/
example (aV cV Y : ℝ) (haV : 0 < aV) : ¬ 4 * (0 : ℝ) < rectRate aV aV cV Y := by
  have : π / (2 * aV) * aV = π / 2 := by field_simp
  simp [rectRate, this, Real.cos_pi_div_two]

/-- Control: `expo_pos` fails at the edge `|x| = 2`. -/
example (h : ℝ) : ¬ 0 < (2 + 1 * (-2 : ℝ)) * h := by norm_num

/-- Consistency control: the identity shift has a `C²` constant orbit. -/
example (v : ℂ) :
    ShiftOrbit (fun _ => ContinuousLinearMap.id ℂ ℂ) (fun j => if j = 0 then v else 0) where
  deriv j hj y := by
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · simpa using hasDerivAt_const y v
    · simpa using hasDerivAt_const y (0 : ℂ)
  cont2 := by simpa using continuous_const

/-- Consistency control: the zero cutoff is a `Cutoff1`. -/
example : Cutoff1 (fun _ _ => 0) where
  deriv _ _ x := hasDerivAt_const x 0
  cont2 := continuous_const
  supp _ _ := rfl

/--
info: 'StatMech.Ising.Scaling.OffsetDerivsMove.hol_invSemi_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms hol_invSemi_eq

/--
info: 'StatMech.Ising.Scaling.OffsetDerivsMove.ShiftCommutes.apply_invSemi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ShiftCommutes.apply_invSemi

/--
info: 'StatMech.Ising.Scaling.OffsetDerivsMove.moveR_eq_hol' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms moveR_eq_hol

/--
info: 'StatMech.Ising.Scaling.OffsetDerivsMove.moveL_eq_hol' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms moveL_eq_hol

/--
info: 'StatMech.Ising.Scaling.OffsetDerivsMove.hasDerivAt_iteratedDeriv_hol_expo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms hasDerivAt_iteratedDeriv_hol_expo

/--
info: 'StatMech.Ising.Scaling.OffsetDerivsMove.leibP_dx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms leibP_dx

/--
info: 'StatMech.Ising.Scaling.OffsetDerivsMove.leibP_dy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms leibP_dy

/--
info: 'StatMech.Ising.Scaling.OffsetDerivsMove.leibP_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms leibP_norm_le

/--
info: 'StatMech.Ising.Scaling.OffsetDerivsMove.offsetDerivs_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms offsetDerivs_cutoff

/--
info: 'StatMech.Ising.Scaling.OffsetDerivsMove.mixedDerivs_moveData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms mixedDerivs_moveData

/--
info: 'StatMech.Ising.Scaling.OffsetDerivsMove.norm_moveData_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_moveData_le

/--
info: 'StatMech.Ising.Scaling.OffsetDerivsMove.offsetFourierDecay_moveR_of_orbit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms offsetFourierDecay_moveR_of_orbit

/--
info: 'StatMech.Ising.Scaling.OffsetDerivsMove.offsetFourierDecay_moveL_of_orbit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms offsetFourierDecay_moveL_of_orbit

/--
info: 'StatMech.Ising.Scaling.OffsetDerivsMove.eventually_four_mul_lt_rectRate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eventually_four_mul_lt_rectRate

/--
info: 'StatMech.Ising.Scaling.OffsetDerivsMove.eq_one_of_orbit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eq_one_of_orbit

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.OffsetDerivsMove
