/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Infrared.SlidingScale.ScalePairing
public import Mathlib

/-!
# Tests for `Infrared.SlidingScale.ScalePairing`

Axiom audit (standard axioms only) and a use of the statements.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Infrared.SlidingScale.ScalePairing

/--
info: 'StatMech.Ising.Infrared.SlidingScale.exists_pairing_sq_mul_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Infrared.SlidingScale.exists_pairing_sq_mul_sum_le

open StatMech.Ising.Infrared.SlidingScale StatMech.Ising.Triviality StatMech.Ising.Scaling in
/-- The increments of the box sums are nonnegative at every `β ≥ 0`. -/
example {β : ℝ} (hβ : 0 ≤ β) (s : ℕ) :
    boxSum (freePhysTwoPoint 3 β) s ≤ boxSum (freePhysTwoPoint 3 β) (s + 1) :=
  sub_nonneg.mp (increment_boxSum_nonneg hβ (s + 1))

end PhyslibExtTest.CondensedMatter.IsingModel.Infrared.SlidingScale.ScalePairing
