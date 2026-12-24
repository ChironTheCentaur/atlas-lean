/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Infrared.SlidingScale.CosineSeries
public import Mathlib

/-!
# Tests for `Infrared.SlidingScale.CosineSeries`

Axiom audit (standard axioms only) and a use of the statements.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Infrared.SlidingScale.CosineSeries

/--
info: 'StatMech.Ising.Infrared.SlidingScale.cosSum_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Infrared.SlidingScale.cosSum_nonneg

/--
info: 'StatMech.Ising.Infrared.SlidingScale.cosSum_anti' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Infrared.SlidingScale.cosSum_anti

/--
info: 'StatMech.Ising.Infrared.SlidingScale.cosSum_mul_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Infrared.SlidingScale.cosSum_mul_mono

open StatMech.Ising.Infrared.SlidingScale in
/-- At `k = 0` the cosine series is `f 0 + 2 ∑ f (n + 1)`. -/
example (f : ℕ → ℝ) : cosSum f 0 = f 0 + 2 * ∑' n : ℕ, f (n + 1) := by simp [cosSum]

end PhyslibExtTest.CondensedMatter.IsingModel.Infrared.SlidingScale.CosineSeries
