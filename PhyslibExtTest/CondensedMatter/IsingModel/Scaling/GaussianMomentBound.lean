/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.GaussianMomentBound
public import Mathlib

/-!
# Tests for `Scaling.GaussianMomentBound`

Axiom audit of the headlines (standard axioms only) and the pinned shape of
`GaussianMomentBound` (the interface agreed with the `SepUniformBound` thread).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.GaussianMomentBound

open StatMech.Ising.Scaling.Transfer StatMech.Lattice

/--
info: 'StatMech.Ising.Scaling.Transfer.newman_currentSum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms newman_currentSum_le

/--
info: 'StatMech.Ising.Scaling.Transfer.newman_expectationJ_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms newman_expectationJ_le

/--
info: 'StatMech.Ising.Scaling.Transfer.critCorr_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms critCorr_nonneg

/--
info: 'StatMech.Ising.Scaling.Transfer.critCorr_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms critCorr_odd

/--
info: 'StatMech.Ising.Scaling.Transfer.newman_critFree_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms newman_critFree_le

/--
info: 'StatMech.Ising.Scaling.Transfer.critCorr_le_wick' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms critCorr_le_wick

/--
info: 'StatMech.Ising.Scaling.Transfer.gaussianMomentBound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms gaussianMomentBound

/-- The interface, exactly as agreed with the consumer. -/
example (d : ℕ) : GaussianMomentBound d ↔
    ((∀ (k : ℕ) (X : Fin k → Site d), Odd k → spinCorr d k X = 0) ∧
    ∀ (k : ℕ) (X : Fin k → Site d) (M : ℝ),
      (∀ a b, a ≠ b → spinCorr d 2 ![X a, X b] ≤ M) →
      |spinCorr d k X| ≤ ((k - 1).doubleFactorial : ℝ) * M ^ (k / 2)) :=
  Iff.rfl

/-- `spinCorr` is the critical free state's correlation, unchanged. -/
example (d k : ℕ) (X : Fin k → Site d) :
    spinCorr d k X = ∫ ω, ∏ i, StatMech.Ising.spin ω (X i)
      ∂(StatMech.Ising.Scaling.LatticeReflection.critFree d) := rfl

/-- The headline holds in every dimension, with no hypothesis. -/
example (d : ℕ) : GaussianMomentBound d := gaussianMomentBound d

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.GaussianMomentBound
