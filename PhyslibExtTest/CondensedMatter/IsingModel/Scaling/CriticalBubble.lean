/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.CriticalBubble
public import Mathlib

/-!
# Tests for `Scaling.CriticalBubble`

Axiom audit (standard axioms only) and the inequality in terms of spin expectations.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.CriticalBubble

/--
info: 'StatMech.Ising.Scaling.Field.critCorr_one_bubble' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.critCorr_one_bubble

/--
info: 'StatMech.Ising.Scaling.Field.critical_one_bubble' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.critical_one_bubble

open StatMech.Ising StatMech.Ising.FourCurrents StatMech.Ising.Triviality in
open StatMech.Ising.Scaling.Field StatMech.Ising.Scaling.Transfer in
/-- The correlations in `ursellOf` are expectations of products of spins. -/
example (d : ℕ) (a b c e : StatMech.Lattice.Site d) :
    critCorr d (quadSrc a b c e) = ∫ ω, spin ω a * spin ω b * spin ω c * spin ω e
      ∂(StatMech.Ising.Scaling.LatticeReflection.critFree d) := by
  simp only [critCorr, spinProd_quadSrc]

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.CriticalBubble
