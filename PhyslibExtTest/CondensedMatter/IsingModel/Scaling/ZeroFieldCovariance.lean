/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ZeroFieldCovariance
public import Mathlib

/-!
# Tests for `Scaling.ZeroFieldCovariance`

Axiom audit (standard axioms only) and a use of the statements.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ZeroFieldCovariance

/--
info: 'StatMech.Ising.Scaling.Field.freeState_spin_mul_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.freeState_spin_mul_sq_le

/--
info: 'StatMech.Ising.Scaling.Field.critFree_spin_mul_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.critFree_spin_mul_sq_le

open StatMech.Ising StatMech.Ising.Scaling.LatticeReflection

/-- A signed combination at the critical point in three dimensions: `W = σ_a - σ_b`. -/
example (a b u v : StatMech.Lattice.Site 3) (hab : a ≠ b) :
    ∫ ω, spin ω u * spin ω v * (spin ω a - spin ω b) ^ 2 ∂(critFree 3) ≤
      (∫ ω, spin ω u * spin ω v ∂(critFree 3)) * ∫ ω, (spin ω a - spin ω b) ^ 2 ∂(critFree 3) +
        2 * (∫ ω, spin ω u * (spin ω a - spin ω b) ∂(critFree 3)) *
          ∫ ω, spin ω v * (spin ω a - spin ω b) ∂(critFree 3) := by
  classical
  have h := StatMech.Ising.Scaling.Field.critFree_spin_mul_sq_le {a, b}
    (fun x => if x = a then 1 else -1) u v
  simpa [Finset.sum_pair hab, hab.symm, ← sub_eq_add_neg] using h

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ZeroFieldCovariance
