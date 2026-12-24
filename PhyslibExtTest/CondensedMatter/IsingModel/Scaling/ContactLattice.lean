/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContactLattice
public import Mathlib

/-!
# Tests for `Scaling.ContactLattice`

Axiom audit (standard axioms only), and the `k`-point sum of the zero function.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContactLattice

/--
info: 'StatMech.Ising.Scaling.Contact.confSum_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Contact.confSum_prod

/--
info: 'StatMech.Ising.Scaling.Contact.exists_pair_error_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Contact.exists_pair_error_le

/--
info: 'StatMech.Ising.Scaling.Contact.exists_contact_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Contact.exists_contact_bound

open StatMech.Ising.Scaling.Contact in
/-- The pairing with the zero function is zero. -/
example (n : ℕ) : confSum (d := 3) (ι := Fin 2) n (fun _ => 0) = 0 := by simp [confSum]

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContactLattice
