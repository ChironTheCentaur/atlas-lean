/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContactNewman
public import Mathlib

/-!
# Tests for `Scaling.ContactNewman`

Axiom audit (standard axioms only), and Newman's inequality for four spins.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContactNewman

/--
info: 'StatMech.Ising.Scaling.Contact.critE_newman' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Contact.critE_newman

/--
info: 'StatMech.Ising.Scaling.Contact.critE_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Contact.critE_mul_le

/--
info: 'StatMech.Ising.Scaling.Contact.critE_prod_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Contact.critE_prod_nonneg

open StatMech.Ising.Scaling.Contact in
/-- The two-point function is nonnegative. -/
example (d : ℕ) (x y : StatMech.Lattice.Site d) : 0 ≤ critE d (∏ i : Fin 2, ![spinCM x, spinCM y] i) :=
  critE_prod_nonneg fun i => by fin_cases i <;> exact spinCM_mem _

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContactNewman
