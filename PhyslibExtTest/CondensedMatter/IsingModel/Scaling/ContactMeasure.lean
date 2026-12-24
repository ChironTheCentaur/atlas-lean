/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContactMeasure
public import Mathlib

/-!
# Tests for `Scaling.ContactMeasure`

Axiom audit (standard axioms only), and an instance of `eq_of_prodTest`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContactMeasure

/--
info: 'StatMech.Ising.Scaling.Contact.eq_of_prodTest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Contact.eq_of_prodTest

/--
info: 'StatMech.Ising.Scaling.Contact.restrict_inj_eq_of_sepTest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Contact.restrict_inj_eq_of_sepTest

/--
info: 'StatMech.Ising.Scaling.Contact.eq_of_inj_of_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Contact.eq_of_inj_of_diag

open StatMech.Ising.Scaling.Contact in
/-- The zero function is a bump, so `IsBump` allows empty supports. -/
example : IsBump (d := 3) fun _ => 0 := ⟨continuous_const, HasCompactSupport.zero, fun _ => le_rfl⟩

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContactMeasure
