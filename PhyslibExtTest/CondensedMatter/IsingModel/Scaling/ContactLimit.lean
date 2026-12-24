/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContactLimit
public import Mathlib

/-!
# Tests for `Scaling.ContactLimit`

Axiom audit (standard axioms only), and the trivial case of `AsympInv`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContactLimit

/--
info: 'StatMech.Ising.Scaling.Contact.tendsto_confSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Contact.tendsto_confSum

/--
info: 'StatMech.Ising.Scaling.Contact.setIntegral_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Contact.setIntegral_diag

/--
info: 'StatMech.Ising.Scaling.Contact.exists_diagMeas_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Contact.exists_diagMeas_eq

/--
info: 'StatMech.Ising.Scaling.Contact.map_eq_of_sep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Contact.map_eq_of_sep

/--
info: 'StatMech.Ising.Scaling.Contact.asympInv_of_sep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Contact.asympInv_of_sep

open StatMech.Ising.Scaling.Contact in
/-- The identity leaves every moment asymptotically invariant. -/
example (g : Fin 2 → (Fin 3 → ℝ) → ℝ) : AsympInv (Homeomorph.refl _) g := by
  unfold AsympInv; simp

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContactLimit
