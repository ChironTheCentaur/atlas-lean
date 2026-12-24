/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.FourCurrents.SignModel
public import Mathlib

/-!
# Tests for `FourCurrents.SignModel`

Axiom audit (standard axioms only) and a value of `phi`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.FourCurrents.SignModel

open StatMech.Ising.FourCurrents

/--
info: 'StatMech.Ising.FourCurrents.sum_prod_phi_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.FourCurrents.sum_prod_phi_nonneg

/--
info: 'StatMech.Ising.FourCurrents.sum_phi_mul_phi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.FourCurrents.sum_phi_mul_phi

/-- With all signs equal to one, `phi (h, i)` is four for `i = 0` and zero otherwise. -/
example (h i : Colour) :
    phi (h, i) (fun _ => false, fun _ => false) = if i = (false, false) then 4 else 0 := by
  revert h i; decide

end PhyslibExtTest.CondensedMatter.IsingModel.FourCurrents.SignModel
