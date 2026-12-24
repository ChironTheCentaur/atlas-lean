/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.AngularFinal
public import Mathlib

/-!
# Tests for `Scaling.AngularFinal`

Axiom audit of the headlines (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.AngularFinal

open StatMech.Ising.Scaling.AngularInduction

/--
info: 'StatMech.Ising.Scaling.AngularInduction.isSepDensity_isingSepDensity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms isSepDensity_isingSepDensity

/--
info: 'StatMech.Ising.Scaling.AngularInduction.momentRotInv_ising3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms momentRotInv_ising3

/--
info: 'StatMech.Ising.Scaling.AngularInduction.twoConfig_nonzero_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms twoConfig_nonzero_three

/--
info: 'StatMech.Ising.Scaling.AngularInduction.pinnedInputs_of_open' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms pinnedInputs_of_open

/--
info: 'StatMech.Ising.Scaling.AngularInduction.evenQBounded_ising' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms evenQBounded_ising

/--
info: 'StatMech.Ising.Scaling.AngularInduction.momentRotInv_ising3_open' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms momentRotInv_ising3_open

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.AngularFinal
