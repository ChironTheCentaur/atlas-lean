/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.AngularClosed
public import Mathlib

/-!
# Tests for `Scaling.AngularClosed`

Axiom audit of the headlines (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.AngularClosed

open StatMech.Ising.Scaling.AngularInduction

/--
info: 'StatMech.Ising.Scaling.AngularInduction.mirror_ising' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms mirror_ising

/--
info: 'StatMech.Ising.Scaling.AngularInduction.pinnedOpen_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms pinnedOpen_of_eq

/--
info: 'StatMech.Ising.Scaling.AngularInduction.momentRotInv_ising3_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms momentRotInv_ising3_eq

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.AngularClosed
