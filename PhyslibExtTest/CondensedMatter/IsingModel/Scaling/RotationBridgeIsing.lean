/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.RotationBridgeIsing
public import Mathlib

/-!
# Tests for `Scaling.RotationBridgeIsing`

Axiom audit of the headlines (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.RotationBridgeIsing

open StatMech.Ising.Scaling.AngularInduction

/--
info: 'StatMech.Ising.Scaling.AngularInduction.disjoint_tsupport_of_sep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms disjoint_tsupport_of_sep

/--
info: 'StatMech.Ising.Scaling.AngularInduction.momentRotInv_of_sep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms momentRotInv_of_sep

/--
info: 'StatMech.Ising.Scaling.AngularInduction.momentRotInv_of_momentRotInvSep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms momentRotInv_of_momentRotInvSep

/--
info: 'StatMech.Ising.Scaling.AngularInduction.momentRotInv_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms momentRotInv_all

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.RotationBridgeIsing
