/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.AngularPinned
public import Mathlib

/-!
# Tests for `Scaling.AngularPinned`

Axiom audit of the headlines (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.AngularPinned

open StatMech.Ising.Scaling.AngularInduction

/--
info: 'StatMech.Ising.Scaling.AngularInduction.coordFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms coordFrame

/--
info: 'StatMech.Ising.Scaling.AngularInduction.oddQ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms oddQ

/--
info: 'StatMech.Ising.Scaling.AngularInduction.evenQ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms evenQ

/--
info: 'StatMech.Ising.Scaling.AngularInduction.oddConfig_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms oddConfig_nonzero

/--
info: 'StatMech.Ising.Scaling.AngularInduction.twoConfig_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms twoConfig_nonzero

/--
info: 'StatMech.Ising.Scaling.AngularInduction.thm_sep_pinned' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms thm_sep_pinned

/--
info: 'StatMech.Ising.Scaling.AngularInduction.momentRotInv_all_pinned' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms momentRotInv_all_pinned

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.AngularPinned
