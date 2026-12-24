/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.EvenQCont
public import Mathlib

/-!
# Tests for `Scaling.EvenQCont`

Axiom audit of every theorem of the file (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.EvenQCont

open StatMech.Ising.Scaling.AngularInduction

/--
info: 'StatMech.Ising.Scaling.AngularInduction.isOpen_sepSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms isOpen_sepSet

/--
info: 'StatMech.Ising.Scaling.AngularInduction.continuous_twoPoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms continuous_twoPoint

/--
info: 'StatMech.Ising.Scaling.AngularInduction.continuous_twoTests' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms continuous_twoTests

/--
info: 'StatMech.Ising.Scaling.AngularInduction.exists_compact_twoTests' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_compact_twoTests

/--
info: 'StatMech.Ising.Scaling.AngularInduction.continuousOn_evenQr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms continuousOn_evenQr

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.EvenQCont
