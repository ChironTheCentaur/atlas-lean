/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SepExtensionMoment
public import Mathlib

/-!
# Tests for `Scaling.SepExtensionMoment`

Axiom audit of the headlines (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.SepExtensionMoment

open StatMech.Ising.Scaling.SepExtension

/--
info: 'StatMech.Ising.Scaling.SepExtension.planeRot_measurePreserving' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms planeRot_measurePreserving

/--
info: 'StatMech.Ising.Scaling.SepExtension.exists_sepProdTest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_sepProdTest

/--
info: 'StatMech.Ising.Scaling.SepExtension.rotInvariantSep_of_density' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms rotInvariantSep_of_density

/--
info: 'StatMech.Ising.Scaling.SepExtension.bandSep_of_density' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bandSep_of_density

/--
info: 'StatMech.Ising.Scaling.SepExtension.rotInvariantSep_of_open' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms rotInvariantSep_of_open

/--
info: 'StatMech.Ising.Scaling.SepExtension.bandSep_of_open' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bandSep_of_open

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.SepExtensionMoment
