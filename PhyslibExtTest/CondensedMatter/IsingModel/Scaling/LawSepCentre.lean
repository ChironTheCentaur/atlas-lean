/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepCentre
public import Mathlib

/-!
# Tests for `Scaling.LawSepCentre`

Axiom audit of the headlines (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSepCentre

open StatMech.Ising.Scaling.Law.SepBlock

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.isCompact_sepBox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms isCompact_sepBox

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.sepBox_subset_sepSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms sepBox_subset_sepSet

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.integrable_sep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms integrable_sep

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.exists_bound_sepBox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_bound_sepBox

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.measurePreserving_appendME' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms measurePreserving_appendME

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.measurePreserving_centreME' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms measurePreserving_centreME

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.integral_centre_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms integral_centre_split

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.integral_sep_centre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms integral_sep_centre

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSepCentre
