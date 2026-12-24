/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepCutoff
public import Mathlib

/-!
# Tests for `Scaling.LawSepCutoff`

Axiom audit of 17 declarations (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSepCutoff

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.bump1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.bump1

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.bump1_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.bump1_one

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.bump1_supp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.bump1_supp

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.contDiff_bump1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.contDiff_bump1

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.bumpDerivs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.bumpDerivs

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.bumpDerivs_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.bumpDerivs_zero

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.cutoff1_bumpDerivs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.cutoff1_bumpDerivs

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.pχ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.pχ

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.pχ_eq_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.pχ_eq_cutoff

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.contDiff_pχ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.contDiff_pχ

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.continuous_pχ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.continuous_pχ

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.pχ_supp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.pχ_supp

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.pχ_box' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.pχ_box

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.pχ_box32' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.pχ_box32

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.pχ_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.pχ_one

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.pχ_one_of_cρ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.pχ_one_of_cρ

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.gap_pχ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.gap_pχ

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSepCutoff
