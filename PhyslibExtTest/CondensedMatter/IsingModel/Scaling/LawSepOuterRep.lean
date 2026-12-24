/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepOuterRep
public import Mathlib

/-!
# Tests for `Scaling.LawSepOuterRep`

Axiom audit of 8 declarations (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSepOuterRep

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.tau_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.tau_smul

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.offRep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.offRep

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.offRep_u' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.offRep_u

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.exists_osvec_offRep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.exists_osvec_offRep

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.offTest_f_box' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.offTest_f_box

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.leftApprox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.leftApprox

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.rightApprox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.rightApprox

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.outerKernelRegular_of_blockShift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.outerKernelRegular_of_blockShift

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSepOuterRep
