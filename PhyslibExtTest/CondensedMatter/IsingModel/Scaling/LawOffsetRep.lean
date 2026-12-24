/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawOffsetRep
public import Mathlib

/-!
# Tests for `Scaling.LawOffsetRep`

Axiom audit of the headlines (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawOffsetRep

open StatMech.Ising.Scaling.LawL4

/--
info: 'StatMech.Ising.Scaling.LawL4.eLpNorm_smeared_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eLpNorm_smeared_sub_le

/--
info: 'StatMech.Ising.Scaling.LawL4.allLpConv_smeared_of_unif' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms allLpConv_smeared_of_unif

/--
info: 'StatMech.Ising.Scaling.LawL4.continuous_smearedProdL4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms continuous_smearedProdL4

/--
info: 'StatMech.Ising.Scaling.LawL4.offsetCoeffRep_smearedProd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms offsetCoeffRep_smearedProd

/--
info: 'StatMech.Ising.Scaling.LawL4.IsOffsetTranslate.supCont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IsOffsetTranslate.supCont

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawOffsetRep
