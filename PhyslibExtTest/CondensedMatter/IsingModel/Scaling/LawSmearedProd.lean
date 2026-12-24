/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSmearedProd
public import Mathlib

/-!
# Tests for `Scaling.LawSmearedProd`

Axiom audit of the headlines (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSmearedProd

open StatMech.Ising.Scaling.LawL4

/--
info: 'StatMech.Ising.Scaling.LawL4.eLpNorm_mul_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eLpNorm_mul_le_two

/--
info: 'StatMech.Ising.Scaling.LawL4.AllLpConv.mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms AllLpConv.mul

/--
info: 'StatMech.Ising.Scaling.LawL4.allLp_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms allLp_prod

/--
info: 'StatMech.Ising.Scaling.LawL4.allLpConv_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms allLpConv_prod

/--
info: 'StatMech.Ising.Scaling.LawL4.allLpConv_smeared' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms allLpConv_smeared

/--
info: 'StatMech.Ising.Scaling.LawL4.allLp_smearedProd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms allLp_smearedProd

/--
info: 'StatMech.Ising.Scaling.LawL4.memLp_monoFun_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms memLp_monoFun_four

/--
info: 'StatMech.Ising.Scaling.LawL4.exists_monoApprox_smearedProd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_monoApprox_smearedProd

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSmearedProd
