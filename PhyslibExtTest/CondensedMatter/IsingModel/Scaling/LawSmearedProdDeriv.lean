/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSmearedProdDeriv
public import Mathlib

/-!
# Tests for `Scaling.LawSmearedProdDeriv`

Axiom audit of the headlines (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSmearedProdDeriv

open StatMech.Ising.Scaling.LawL4

/--
info: 'StatMech.Ising.Scaling.LawL4.HasDerivAtAllLp.mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms HasDerivAtAllLp.mul

/--
info: 'StatMech.Ising.Scaling.LawL4.hasDerivAtAllLp_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms hasDerivAtAllLp_prod

/--
info: 'StatMech.Ising.Scaling.LawL4.HasDerivAtAllLp.hasDerivAt_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms HasDerivAtAllLp.hasDerivAt_ofReal

/--
info: 'StatMech.Ising.Scaling.LawL4.hasDerivAtAllLp_prod_X' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms hasDerivAtAllLp_prod_X

/--
info: 'StatMech.Ising.Scaling.LawL4.hasDerivAt_smearedProdL4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms hasDerivAt_smearedProdL4

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSmearedProdDeriv
