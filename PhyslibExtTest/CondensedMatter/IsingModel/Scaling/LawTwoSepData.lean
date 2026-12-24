/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawTwoSepData
public import Mathlib

/-!
# Tests for `Scaling.LawTwoSepData`

Axiom audit of every declaration (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawTwoSepData

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.exists_monoApprox_smearedProd_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.exists_monoApprox_smearedProd_pos

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.coordL4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.coordL4

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.coeFn_coordL4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.coeFn_coordL4

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.ins_posApprox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.ins_posApprox

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.ins4_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.ins4_add_smul

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.f_σB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.f_σB

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.blkIdx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.blkIdx

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.blkTest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.blkTest

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.blkIdx_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.blkIdx_mem

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.f_blkIdx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.f_blkIdx

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.EdgeData.b_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.EdgeData.b_eq

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.EdgeData.coe_g' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.EdgeData.coe_g

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.EdgeTests.ofEdgeData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.EdgeTests.ofEdgeData

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawTwoSepData
