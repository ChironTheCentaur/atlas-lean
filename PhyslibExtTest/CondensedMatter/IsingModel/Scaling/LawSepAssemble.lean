/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepAssemble
public import Mathlib

/-!
# Tests for `Scaling.LawSepAssemble`

Axiom audit of 9 declarations (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSepAssemble

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.exists_supportedIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.exists_supportedIn

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.exists_abs_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.exists_abs_bound

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.exists_iterD_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.exists_iterD_bound

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.exists_bumpDerivs_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.exists_bumpDerivs_bound

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock._root_.StatMech.Ising.Scaling.SepDensity.SepProdTest.mono'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock._root_.StatMech.Ising.Scaling.SepDensity.SepProdTest.mono'

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.qiuSupp_mid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.qiuSupp_mid

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.sepProdTest_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.sepProdTest_one

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.exists_offRep_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.exists_offRep_bound

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.exists_hdata_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.exists_hdata_point

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSepAssemble
