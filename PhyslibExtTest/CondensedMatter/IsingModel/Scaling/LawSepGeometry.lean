/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepGeometry
public import Mathlib

/-!
# Tests for `Scaling.LawSepGeometry`

Axiom audit of 12 declarations (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSepGeometry

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.le_dist_of_L_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.le_dist_of_L_gap

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.abs_chartL_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.abs_chartL_le

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.sepProdTest_append' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.sepProdTest_append

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.sepProdTest_translate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.sepProdTest_translate

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.L_blockShift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.L_blockShift

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.L_translate_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.L_translate_bounds

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.sepProdTest_offsetTests' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.sepProdTest_offsetTests

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.supportedIn_translate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.supportedIn_translate

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.norm_blockShift_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.norm_blockShift_le

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.supportedIn_blockShift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.supportedIn_blockShift

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.continuous_translate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.continuous_translate

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.abs_le_of_cχ_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.abs_le_of_cχ_ne

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSepGeometry
