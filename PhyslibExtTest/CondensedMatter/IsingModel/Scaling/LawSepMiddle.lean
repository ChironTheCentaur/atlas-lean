/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepMiddle
public import Mathlib

/-!
# Tests for `Scaling.LawSepMiddle`

Axiom audit of 11 declarations (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSepMiddle


/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.coordL2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.coordL2

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.coordL2_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.coordL2_ae

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.supportedIn_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.supportedIn_mono

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.qiuTower_A_re' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.qiuTower_A_re

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.qiuTower_A_im' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.qiuTower_A_im

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.qiuTower_hcb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.qiuTower_hcb

/--
info: 'StatMech.Ising.Scaling.Law.SlabBlockData.gblk_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SlabBlockData.gblk_ae

/--
info: 'StatMech.Ising.Scaling.Law.SlabBlockData.gblk_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SlabBlockData.gblk_eq

/--
info: 'StatMech.Ising.Scaling.Law.SlabBlockData.monoApproxIdx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SlabBlockData.monoApproxIdx

/--
info: 'StatMech.Ising.Scaling.Law.SlabBlockData.abre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SlabBlockData.abre

/--
info: 'StatMech.Ising.Scaling.Law.SlabBlockData.abim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SlabBlockData.abim

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSepMiddle
