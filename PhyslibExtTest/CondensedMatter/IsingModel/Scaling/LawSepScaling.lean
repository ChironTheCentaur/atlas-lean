/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepScaling
public import Mathlib

/-!
# Tests for `Scaling.LawSepScaling`

Axiom audit of the headlines (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSepScaling

open StatMech.Ising.Scaling.Law.SepBlock

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.det_id_add_smulRight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms det_id_add_smulRight

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.det_planarScale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms det_planarScale

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.perp_planarScale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms perp_planarScale

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.integral_comp_planarScale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms integral_comp_planarScale

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.sub_blockShift_blockPos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms sub_blockShift_blockPos

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.integral_block_planar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms integral_block_planar

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSepScaling
