/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawStripRep
public import Mathlib

/-!
# Tests for `Scaling.LawStripRep`

Axiom audit of the headlines (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawStripRep

open StatMech.Ising.Scaling.LawStripRep

/--
info: 'StatMech.Ising.Scaling.LawStripRep.abs_iterD_le_of_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms abs_iterD_le_of_norm_le

/--
info: 'StatMech.Ising.Scaling.LawStripRep.stripRepConst_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms stripRepConst_nonneg

/--
info: 'StatMech.Ising.Scaling.LawStripRep.exists_rep_offsetCoeff_offU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_rep_offsetCoeff_offU

/--
info: 'StatMech.Ising.Scaling.LawStripRep.hrep_qiuAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms hrep_qiuAt

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawStripRep
