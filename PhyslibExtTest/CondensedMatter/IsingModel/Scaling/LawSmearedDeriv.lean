/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSmearedDeriv
public import Mathlib

/-!
# Tests for `Scaling.LawSmearedDeriv`

Axiom audit of the headlines (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSmearedDeriv

open StatMech.Ising.Scaling.LawL4

/--
info: 'StatMech.Ising.Scaling.LawL4.eLpNorm_sum_X_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eLpNorm_sum_X_le

/--
info: 'StatMech.Ising.Scaling.LawL4.sum_X_ae_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms sum_X_ae_eq_zero

/--
info: 'StatMech.Ising.Scaling.LawL4.X_add_smul_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms X_add_smul_ae

/--
info: 'StatMech.Ising.Scaling.LawL4.BoxTest.norm_toLp_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms BoxTest.norm_toLp_sub_le

/--
info: 'StatMech.Ising.Scaling.LawL4.BoxTest.hasDerivAt_toLp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms BoxTest.hasDerivAt_toLp

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSmearedDeriv
