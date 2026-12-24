/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawMonoApprox
public import Mathlib

/-!
# Tests for `Scaling.LawMonoApprox`

Axiom audit of the headlines (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawMonoApprox

open StatMech.Ising.Scaling.LawL4

/--
info: 'StatMech.Ising.Scaling.LawL4.MonoApprox.abs_G_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms MonoApprox.abs_G_le

/--
info: 'StatMech.Ising.Scaling.LawL4.MonoApprox.supportedIn_G' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms MonoApprox.supportedIn_G

/--
info: 'StatMech.Ising.Scaling.LawL4.MonoApprox.reflect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms MonoApprox.reflect

/--
info: 'StatMech.Ising.Scaling.LawL4.MonoApprox.toSlabApprox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms MonoApprox.toSlabApprox

/--
info: 'StatMech.Ising.Scaling.LawL4.MonoApprox.triForm_eq_isingMoment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms MonoApprox.triForm_eq_isingMoment

/--
info: 'StatMech.Ising.Scaling.LawL4.clm_coeffE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms clm_coeffE

/--
info: 'StatMech.Ising.Scaling.LawL4.OffsetCoeffRep.triForm_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms OffsetCoeffRep.triForm_coeff

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawMonoApprox
