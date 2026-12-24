/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepOuter
public import Mathlib

/-!
# Tests for `Scaling.LawSepOuter`

Axiom audit of 12 declarations (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSepOuter

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.L_ge_of_offsetBox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.L_ge_of_offsetBox

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.gap_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.gap_right

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.gap_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.gap_left

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.gap_concrete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.gap_concrete

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.left_translate_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.left_translate_eq

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.right_translate_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.right_translate_eq

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.L_tau_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.L_tau_frame

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.MonoApproxT.trG_perm_inv_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.MonoApproxT.trG_perm_inv_apply

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.MonoApproxT.f_orbitσ_trG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.MonoApproxT.f_orbitσ_trG

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.MonoApproxT.translate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.MonoApproxT.translate

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.MonoApproxT.translate_Mb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.MonoApproxT.translate_Mb

/--
info: 'StatMech.Ising.Scaling.LawL4.MonoApprox.congrG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.LawL4.MonoApprox.congrG

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSepOuter
