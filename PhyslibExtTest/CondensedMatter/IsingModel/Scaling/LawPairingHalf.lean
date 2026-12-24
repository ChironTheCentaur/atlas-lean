/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawPairingHalf
public import Mathlib

/-!
# Tests for `Scaling.LawPairingHalf`

Necessity control (backs the FALSE plant "`truncC_conj` without the conjugate on the right" of the
gate): `truncC 1 (conj I) = -I ≠ I = truncC 1 I`.

Axiom audit of the headlines.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawPairingHalf

open StatMech.Ising.Scaling.Law StatMech.Ising.Scaling.SlabInsertion Complex
open scoped ComplexConjugate

/-- Control: truncation does not commute with conjugation without the conjugate on the right. -/
example : truncC 1 (conj I) ≠ truncC 1 I := by
  intro h
  have := congrArg Complex.im h
  simp [truncC] at this
  norm_num at this

/--
info: 'StatMech.Ising.Scaling.Law.star_mem_halfV' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms star_mem_halfV

/--
info: 'StatMech.Ising.Scaling.Law.monoFun_mem_halfV' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms monoFun_mem_halfV

/--
info: 'StatMech.Ising.Scaling.Law.lawSpan_le_halfV' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms lawSpan_le_halfV

/--
info: 'StatMech.Ising.Scaling.Law.toLawEₗᵢ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms toLawEₗᵢ

/--
info: 'StatMech.Ising.Scaling.Law.toLawEₗᵢ_isingVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms toLawEₗᵢ_isingVec

/--
info: 'StatMech.Ising.Scaling.Law.slabDataLaw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms slabDataLaw

/--
info: 'StatMech.Ising.Scaling.Law.truncC_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms truncC_conj

/--
info: 'StatMech.Ising.Scaling.Law.norm_truncBlocks_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_truncBlocks_le

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawPairingHalf
