/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawRealResum
public import Mathlib

/-!
# Tests for `Scaling.LawRealResum`

Necessity control (backs the FALSE plant "conjugate the left vector in `triForm_apply`" of the
gate): `conj I * 1 ≠ I * 1`, so the expectation form is bilinear, not sesquilinear.

Axiom audit of the headlines.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawRealResum

open StatMech.Ising.Scaling.LawPairing Complex
open scoped ComplexConjugate

/-- Control: conjugating the left factor changes the value. -/
example : conj I * 1 ≠ I * 1 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  norm_num at this

/--
info: 'StatMech.Ising.Scaling.LawPairing.integrable_blockAvg_integrand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms integrable_blockAvg_integrand

/--
info: 'StatMech.Ising.Scaling.LawPairing.norm_blockAvg_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_blockAvg_le

/--
info: 'StatMech.Ising.Scaling.LawPairing.hasSum_trilinear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms hasSum_trilinear

/--
info: 'StatMech.Ising.Scaling.LawPairing.triForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms triForm

/--
info: 'StatMech.Ising.Scaling.LawPairing.triForm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms triForm_apply

/--
info: 'StatMech.Ising.Scaling.LawPairing.norm_triForm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_triForm_le

/--
info: 'StatMech.Ising.Scaling.LawPairing.norm_le_of_eLpNorm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_le_of_eLpNorm_le

/--
info: 'StatMech.Ising.Scaling.LawPairing.tendsto_pairing_of_offsetAverage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms tendsto_pairing_of_offsetAverage

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawRealResum
