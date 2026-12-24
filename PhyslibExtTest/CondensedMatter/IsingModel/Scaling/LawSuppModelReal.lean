/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSuppModelReal
public import Mathlib

/-!
# Tests for `Scaling.LawSuppModelReal`

Axiom audit: the real-family instances of the repaired map carry no hypothesis and use only the
standard axioms.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSuppModelReal

open StatMech.Ising.Scaling.Law

/--
info: 'StatMech.Ising.Scaling.Law.FamMono.isSupp_toPos_suppFamily' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms FamMono.isSupp_toPos_suppFamily

/--
info: 'StatMech.Ising.Scaling.Law.isSuppDense_of_contains_suppPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms isSuppDense_of_contains_suppPoly

/--
info: 'StatMech.Ising.Scaling.Law.realToLawSuppₗᵢ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms realToLawSuppₗᵢ

/--
info: 'StatMech.Ising.Scaling.Law.realChartToLawEₗᵢ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms realChartToLawEₗᵢ

/--
info: 'StatMech.Ising.Scaling.Law.realToLawSuppₗᵢ_isingVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms realToLawSuppₗᵢ_isingVec

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSuppModelReal
