/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSuppModelBox
public import Mathlib

/-!
# Tests for `Scaling.LawSuppModelBox`

Axiom audit of the box-independence lemmas and the chart map on family monomials.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSuppModelBox

open StatMech.Ising.Scaling.Law

/--
info: 'StatMech.Ising.Scaling.Law.supportedIn_comp_tau' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms supportedIn_comp_tau

/--
info: 'StatMech.Ising.Scaling.Law.isingMoment_box_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms isingMoment_box_eq

/--
info: 'StatMech.Ising.Scaling.Law.isingVec_withBoxes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms isingVec_withBoxes

/--
info: 'StatMech.Ising.Scaling.Law.FamMono.goodTests' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms FamMono.goodTests

/--
info: 'StatMech.Ising.Scaling.Law.isingVec_of_famTests' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms isingVec_of_famTests

/--
info: 'StatMech.Ising.Scaling.Law.cToIsingOSₗᵢ_toCMono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cToIsingOSₗᵢ_toCMono

/--
info: 'StatMech.Ising.Scaling.Law.chartToLawEₗᵢ_hvec_famTests' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms chartToLawEₗᵢ_hvec_famTests

/--
info: 'StatMech.Ising.Scaling.Law.chartToLawEₗᵢ_toCMono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms chartToLawEₗᵢ_toCMono

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSuppModelBox
