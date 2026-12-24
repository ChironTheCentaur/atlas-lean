/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TruncatedEvenLaw
public import Mathlib

/-!
# Tests for `Scaling.TruncatedEvenLaw`

* Bilinear pairings on the reflection space `RS` have an operator norm (the reason for `RS`).
* Axiom audit of the headlines.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.TruncatedEvenLaw

open MeasureTheory StatMech.Ising.Scaling.ReflectionSemigroup StatMech.Ising.Scaling.TruncatedEvenLaw

example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Θ : Ω → Ω}
    {hΘ : MeasurePreserving Θ μ μ}
    {V : Submodule ℂ (Lp ℂ 2 μ)}
    [Fact ((∀ x, reflL2 Θ hΘ (reflL2 Θ hΘ x) = x) ∧ IsRP (reflL2 Θ hΘ) V)]
    (B : RS Θ hΘ V →L[ℂ] RS Θ hΘ V →L[ℂ] ℂ) (u v : RS Θ hΘ V) :
    ‖B u v‖ ≤ ‖B‖ * ‖u‖ * ‖v‖ :=
  B.le_opNorm₂ u v

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenLaw.costRealInputW_of_polar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms StatMech.Ising.Scaling.TruncatedEvenLaw.costRealInputW_of_polar
/--
info: 'StatMech.Ising.Scaling.TruncatedEvenLaw.costRealInputW_sub_of_polar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms StatMech.Ising.Scaling.TruncatedEvenLaw.costRealInputW_sub_of_polar
/--
info: 'StatMech.Ising.Scaling.TruncatedEvenLaw.eq_two_of_polar_truncations_qiu' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms StatMech.Ising.Scaling.TruncatedEvenLaw.eq_two_of_polar_truncations_qiu

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenLaw.costRealInputW_iff_weightedCost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.TruncatedEvenLaw.costRealInputW_iff_weightedCost

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.TruncatedEvenLaw
