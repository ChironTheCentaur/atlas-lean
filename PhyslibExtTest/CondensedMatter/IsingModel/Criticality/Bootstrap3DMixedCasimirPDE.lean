/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedCasimirPDE
public import Mathlib

/-!
# Tests for `Criticality.Bootstrap3DMixedCasimirPDE`

* The `G^{RP}` prefactor coefficients `rpPref δ k` match the series of `((1-ρ)/(1+ρ))^{2δ}`.
* Spins `0` to `3` derive all five ratios from the Casimir equation.
* Spin `3` has the resonance `Δ = 7`; spins `0` to `2` have none.
* PDE block data of spin `≤ 3` yields `MixedOddBlockDataExact5` and its pairing inequalities.
-/

@[expose] public section

namespace PhyslibExtTest.Criticality.Bootstrap3DMixedCasimirPDE

open StatMech.Ising.Criticality.Bootstrap3D

example : rpPref (1 / 2) 3 = -2 := by
  rw [rpPref_three]
  norm_num

example (δ : ℝ) : rpPref δ 1 = -4 * δ := rpPref_one δ

example : MixedCasimirRatiosExact 2 := mixedCasimirRatiosExact_of_le_three (by norm_num)

example : MixedCasimirRatiosExact 3 := mixedCasimirRatiosExact_three

example : mixedResonant 7 3 := mixedResonant_spin3_seven

example (Δ : ℝ) : ¬ mixedResonant Δ 1 := not_mixedResonant_of_le_two (by norm_num)

example {ds de Δ : ℝ} (B : MixedOddBlockDataPDE ds de Δ 2) :
    MixedOddBlockDataExact5 ds de Δ 2 :=
  B.toMixedOddBlockDataExact5OfLeThree (by norm_num)

example {ds de Δ : ℝ} (B : MixedOddBlockDataPDE ds de Δ 1) : B.c 1 ≤ B.c 3 :=
  B.c_le_c_add_two (by norm_num) (k := 1) (by norm_num)

end PhyslibExtTest.Criticality.Bootstrap3DMixedCasimirPDE
