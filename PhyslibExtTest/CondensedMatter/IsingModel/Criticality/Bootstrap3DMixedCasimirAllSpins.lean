/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedCasimirAllSpins
public import Mathlib

/-!
# Tests for `Criticality.Bootstrap3DMixedCasimirAllSpins`

* `c_1, c_2, c_3` of a spin-`7` formal block, from the Casimir equation alone.
* The two level-sum identities give `MixedCasimirRatiosExact` at spin `9` and at every spin.
* The Legendre family: `mixGhat` at `d = 0` is the level-`0` sequence, and the `d = -5` member
  vanishes at `ℓ = 4`.
-/

@[expose] public section

namespace PhyslibExtTest.Criticality.Bootstrap3DMixedCasimirAllSpins

open StatMech.Ising.Criticality.Bootstrap3D

example {Δ δ : ℝ} (F : MixedCasimirFormalBlock Δ 7 δ) (hΔ : (8 : ℝ) < Δ)
    (hnr : ¬ mixedResonant Δ 7) : F.rpCoeff 2 = rpB2 Δ 7 δ * F.rpCoeff 0 :=
  (mixedRatios_c123_of_four_le F (by norm_num) (by norm_num; linarith) hnr).2.1

example (h4 : MixedLevelRatioExact4) (h5 : MixedLevelRatioExact5) : MixedCasimirRatiosExact 9 :=
  mixedCasimirRatiosExact_of_four_le h4 h5 (by norm_num)

example (h4 : MixedLevelRatioExact4) (h5 : MixedLevelRatioExact5) (ℓ : ℕ) :
    MixedCasimirRatiosExact ℓ :=
  mixedCasimirRatiosExact_all h4 h5 ℓ

example (a0 : ℤ → ℝ) : mixGhat ((4 : ℕ) : ℝ) a0 (-5) = fun _ => 0 := mixGhat_four_m5 a0

example (L : ℝ) (a0 : ℤ → ℝ) : mixGhat L a0 0 = a0 := rfl

end PhyslibExtTest.Criticality.Bootstrap3DMixedCasimirAllSpins
