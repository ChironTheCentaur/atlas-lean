/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCReRootedSecondMoment
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCReRootedSecondMoment`

* The moment ratio splits into an upper (second-moment) and a lower (first-moment) half.
* Both halves give #111's moment-ratio Prop, and with #108's outer mixing the 4D Wick limit.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCReRootedSecondMoment

open StatMech.Ising.Triviality StatMech.Ising.Criticality StatMech.Sharpness Filter

example {Ω : Type*} {w X : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω)
    (hX0 : ∀ ω, 0 ≤ X ω) (hX1 : ∀ ω, X ω ≤ 7) :
    momentRatioBad w X ((1 / 2 : ℝ) ^ 2 / 3) ≤
      upperMomentBad w X 3 + lowerMomentBad w X (1 / 2) :=
  momentRatioBad_le_upper_add_lower hw hw0 hX0 hX1 (by norm_num) (by norm_num)

example (L : ℕ → ℕ) (S : ℕ → Finset ℕ) : InfVol4ReRootedSecondMomentUpper L S 5 fun _ => 1 :=
  reRootedSecondMomentUpper_one L S 5

example (L : ℕ → ℕ) (S : ℕ → Finset ℕ) : InfVol4ReRootedFirstMomentLower L S 5 fun _ => 1 :=
  reRootedFirstMomentLower_one L S 5

example (L : ℕ → ℕ) (S : ℕ → Finset ℕ) {ηU ηL : ℕ → ℝ}
    (hU : InfVol4ReRootedSecondMomentUpper L S 4 ηU)
    (hL : InfVol4ReRootedFirstMomentLower L S (1 / 2) ηL) :
    InfVol4ReRootedAnnulusMomentRatio L S ((1 / 2) ^ 2 / 4) fun R => ηU R + ηL R :=
  reRootedAnnulusMomentRatio_of_upper_lower (by norm_num) (by norm_num) hU hL

example {S : ℕ → Finset ℕ} (hS : ∀ R, S R ⊆ ivScaleSet (Nat.sqrt (Nat.sqrt R)))
    (hSt : Tendsto (fun R => (S R).card) atTop atTop) {ηU ηL η₂ : ℕ → ℝ}
    (hηU : ∀ R, 0 ≤ ηU R) (hηL : ∀ R, 0 ≤ ηL R) (hη₂ : ∀ R, 0 ≤ η₂ R)
    (hηUt : Tendsto ηU atTop (nhds 0)) (hηLt : Tendsto ηL atTop (nhds 0))
    (hη₂t : Tendsto η₂ atTop (nhds 0))
    (hU : InfVol4ReRootedSecondMomentUpper (fun R => Nat.sqrt (Nat.sqrt R)) S 9 ηU)
    (hL : InfVol4ReRootedFirstMomentLower (fun R => Nat.sqrt (Nat.sqrt R)) S (1 / 3) ηL)
    (hmix : InfVol4AnnulusOuterMixing (fun R => Nat.sqrt (Nat.sqrt R)) S η₂) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop :=
  adc_4d_infinite_volume_block_wick_tendsto_zero_of_upper_lower_of_outerMixing hS hSt
    (by norm_num) (by norm_num) (by norm_num) hηU hηL hη₂ hηUt hηLt hη₂t hU hL hmix

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCReRootedSecondMoment
