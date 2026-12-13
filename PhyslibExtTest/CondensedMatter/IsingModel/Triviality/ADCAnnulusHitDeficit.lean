/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCAnnulusHitDeficit
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCAnnulusHitDeficit`

* Paley–Zygmund in `wInt` form; the single-point deficit vanishes at a good moment ratio.
* The moment-ratio Prop gives #108's hit-deficit Prop, and with the outer mixing the 4D
  block-spin Wick limit.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCAnnulusHitDeficit

open StatMech.Ising.Triviality StatMech.Ising.Criticality StatMech.Sharpness Filter

example {Ω : Type*} {w X : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω)
    (hX0 : ∀ ω, 0 ≤ X ω) (hX1 : ∀ ω, X ω ≤ 7) :
    (wInt w X) ^ 2 ≤
      wInt w (fun ω => if 0 < X ω then 1 else 0) * wInt w (fun ω => X ω ^ 2) :=
  wInt_paley_zygmund hw hw0 hX0 hX1

example {Ω : Type*} {w X : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω)
    (hX0 : ∀ ω, 0 ≤ X ω) (hX1 : ∀ ω, X ω ≤ 7)
    (hgood : (1 / 2 : ℝ) * wInt w (fun _ => 1) * wInt w (fun ω => X ω ^ 2) ≤ (wInt w X) ^ 2)
    (hpos : 0 < wInt w (fun ω => X ω ^ 2)) :
    max 0 ((1 / 2 : ℝ) * wInt w (fun _ => 1) -
      wInt w (fun ω => if 0 < X ω then 1 else 0)) = 0 := by
  have h := hitDeficit_le_momentRatioBad hw hw0 hX0 hX1 (c₀ := 1 / 2) (by norm_num)
    (f := fun ω => if 0 < X ω then 1 else 0) fun _ => rfl
  unfold momentRatioBad at h
  simp only [hgood, hpos, and_self, ↓reduceIte, mul_zero] at h
  exact le_antisymm h (le_max_left _ _)

example (L : ℕ → ℕ) (S : ℕ → Finset ℕ) {η : ℕ → ℝ}
    (h : InfVol4ReRootedAnnulusMomentRatio L S (1 / 3) η) :
    InfVol4AnnulusHitDeficit L S (1 / 3) fun R => 1 / 3 * η R :=
  annulusHitDeficit_of_momentRatio (by norm_num) h

example (L : ℕ → ℕ) (S : ℕ → Finset ℕ) : InfVol4ReRootedAnnulusMomentRatio L S 5 fun _ => 1 :=
  reRootedAnnulusMomentRatio_one L S 5

example {S : ℕ → Finset ℕ} (hS : ∀ R, S R ⊆ ivScaleSet (Nat.sqrt (Nat.sqrt R)))
    (hSt : Tendsto (fun R => (S R).card) atTop atTop) {η η₂ : ℕ → ℝ}
    (hη : ∀ R, 0 ≤ η R) (hη₂ : ∀ R, 0 ≤ η₂ R)
    (hηt : Tendsto η atTop (nhds 0)) (hη₂t : Tendsto η₂ atTop (nhds 0))
    (hmom : InfVol4ReRootedAnnulusMomentRatio (fun R => Nat.sqrt (Nat.sqrt R)) S (1 / 2) η)
    (hmix : InfVol4AnnulusOuterMixing (fun R => Nat.sqrt (Nat.sqrt R)) S η₂) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop :=
  adc_4d_infinite_volume_block_wick_tendsto_zero_of_momentRatio_of_outerMixing hS hSt
    (by norm_num) (by norm_num) hη hη₂ hηt hη₂t hmom hmix

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCAnnulusHitDeficit
