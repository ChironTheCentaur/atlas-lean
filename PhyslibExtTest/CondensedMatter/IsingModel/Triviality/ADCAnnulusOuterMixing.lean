/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCAnnulusOuterMixing
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCAnnulusOuterMixing`

* The pattern-summed outer mixing defect is bounded by two single inner/outer defects plus the
  approximation errors.
* The concrete sparse family has gap `≥ ivSparseGap` and `#(S R) → ∞`.
* Box mixing and localization give #108's outer mixing Prop, and with the hit deficit the 4D
  block-spin Wick limit.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCAnnulusOuterMixing

open StatMech.Ising.Triviality StatMech.Ising.Criticality StatMech.Sharpness Filter

example {Ω α β : Type*} {w : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω)
    (E : ℕ → Ω → Prop) (I : Finset ℕ) (k : ℕ) (ι : Ω → α) (o : Ω → β) (A : Set α)
    (B : ℕ → Set β) :
    ∃ B₁ B₂ : Set β, outerMixingDefect w E I k ≤
      |innerOuterDefect w ι o A B₁| + |innerOuterDefect w ι o A B₂| +
        3 * wSymmDiff w (E k) (fun ω => ι ω ∈ A) +
          4 * ∑ j ∈ I.filter (k < ·), wSymmDiff w (E j) (fun ω => o ω ∈ B j) :=
  outerMixingDefect_le_of_local hw hw0 E I k ι o A B

example {Ω α β : Type*} {w : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω) (ι : Ω → α)
    (o : Ω → β) (A : Set α) (B : Set β) :
    |innerOuterDefect w ι o A B| ≤ wInt w (fun _ => 1) :=
  abs_innerOuterDefect_le hw hw0 ι o A B

example : (sparseScales 3 (Finset.range 10)).card = 3 := by
  rw [card_sparseScales (by norm_num), Finset.card_range]

example {L k j : ℕ} (hk : k ∈ ivSparseScaleSet L) (hj : j ∈ ivSparseScaleSet L) (hkj : k < j) :
    k + ivSparseGap L ≤ j :=
  ivSparseScaleSet_gap hk hj hkj

example : Tendsto (fun R => (ivSparseScaleSet (Nat.sqrt (Nat.sqrt R))).card) atTop atTop :=
  tendsto_card_ivSparseScaleSet (tendsto_sqrt_atTop.comp tendsto_sqrt_atTop)

example (L : ℕ → ℕ) (S : ℕ → Finset ℕ) (ρin ρout : ℕ → ℕ → ℕ) :
    InfVol4ReRootedBoxMixing L S ρin ρout fun _ => 1 :=
  reRootedBoxMixing_one L S ρin ρout

example (L : ℕ → ℕ) (S : ℕ → Finset ℕ) (ρin ρout : ℕ → ℕ → ℕ) :
    InfVol4AnnulusOuterMixing L S fun R => 2 * 1 + 3 * 1 + 4 * ((S R).card : ℝ) :=
  annulusOuterMixing_of_boxMixing_of_localization (reRootedBoxMixing_one L S ρin ρout)
    (hitLocalization_trivial L S ρin ρout)

example {ρin ρout : ℕ → ℕ → ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) {η₁ δ a b : ℕ → ℝ}
    (hη₁ : ∀ R, 0 ≤ η₁ R) (hδ : ∀ R, 0 ≤ δ R) (ha : ∀ R, 0 ≤ a R) (hb : ∀ R, 0 ≤ b R)
    (hη₁t : Tendsto η₁ atTop (nhds 0)) (hδt : Tendsto δ atTop (nhds 0))
    (hat : Tendsto a atTop (nhds 0)) (hbt : Tendsto b atTop (nhds 0))
    (hhit : InfVol4AnnulusHitDeficit (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivSparseScaleSet (Nat.sqrt (Nat.sqrt R))) c₀ η₁)
    (hmix : InfVol4ReRootedBoxMixing (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivSparseScaleSet (Nat.sqrt (Nat.sqrt R))) ρin ρout δ)
    (hloc : InfVol4HitLocalization (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivSparseScaleSet (Nat.sqrt (Nat.sqrt R))) ρin ρout a b) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop :=
  adc_4d_infinite_volume_block_wick_tendsto_zero_of_hitDeficit_of_boxMixing_of_localization
    hc₀ hc₁ hη₁ hδ ha hb hη₁t hδt hat hbt hhit hmix hloc

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCAnnulusOuterMixing
