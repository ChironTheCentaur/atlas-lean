/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCEmergentTreeIntersection
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCEmergentTreeIntersection`

* Coarsening never increases the conditional deficit; the deficit splits into a hit deficit
  plus an outer mixing defect.
* #104's Prop implies the sparse-scale Prop on any subfamily of the regular scales.
* The two named inputs with `η₁, η₂ → 0` and `#(S R) → ∞` give the 4D block-spin Wick limit.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCEmergentTreeIntersection

open StatMech.Ising.Triviality StatMech.Ising.Criticality StatMech.Sharpness Filter

example {Ω : Type*} {w : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω) (E : ℕ → Ω → Prop)
    (c₀ : ℝ) (k : ℕ) :
    condHitDeficit w E ({1, 4} : Finset ℕ) c₀ k ≤ condHitDeficit w E ({1, 2, 4} : Finset ℕ) c₀ k :=
  condHitDeficit_le_coarse hw hw0 E (by decide) c₀ k

open Classical in
example {Ω : Type*} {w : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω) (E : ℕ → Ω → Prop)
    (I : Finset ℕ) (c₀ : ℝ) (k : ℕ) :
    condHitDeficit w E I c₀ k ≤
      max 0 (c₀ * wInt w (fun _ => 1) - wInt w (fun ω => if E k ω then 1 else 0)) +
        outerMixingDefect w E I k :=
  condHitDeficit_le_hit_add_mixing hw hw0 E I c₀ k

example {L : ℕ → ℕ} {c₀ : ℝ} {η : ℕ → ℝ} (h : InfVol4ScaleMixingHit L c₀ η) :
    InfVol4SparseScaleMixingHit L (fun R => (ivScaleSet (L R)).filter Even) c₀ η :=
  sparseScaleMixingHit_of_scaleMixingHit (fun _ => Finset.filter_subset _ _) h

example (L : ℕ → ℕ) (S : ℕ → Finset ℕ) : InfVol4AnnulusHitDeficit L S (1 / 2) fun _ => 1 / 2 :=
  annulusHitDeficit_self L S (by norm_num)

example {S : ℕ → Finset ℕ} (hS : ∀ R, S R ⊆ ivScaleSet (Nat.sqrt (Nat.sqrt R)))
    (hSt : Tendsto (fun R => (S R).card) atTop atTop) {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    {η₁ η₂ : ℕ → ℝ} (hη₁ : ∀ R, 0 ≤ η₁ R) (hη₂ : ∀ R, 0 ≤ η₂ R)
    (hη₁t : Tendsto η₁ atTop (nhds 0)) (hη₂t : Tendsto η₂ atTop (nhds 0))
    (hhit : InfVol4AnnulusHitDeficit (fun R => Nat.sqrt (Nat.sqrt R)) S c₀ η₁)
    (hmix : InfVol4AnnulusOuterMixing (fun R => Nat.sqrt (Nat.sqrt R)) S η₂) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop :=
  adc_4d_infinite_volume_block_wick_tendsto_zero_of_hitDeficit_of_outerMixing hS hSt hc₀ hc₁
    hη₁ hη₂ hη₁t hη₂t hhit hmix

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCEmergentTreeIntersection
