/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCBoxMixingProductReduction
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCBoxMixingProductReduction`

* Product subadditivity of rectangle mixing (two factors, all events).
* Re-rooting a sum event gives the unconditioned switched weight.
* Sum box mixing from #112's box mixing, and from single-current mixing + buffer weight.
* The trimmed blocks: `#T' → ∞`, `ρout^{m²} ≤ L`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCBoxMixingProductReduction

open StatMech.Ising.Triviality StatMech.Ising.Criticality StatMech.Sharpness Filter
open scoped symmDiff

example {Ω₁ Ω₂ α₁ α₂ β₁ β₂ : Type*} {w₁ : Ω₁ → ℝ} {w₂ : Ω₂ → ℝ} (hw₁ : Summable w₁)
    (hw₂ : Summable w₂) (h0₁ : ∀ a, 0 ≤ w₁ a) (h0₂ : ∀ b, 0 ≤ w₂ b)
    {ι₁ : Ω₁ → α₁} {o₁ : Ω₁ → β₁} {ι₂ : Ω₂ → α₂} {o₂ : Ω₂ → β₂} {ε₁ ε₂ : ℝ}
    (h₁ : ∀ A B, |innerOuterDefect w₁ ι₁ o₁ A B| ≤ ε₁ * wInt w₁ (fun _ => 1))
    (h₂ : ∀ A B, |innerOuterDefect w₂ ι₂ o₂ A B| ≤ ε₂ * wInt w₂ (fun _ => 1))
    (A : Set (α₁ × α₂)) (B : Set (β₁ × β₂)) :
    |innerOuterDefect (prodW w₁ w₂) (fun p => (ι₁ p.1, ι₂ p.2)) (fun p => (o₁ p.1, o₂ p.2))
        A B| ≤ (ε₁ + ε₂) * wInt (prodW w₁ w₂) (fun _ => 1) :=
  innerOuterDefect_prodW_le hw₁ hw₂ h0₁ h0₂ h₁ h₂ A B

open Classical in
example {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    (x₁ x₂ x₃ x₄ u : V) (Q : (Sym2 V → ℕ) × (Sym2 V → ℕ) → Prop) :
    wInt (reRootedWeight G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u)
        (fun q => if Q (sumData G q) then 1 else 0) =
      wInt (fourCurrentWeight G β J (pairSrc x₂ u) (pairSrc x₁ u) (pairSrc x₄ u)
        (pairSrc x₃ u)) (fun q => if Q (sumData G q) then 1 else 0) := by
  rw [wInt_reRootedWeight_sumEvent G hβ hJ, pairSrc_symmDiff_pairSrc, pairSrc_symmDiff_pairSrc]

example (L : ℕ → ℕ) (S : ℕ → Finset ℕ) (ρin ρout : ℕ → ℕ → ℕ) {δ : ℕ → ℝ}
    (h : InfVol4ReRootedBoxMixing L S ρin ρout δ) :
    InfVol4ReRootedSumBoxMixing L S ρin ρout δ :=
  sumBoxMixing_of_boxMixing h

example (L : ℕ → ℕ) (T : ℕ → Finset ℕ) (ρin ρout : ℕ → ℕ → ℕ) :
    InfVol4ReRootedSumBoxMixing L T ρin ρout fun _ => 4 * 1 + 1 :=
  sumBoxMixing_of_singleCurrent (fun _ => zero_le_one) (singleCurrentBoxMixing_one T ρin ρout)
    (sourceBufferWeight_one L T ρout)

example (T : ℕ → Finset ℕ) (b : ℕ → ℕ → Finset ℕ) :
    IvEvSumLocal T (ivWideShellEv b (fun _ j => ivGeoLo 2 j) fun _ j => ivGeoHi 2 j)
      (fun _ j => ivGeoHi 2 j) fun _ j => ivGeoOut 2 j :=
  ivGeo_sumLocal (by norm_num) T b

example {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) :
    Tendsto (fun R => (ivGeoIndexTrim 3 (L R)).card) atTop atTop :=
  tendsto_card_ivGeoIndexTrim (by norm_num) hL

example {L j : ℕ} (hL : 4 ≤ L) (hj : j ∈ ivGeoIndexTrim 2 L) : ivGeoOut 2 j ^ 4 ≤ L :=
  ivGeoOut_pow_le (le_refl 2) hL hj

example {Good : IvGoodPoint} {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    {η η' ε η'' γ : ℕ → ℝ} (hη : ∀ R, 0 ≤ η R) (hη' : ∀ R, 0 ≤ η' R) (hε : ∀ R, 0 ≤ ε R)
    (hη'' : ∀ R, 0 ≤ η'' R) (hγ : ∀ R, 0 ≤ γ R) (hηt : Tendsto η atTop (nhds 0))
    (hη't : Tendsto η' atTop (nhds 0)) (hεt : Tendsto ε atTop (nhds 0))
    (hη''t : Tendsto η'' atTop (nhds 0)) (hγt : Tendsto γ atTop (nhds 0))
    (hon : InfVol4WideMomentRatioOn (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim 2 (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) 2 j)
      (fun _ j => ivGeoLo 2 j) (fun _ j => ivGeoHi 2 j) Good c₀ η)
    (hbad : InfVol4BadSourceWeight (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim 2 (Nat.sqrt (Nat.sqrt R))) Good η')
    (hsingle : InfVol4SingleCurrentBoxMixing (fun R => ivGeoIndexTrim 2 (Nat.sqrt (Nat.sqrt R)))
      (fun _ j => ivGeoHi 2 j) (fun _ j => ivGeoOut 2 j) ε)
    (hbuf : InfVol4SourceBufferWeight (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim 2 (Nat.sqrt (Nat.sqrt R))) (fun _ j => ivGeoOut 2 j) η'')
    (hglue : InfVol4BlockGlue (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim 2 (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) 2 j)
      (ivWideShellEv (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) 2 j)
        (fun _ j => ivGeoLo 2 j) fun _ j => ivGeoHi 2 j) γ) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop :=
  adc_4d_infinite_volume_block_wick_of_trimmedAnnuli_singleCurrent (le_refl 2) hc₀ hc₁ hη hη'
    hε hη'' hγ hηt hη't hεt hη''t hγt hon hbad hsingle hbuf hglue

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCBoxMixingProductReduction
