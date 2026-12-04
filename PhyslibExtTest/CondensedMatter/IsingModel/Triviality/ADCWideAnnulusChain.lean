/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCWideAnnulusChain
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCWideAnnulusChain`

* Disjoint blocks: hit blocks are at most hit scales.
* Geometric blocks: `ρout = ρin^m`, locality, disjointness, `#T → ∞`, uniform mixing ratio.
* Wide moment ratio + box mixing + block glue give the 4D block-spin Wick limit.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCWideAnnulusChain

open StatMech.Ising.Triviality StatMech.Ising.Criticality StatMech.Sharpness Filter

open Classical in
example {Ω : Type*} (E : ℕ → Ω → Prop) (b : ℕ → Finset ℕ) (T I : Finset ℕ)
    (hb : ∀ j ∈ T, b j ⊆ I) (hd : (T : Set ℕ).PairwiseDisjoint b) (ω : Ω) :
    (hitPattern (blockHit E b) T ω).card ≤ (hitPattern E I ω).card :=
  card_hitPattern_blockHit_le E b T I hb hd ω

example (m j : ℕ) : ivGeoHi m j ^ m = ivGeoOut m j := ivGeoHi_pow m j

example (m j : ℕ) : ivGeoLo m j ^ m = ivGeoHi m j := ivGeoLo_pow m j

example : ivGeoHi 2 0 = 16 := by decide

example : ivGeoOut 2 0 = 256 := by decide

example {m : ℕ} (hm : 2 ≤ m) {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) :
    Tendsto (fun R => (ivGeoIndex m (L R)).card) atTop atTop :=
  tendsto_card_ivGeoIndex hm hL

example {m : ℕ} (hm : 2 ≤ m) {L j : ℕ} (hj : j ∈ ivGeoIndex m L) :
    ivGeoHi m j * 4 ^ (ivGeoJ m L / 2) ≤ ivGeoOut m j :=
  ivGeoHi_mul_le_out hm hj

example (L : ℕ) (T : Set ℕ) : T.PairwiseDisjoint (ivGeoBlock L 3) :=
  ivGeoBlock_disjoint (by norm_num) L T

example (T : ℕ → Finset ℕ) (b : ℕ → ℕ → Finset ℕ) :
    IvEvLocal T (ivWideShellEv b (fun _ j => ivGeoLo 2 j) fun _ j => ivGeoHi 2 j)
      (fun _ j => ivGeoHi 2 j) fun _ j => ivGeoOut 2 j :=
  ivGeo_local (by norm_num) T b

example (L : ℕ → ℕ) (T : ℕ → Finset ℕ) (b : ℕ → ℕ → Finset ℕ) (Ev : IvEventFamily) :
    InfVol4BlockGlue L T b Ev fun R => (T R).card :=
  blockGlue_card L T b Ev

example {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) {η δ γ : ℕ → ℝ}
    (hη : ∀ R, 0 ≤ η R) (hδ : ∀ R, 0 ≤ δ R) (hγ : ∀ R, 0 ≤ γ R)
    (hηt : Tendsto η atTop (nhds 0)) (hδt : Tendsto δ atTop (nhds 0))
    (hγt : Tendsto γ atTop (nhds 0))
    (hmom : InfVol4WideMomentRatio (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndex 2 (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) 2 j)
      (fun _ j => ivGeoLo 2 j) (fun _ j => ivGeoHi 2 j) c₀ η)
    (hmix : InfVol4ReRootedBoxMixing (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndex 2 (Nat.sqrt (Nat.sqrt R)))
      (fun _ j => ivGeoHi 2 j) (fun _ j => ivGeoOut 2 j) δ)
    (hglue : InfVol4BlockGlue (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndex 2 (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) 2 j)
      (ivWideShellEv (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) 2 j)
        (fun _ j => ivGeoLo 2 j) fun _ j => ivGeoHi 2 j) γ) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop :=
  adc_4d_infinite_volume_block_wick_of_wideAnnuli (le_refl 2) hc₀ hc₁ hη hδ hγ hηt hδt hγt
    hmom hmix hglue

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCWideAnnulusChain
