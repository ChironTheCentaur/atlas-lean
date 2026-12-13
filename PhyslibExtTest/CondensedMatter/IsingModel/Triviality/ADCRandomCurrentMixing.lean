/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCRandomCurrentMixing
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCRandomCurrentMixing`

* The sequential Chernoff bound with a summed deficit, and the geometric rank sum.
* #103's single-scale Prop is the zero-deficit case; `η ≡ c₀` always holds.
* The mixing-deficit Prop with `η → 0` gives the re-rooted clustering Prop and the 4D
  block-spin Wick limit.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCRandomCurrentMixing

open StatMech.Ising.Triviality StatMech.Ising.Criticality StatMech.Sharpness Filter

example {Ω : Type*} {w : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω) (E : ℕ → Ω → Prop)
    {c₀ t : ℝ} (hc₀ : c₀ ≤ 1) (ht : 0 ≤ t) (I : Finset ℕ) :
    wInt w (fun ω => Real.exp (-t * (hitPattern E I ω).card)) ≤
      (1 - c₀ * (1 - Real.exp (-t))) ^ I.card * wInt w (fun _ => 1) +
        (1 - Real.exp (-t)) * ∑ k ∈ I, (1 - c₀ * (1 - Real.exp (-t))) ^
          (I.filter (· < k)).card * condHitDeficit w E I c₀ k :=
  wInt_exp_hitCount_le_deficit hw hw0 E hc₀ ht I

example (ρ : ℝ) :
    ∑ k ∈ ({2, 5, 9} : Finset ℕ), ρ ^ (({2, 5, 9} : Finset ℕ).filter (· < k)).card =
      1 + ρ + ρ ^ 2 := by
  rw [sum_rank_pow_eq_geom]; simp [Finset.sum_range_succ]

example {L : ℕ → ℕ} {c₀ : ℝ} (h : InfVol4ScaleConditionalHit L c₀) :
    InfVol4ScaleMixingHit L c₀ fun _ => 0 :=
  infVol4ScaleMixingHit_of_scaleConditionalHit h

example (L : ℕ → ℕ) : InfVol4ScaleMixingHit L (1 / 2) fun _ => 1 / 2 :=
  infVol4ScaleMixingHit_self L (by norm_num)

example {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    {η : ℕ → ℝ} (hη : ∀ R, 0 ≤ η R) (hηt : Tendsto η atTop (nhds 0))
    (h : InfVol4ScaleMixingHit L c₀ η) :
    ∃ M ε : ℕ → ℝ, (∀ R, 0 < M R) ∧ Tendsto M atTop atTop ∧ (∀ R, 0 ≤ ε R) ∧
      Tendsto ε atTop (nhds 0) ∧ InfVol4ReRootedClustering L M ε :=
  exists_reRootedClustering_of_scaleMixingHit hL hc₀ hc₁ hη hηt h

example {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) {η : ℕ → ℝ} (hη : ∀ R, 0 ≤ η R)
    (hηt : Tendsto η atTop (nhds 0))
    (h : InfVol4ScaleMixingHit (fun R => Nat.sqrt (Nat.sqrt R)) c₀ η) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop :=
  adc_4d_infinite_volume_block_wick_tendsto_zero_of_scaleMixingHit hc₀ hc₁ hη hηt h

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCRandomCurrentMixing
