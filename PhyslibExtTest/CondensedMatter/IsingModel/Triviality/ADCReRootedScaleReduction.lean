/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCReRootedScaleReduction
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCReRootedScaleReduction`

* The sequential Chernoff bound for a summable non-negative weight.
* The `c₀ = 0` case of the single-scale Prop.
* The single-scale Prop gives the re-rooted clustering Prop and the 4D block-spin Wick limit.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCReRootedScaleReduction

open StatMech.Ising.Triviality StatMech.Ising.Criticality StatMech.Sharpness Filter

example {Ω : Type*} {w : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω) (E : ℕ → Ω → Prop)
    {c₀ t : ℝ} (hc₀ : c₀ ≤ 1) (ht : 0 ≤ t) (I : Finset ℕ) (h : OuterCondHit w E I c₀)
    (M : ℝ) :
    wInt w (fun ω => if ((hitPattern E I ω).card : ℝ) < M then 1 else 0) ≤
      Real.exp (t * M) * (1 - c₀ * (1 - Real.exp (-t))) ^ I.card * wInt w (fun _ => 1) :=
  wInt_hitCount_lt_le hw hw0 E hc₀ ht I h M

example (L : ℕ → ℕ) : InfVol4ScaleConditionalHit L 0 := infVol4ScaleConditionalHit_zero L

example {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    (h : InfVol4ScaleConditionalHit L c₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ ε : ℕ → ℝ, (∀ R, 0 ≤ ε R) ∧ Tendsto ε atTop (nhds 0) ∧
      InfVol4ReRootedClustering L (ivAmpMult δ L) ε :=
  exists_reRootedClustering_ivAmpMult_of_scaleConditionalHit hL hc₀ hc₁ h

example {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    (h : InfVol4ScaleConditionalHit (fun R => Nat.sqrt (Nat.sqrt R)) c₀) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop :=
  adc_4d_infinite_volume_block_wick_tendsto_zero_of_scaleConditionalHit hc₀ hc₁ h

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCReRootedScaleReduction
