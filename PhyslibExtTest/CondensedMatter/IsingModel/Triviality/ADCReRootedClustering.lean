/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCReRootedClustering
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCReRootedClustering`

* The re-rooting inequality for the cluster-intersection indicator on finite graphs.
* The `ε ≡ 1` case of the re-rooted clustering Prop.
* The re-rooted Prop gives the improved tree bound and the 4D block-spin Wick limit.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCReRootedClustering

open StatMech.Ising.Triviality StatMech.Ising.Criticality StatMech.Sharpness Filter

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

example {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    (A₁ B₁ A₂ B₂ : Finset V) {ι : Type*} (I : Finset ι) (A : V → ι → Finset V)
    (hA : ∀ u j j', j ≠ j' → Disjoint (A u j) (A u j')) {M : ℝ} (hM : 0 < M) (x₁ x₃ : V) :
    fourCurrentClusterIntersectSum G β J A₁ B₁ A₂ B₂ x₁ x₃ ≤
      ∑ u : V, fourCurrentReRootedFewSum G β J A₁ B₁ A₂ B₂ I A M x₁ x₃ u +
        (1 / M) * fourCurrentIntersectionCardSum G β J A₁ B₁ A₂ B₂ x₁ x₃ :=
  fourCurrentClusterIntersectSum_le_reRooted G hβ hJ A₁ B₁ A₂ B₂ I A hA hM x₁ x₃

example (L : ℕ → ℕ) (M : ℕ → ℝ) : InfVol4ReRootedClustering L M fun _ => 1 :=
  infVol4ReRootedClustering_one L M

example {L : ℕ → ℕ} {M ε : ℕ → ℝ} (hM : ∀ R, 0 < M R) (hε : ∀ R, 0 ≤ ε R)
    (h : InfVol4ReRootedClustering L M ε) :
    InfVol4ImprovedTreeDiagram L (fun R => 1 / (ε R + 1 / M R)) :=
  infVol4ImprovedTreeDiagram_of_reRooted hM hε h

example {δ : ℝ} (hδ : 0 < δ) {ε : ℕ → ℝ} (hε : ∀ R, 0 ≤ ε R)
    (hεt : Tendsto ε atTop (nhds 0))
    (h : InfVol4ReRootedClustering (fun R => Nat.sqrt (Nat.sqrt R))
      (ivAmpMult δ fun R => Nat.sqrt (Nat.sqrt R)) ε) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop :=
  adc_4d_infinite_volume_block_wick_tendsto_zero_of_reRooted_scales hδ hε hεt h

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCReRootedClustering
