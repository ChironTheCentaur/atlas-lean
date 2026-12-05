/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCCoverAndClusterCrossings
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCCoverAndClusterCrossings`

* The sum of two currents on the same edges.
* The two unconditional reductions have a positive constant.
* The direct Prop is implied by #153's failure Props.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCCoverAndClusterCrossings

open Filter Finset
open StatMech.Ising.Triviality

/-- `curOnAdd` adds pointwise. -/
example {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Q : Sym2 V → Prop} (a b : CurOn G Q) (e : ↥G.edgeFinset) :
    (curOnAdd G a b).1 e = a.1 e + b.1 e := rfl

/-- The unconditional `θ₂` reduction provides a positive constant. -/
example : ∃ C : ℝ, 0 < C := by
  obtain ⟨C, hC, -⟩ := pairCoverFailure2_of_cluster_pow4
  exact ⟨C, hC⟩

/-- The unconditional direct merge reduction provides a positive constant. -/
example : ∃ C : ℝ, 0 < C := by
  obtain ⟨C, hC, -⟩ := interExtra2_of_cluster_pow4
  exact ⟨C, hC⟩

/-- The direct Prop is never stronger than #153's failure Props. -/
example {T : ℕ → Finset ℕ} {ρout : ℕ → ℕ → ℕ} {M : ℕ → ℕ} {r : ℕ → ℕ → ℕ → ℕ}
    {θ₁ θ₂ : ℕ → ℕ → ℝ} (h₁ : InfVol4SingleTwoCrossings T ρout M r θ₁)
    (h₂ : InfVol4PairCoverFailure2 T ρout M r θ₂) :
    InfVol4InterExtraCrossing2 T ρout M r (fun R i => 2 * θ₁ R i + θ₂ R i) :=
  interExtra2_of_pieces h₁ h₂

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCCoverAndClusterCrossings
