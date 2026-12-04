/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCTwoTargetDecouplingProof
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCTwoTargetDecouplingProof`

* The avoidance gap is nonnegative (ADC's Lemma 2).
* The avoidance-gap Prop gives the two-target decoupling, the three-vertex diagram bound, and with
  the lattice diagram Prop the scale-dependent upper half with no failure weight.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCTwoTargetDecouplingProof

open StatMech StatMech.Ising.Triviality StatMech.Ising.Criticality StatMech.Sharpness Filter
open StatMech.Lattice StatMech.Percolation
open scoped symmDiff

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
example {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    (x a : V) (S : Finset V) : 0 ≤ avoidGap G β J x a S :=
  avoidGap_nonneg G hβ hJ x a S

example {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    (hP : AdcAvoidSubadditive G β J) : AdcTwoTargetDecoupling G β J :=
  adcTwoTargetDecoupling_of_avoidSubadditive G hβ hJ hP

open Classical in
example {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    (hP : AdcAvoidSubadditive G β J) (x₁ x₂ u v v' : V) :
    doubleCurrentEventSum G β J (pairSrc x₁ x₂) ∅
        (fun m => CurrentConnected G m x₁ u ∧ CurrentConnected G m x₁ v ∧
          CurrentConnected G m x₁ v') ≤
      (currentSum G β J ∅) ^ 2 * threeVertexDiagram G β J x₁ x₂ u v v' :=
  threeVertex_hit_le_diagram_of_avoidSubadditive G hβ hJ hP x₁ x₂ u v v'

example (L : ℕ → ℕ) (S : ℕ → Finset ℕ) (K : ℕ → ℝ)
    (hP : ∀ n : ℕ, AdcAvoidSubadditive (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
      (unitEdgeCoupling (graphS 4 (boxFinset 4 n))))
    (hdiag : InfVol4ThreeVertexDiagramBound L S K) :
    InfVol4ReRootedSecondMomentUpperK L S K fun _ => 0 :=
  reRootedSecondMomentUpperK_of_avoidSubadditive_of_diagram hP hdiag

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCTwoTargetDecouplingProof
