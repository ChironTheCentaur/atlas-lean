/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCTwoTargetSwitching
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCTwoTargetSwitching`

* Switching with both currents sourced, and two separate connections by switching twice.
* The two-target decoupling Prop holds on its diagonal; it gives the three-vertex diagram bound,
  and with the lattice diagram Prop the (scale-dependent) upper half with no failure weight.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCTwoTargetSwitching

open StatMech StatMech.Ising.Triviality StatMech.Ising.Criticality StatMech.Sharpness Filter
open StatMech.Lattice StatMech.Percolation
open scoped symmDiff

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
example (β : ℝ) (J : Sym2 V → ℝ) (A C : Finset V) (a b : V) :
    doubleCurrentEventSum G β J (A ∆ pairSrc a b) (C ∆ pairSrc a b)
        (fun m => True ∧ CurrentConnected G m a b) =
      doubleCurrentEventSum G β J A C (fun m => True ∧ CurrentConnected G m a b) :=
  doubleCurrentEventSum_switch_general G β J A C a b _

open Classical in
example {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    (B : Finset V) (x a v : V) :
    doubleCurrentEventSum G β J (pairSrc x a) B
        (fun m => CurrentConnected G m x v ∧ CurrentConnected G m x v) *
        (currentSum G β J ∅) ^ 2 ≤
      fourCurrentTwoTargetSum G β J (pairSrc x a) ∅ B ∅ x v v :=
  adcTwoTargetDecoupling_diag G hβ hJ B x a v

open Classical in
example {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    (hD : AdcTwoTargetDecoupling G β J) (x₁ x₂ u v v' : V) :
    doubleCurrentEventSum G β J (pairSrc x₁ x₂) ∅
        (fun m => CurrentConnected G m x₁ u ∧ CurrentConnected G m x₁ v ∧
          CurrentConnected G m x₁ v') ≤
      (currentSum G β J ∅) ^ 2 * threeVertexDiagram G β J x₁ x₂ u v v' :=
  threeVertex_hit_le_diagram G hβ hJ hD x₁ x₂ u v v'

example (L : ℕ → ℕ) (S : ℕ → Finset ℕ)
    (hD : ∀ n : ℕ, AdcTwoTargetDecoupling (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
      (unitEdgeCoupling (graphS 4 (boxFinset 4 n))))
    (hdiag : InfVol4ThreeVertexDiagramBound L S fun _ => 7) :
    InfVol4ReRootedSecondMomentUpper L S 7 fun _ => 0 :=
  reRootedSecondMomentUpper_of_twoTarget_of_diagram hD hdiag

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCTwoTargetSwitching
