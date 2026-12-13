/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCMultiPointAndSecondMoment
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCMultiPointAndSecondMoment`

* Cluster weights sum to `Z(∅)²`.
* The log-free `k = 2` bound and the `k = 3` six-permutation bound from `K3ClusterSlack`.
* The cluster majorant bound `D ≤ Z(∅)² Σ₆` and both diagonal instances of the named Prop.
* The 4D box second moment with constant `36`, from `K3ClusterSlack`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCMultiPointAndSecondMoment

open Finset
open StatMech.Ising.Triviality StatMech.Sharpness
open StatMech.Ising StatMech.Lattice

section Finite

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

example (β : ℝ) (J : Sym2 V → ℝ) (v : V) :
    ∑ S : Finset V, mpMu G β J v S = currentSum G β J ∅ ^ 2 :=
  mp_sum_mpMu G β J v

open Classical in
example {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    (x u y v : V) :
    doubleCurrentEventSum G β J (pairSrc x u) (pairSrc u y) (fun m => CurrentConnected G m u v) ≤
      currentSum G β J ∅ ^ 2 * (twoPt G β J x u * twoPt G β J u v * twoPt G β J v y +
        twoPt G β J x v * twoPt G β J v u * twoPt G β J u y) :=
  mp_k2_le G hβ hJ x u y v

example {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    (x y u v w : V) :
    mpK3Majorant G β J x y u v w ≤ currentSum G β J ∅ ^ 2 * mpPerm6 G β J x y u v w :=
  mpK3Majorant_le_perm6 G hβ hJ x y u v w

open Classical in
example {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    (x y u v w : V) (h : K3ClusterSlack G β J x y u v w) :
    doubleCurrentEventSum G β J (pairSrc x u) (pairSrc u y)
        (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u w) ≤
      currentSum G β J ∅ ^ 2 * mpPerm6 G β J x y u v w :=
  mp_k3_le_perm6_of_clusterSlack G hβ hJ x y u v w h

example {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    (x y u v w : V) : K3ClusterSlack G β J x y u u w ∧ K3ClusterSlack G β J x y u v u :=
  ⟨k3ClusterSlack_left_self G hβ hJ x y u w, k3ClusterSlack_right_self G hβ hJ x y u v⟩

end Finite

example (n : ℕ) (x₁ x₂ x₃ x₄ u : {v // v ∈ boxFinset 4 n})
    (W : Finset {v // v ∈ boxFinset 4 n}) (r₂ : ℕ) (hW : ∀ v ∈ W, supDist u.1 v.1 ≤ r₂)
    (hH₁ : ∀ z ∈ W, box4G n x₁ z ≤ 2 * box4G n x₁ u)
    (hH₂ : ∀ z ∈ W, box4G n z x₂ ≤ 2 * box4G n u x₂)
    (hH₃ : ∀ z ∈ W, box4G n x₃ z ≤ 2 * box4G n x₃ u)
    (hH₄ : ∀ z ∈ W, box4G n z x₄ ≤ 2 * box4G n u x₄)
    (hs₁ : ∀ v ∈ W, ∀ v' ∈ W, K3ClusterSlack (graphS 4 (boxFinset 4 n)) (StatMech.Ising.betaC 4)
      (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) x₁ x₂ u v v')
    (hs₂ : ∀ v ∈ W, ∀ v' ∈ W, K3ClusterSlack (graphS 4 (boxFinset 4 n)) (StatMech.Ising.betaC 4)
      (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) x₃ x₄ u v v') :
    wInt (ivRW n x₁ x₂ x₃ x₄ u)
        (fun q => pairConnCount (graphS 4 (boxFinset 4 n)) W u
          (pairSum _ q.1) (pairSum _ q.2) ^ 2) ≤
      36 * (2 * 2 * 2 * 2) * (∑ v ∈ W, box4G n u v ^ 2) * ivBubble4 (2 * r₂) *
        wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1) :=
  box4_reRooted_secondMoment_le_of_clusterSlack n x₁ x₂ x₃ x₄ u W r₂ hW
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hH₁ hH₂ hH₃ hH₄ hs₁ hs₂

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCMultiPointAndSecondMoment
