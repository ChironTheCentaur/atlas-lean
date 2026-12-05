/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCAdaptiveTwoCoreHeadline
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCAdaptiveTwoCoreHeadline`

* The all-scale annuli tile the window, and the all-scale blocks are disjoint.
* The clustering chain holds on any scale set (here the all-scale blocks).
* The two crossing Props hold trivially with rate `1`.
* The two-core headline.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCAdaptiveTwoCoreHeadline

open Filter Finset Topology
open StatMech.Ising.Triviality StatMech.Sharpness
open StatMech.Ising StatMech.Lattice StatMech.Ising.Infrared

example (n : ℕ) (u : {v // v ∈ StatMech.Ising.boxFinset 4 n}) (j : ℕ) :
    ((adBlockAll j).biUnion fun k => ivAnnulus n u.1 k) = adWindowSet n u j :=
  biUnion_adBlockAll_eq n u j

example (T : Set ℕ) : T.PairwiseDisjoint adBlockAll := adBlockAll_disjoint T

example (L j : ℕ) : adBlock L j ⊆ adBlockAll j := adBlock_subset_adBlockAll L j

example (Good : IvGoodPoint5) : InfVol4AdShellOneSided5 Good fun _ => 1 :=
  infVol4AdShellOneSided5_one Good

example (Good : IvGoodPoint5) (CD : ℝ) : InfVol4AdOffClusterUpper5 Good CD fun _ => 1 :=
  infVol4AdOffClusterUpper5_one Good CD

example : ∃ c : ℝ, 0 < c ∧ ∀ {C₃ : ℝ}, 0 ≤ C₃ → K3Perm6BoundHyp C₃ → ∃ τ : ℝ, 0 < τ ∧
    ∀ {θ : ℕ → ℝ}, (¬ Summable fun z : Site 4 => freePhysTwoPoint 4 (betaC 4) z ^ 2) →
    InfVol4AdShellOneSided5 (fun R _ => GoodHarnack4Box R) θ →
    InfVol4WideFirstMomentLower5 adL adT (fun _ j => adBlockAll j) (fun _ j => adRlo j)
      (fun _ j => adRhi j) (fun R _ => GoodHarnack4Box R) (fun _ j => adBub j) c
      (fun R => θ R / τ) :=
  firstMomentLower5_all_of_oneSided

/-- The headline, with `K3ClusterSlack` giving Core 2 at `C₃ = 1`. -/
example (hk : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W)
      [DecidableRel H.Adj] (β : ℝ) (J : Sym2 W → ℝ), 0 ≤ β → (∀ e ∈ H.edgeFinset, 0 ≤ J e) →
      ∀ x y u v w : W, K3ClusterSlack H β J x y u v w) {θ : ℕ → ℝ} (hθ : ∀ R, 0 ≤ θ R)
    (hθt : Tendsto θ atTop (𝓝 0)) {CD : ℝ} (hCD : 0 < CD) {ηD : ℕ → ℝ} (hηD : ∀ R, 0 ≤ ηD R)
    (hηDt : Tendsto ηD atTop (𝓝 0)) {c₁ : ℝ} (hc₁ : 0 < c₁) (hc₁₁ : c₁ ≤ 1)
    (δ ε₁ ε₂ : ℕ → ℕ → ℝ) (hδ : ∀ R i, 0 ≤ δ R i) (hε₁ : ∀ R i, 0 ≤ ε₁ R i)
    (hε₂ : ∀ R i, 0 ≤ ε₂ R i)
    (hδεt : Tendsto (fun R => ∑ i ∈ range (adSubM R), (c₁ * δ R i + (ε₁ R i + ε₂ R i)))
      atTop (𝓝 0))
    (hos : ¬ (Summable fun z : Site 4 => freePhysTwoPoint 4 (betaC 4) z ^ 2) →
      InfVol4AdShellOneSided5 (fun R _ => GoodHarnack4Box R) θ)
    (hoff : ¬ (Summable fun z : Site 4 => freePhysTwoPoint 4 (betaC 4) z ^ 2) →
      InfVol4AdOffClusterUpper5 (fun R _ => GoodHarnack4Box R) CD ηD)
    (hpieces : ¬ (Summable fun z : Site 4 => freePhysTwoPoint 4 (betaC 4) z ^ 2) →
      InfVol4BallMergePieces adT (fun _ j => adOut j) adSubM (fun _ j i => adSubR j i) c₁ δ ε₁ ε₂) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop :=
  adc_4d_two_core_headline zero_le_one (k3Perm6BoundHyp_one_of_clusterSlack hk) hθ hθt hCD hηD
    hηDt hc₁ hc₁₁ δ ε₁ ε₂ hδ hε₁ hε₂ hδεt hos hoff hpieces

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCAdaptiveTwoCoreHeadline
