/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCK3SlackAndGoodHarnack
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCK3SlackAndGoodHarnack`

* Harnack from the #136 axis gradient, and the `(1/2, 3/2)` bound at a good-Harnack source.
* The uniform second moment `36 · 3⁴ · C' · B(W_j)²` from #149's `K3ClusterSlack`.
* The near part of the block-summed bad weight, `≤ K L(R)⁻³ m₂(R)²`, with rate tending to `0`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCK3SlackAndGoodHarnack

open Filter Finset Topology
open StatMech.Ising.Triviality StatMech.Sharpness
open StatMech.Ising StatMech.Lattice StatMech.Ising.Infrared

example : 0 < ghC := ghC_pos

example (z z' : Site 4) (i : Fin 4) {D w : ℕ} (hzi : |z i| = D)
    (hz : ∀ k, |z k| ≤ D) (hzz : ∀ k, |z' k - z k| ≤ w) (hDw : 2 * w ≤ D) (h2 : 2 ≤ D - w) :
    |freePhysTwoPoint 4 (StatMech.Ising.betaC 4) z' -
        freePhysTwoPoint 4 (StatMech.Ising.betaC 4) z| ≤
      32 * w * ghC / (D : ℝ) ^ 3 :=
  gc_harnack z z' i hzi hz hzz hDw h2

example {L : ℕ} (hL : 2 ≤ L) {x u : Site 4} (h : GoodHarnackPt L x u)
    (v : Site 4) (hv : supDist u v ≤ L) :
    1 / 2 * freePhysTwoPoint 4 (StatMech.Ising.betaC 4) (u - x) ≤
        freePhysTwoPoint 4 (StatMech.Ising.betaC 4) (v - x) ∧
      freePhysTwoPoint 4 (StatMech.Ising.betaC 4) (v - x) ≤
        3 / 2 * freePhysTwoPoint 4 (StatMech.Ising.betaC 4) (u - x) :=
  goodHarnackPt_harnack hL h v hv

example :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (_ : ¬ Summable fun z : Site 4 =>
        freePhysTwoPoint 4 (StatMech.Ising.betaC 4) z ^ 2) (M : ℕ),
      ∀ᶠ n in atTop, ∀ (R j : ℕ), j ∈ adT R →
      ∀ x₁ x₂ x₃ x₄ u : {v // v ∈ boxFinset 4 n},
        x₁.1 ∈ boxFinset 4 M → x₂.1 ∈ boxFinset 4 M → x₃.1 ∈ boxFinset 4 M →
        x₄.1 ∈ boxFinset 4 M → u.1 ∈ boxFinset 4 M →
        GoodHarnack4 (adL R) x₁.1 x₂.1 x₃.1 x₄.1 u.1 →
        (∀ v ∈ adWindowSet n u j, ∀ v' ∈ adWindowSet n u j,
          K3ClusterSlack (graphS 4 (boxFinset 4 n)) (StatMech.Ising.betaC 4)
            (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) x₁ x₂ u v v') →
        (∀ v ∈ adWindowSet n u j, ∀ v' ∈ adWindowSet n u j,
          K3ClusterSlack (graphS 4 (boxFinset 4 n)) (StatMech.Ising.betaC 4)
            (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) x₃ x₄ u v v') →
        wInt (ivRW n x₁ x₂ x₃ x₄ u)
            (fun q => pairConnCount (graphS 4 (boxFinset 4 n)) (adWindowSet n u j) u
              (pairSum _ q.1) (pairSum _ q.2) ^ 2) ≤
          36 * 3 ^ 4 * C' * adBub j ^ 2 * wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1) :=
  box4_adaptive_secondMoment_le

open Classical in
example :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, 1 ≤ R →
      ∑ u ∈ boxFinset 4 (4 * R), ∑ x₁ ∈ boxFinset 4 (2 * R), ∑ x₂ ∈ boxFinset 4 (2 * R),
        ∑ x₃ ∈ boxFinset 4 (2 * R), ∑ x₄ ∈ boxFinset 4 (2 * R),
          (if GoodHarnack4 (adL R) x₁ x₂ x₃ x₄ u then 0 else ivTreeTerm x₁ x₂ x₃ x₄ u) ≤
        K / (adL R : ℝ) ^ 3 * ivBlockM2 R ^ 2 :=
  goodHarnack4_badWeight_near_le

example (K : ℝ) : Tendsto (fun R => K / (adL R : ℝ) ^ 3) atTop (𝓝 0) :=
  tendsto_const_div_adL_cube K

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCK3SlackAndGoodHarnack
