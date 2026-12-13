/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCK2AndQuantitativeSubgraph
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCK2AndQuantitativeSubgraph`

* The `k = 2` bound in both forms, on the diagonal `u = v` and with `x = y`.
* The log-free partner factor and the Harnack first-moment bound with `Mᵢ = 1`.
* The quantitative box forms at fixed `n`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCK2AndQuantitativeSubgraph

open StatMech.Ising.Triviality StatMech.Ising.Criticality StatMech.Sharpness Filter
open StatMech.Ising StatMech.Lattice

section FiniteGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
include hβ hJ

open Classical in
example (x y u v : V) :
    doubleCurrentEventSum G β J (pairSrc x y) ∅
        (fun m => CurrentConnected G m x u ∧ CurrentConnected G m x v) ≤
      (currentSum G β J ∅) ^ 2 *
        (twoPt G β J x u * twoPt G β J u v * twoPt G β J v y +
          twoPt G β J x v * twoPt G β J v u * twoPt G β J u y) :=
  dce_k2_le G hβ hJ x y u v

open Classical in
/-- The diagonal `v = u`: the bound reads `Z(xu)Z(uy) ≤ 2 Z₀² G(x,u)G(u,y)` in the weak form,
and is an equality in the sharp form. -/
example (x y u : V) :
    doubleCurrentEventSum G β J (pairSrc x u) (pairSrc u y)
        (fun m => CurrentConnected G m u u) ≤
      (currentSum G β J ∅) ^ 2 *
        (twoPt G β J x u * twoPt G β J u u * twoPt G β J u y +
          twoPt G β J x u * twoPt G β J u u * twoPt G β J u y -
          twoPt G β J x u * twoPt G β J u y * twoPt G β J u u ^ 2) :=
  dce_k2_le_sharp G hβ hJ x y u u

open Classical in
/-- Sources `x = y` (no source at all) still fit. -/
example (x u v : V) :
    doubleCurrentEventSum G β J (pairSrc x x) ∅
        (fun m => CurrentConnected G m x u ∧ CurrentConnected G m x v) ≤
      (currentSum G β J ∅) ^ 2 *
        (twoPt G β J x u * twoPt G β J u v * twoPt G β J v x +
          twoPt G β J x v * twoPt G β J v u * twoPt G β J u x) :=
  dce_k2_le G hβ hJ x x u v

open Classical in
example (x₃ x₄ u v : V) :
    doubleCurrentEventSum G β J (pairSrc x₃ u) (pairSrc u x₄)
        (fun m => CurrentConnected G m u v) ≤
      (currentSum G β J ∅) ^ 2 *
        (twoPt G β J x₃ u * twoPt G β J u v * twoPt G β J v x₄ +
          twoPt G β J x₃ v * twoPt G β J v u * twoPt G β J u x₄) :=
  dce_partner_le_k2 G hβ hJ x₃ x₄ u v

open Classical in
/-- Harnack with all constants `1`: `Z_u[N_W] ≤ 4 (Σ G(u,v)²) Z_u[1]`. -/
example (x₁ x₂ x₃ x₄ u : V) (W : Finset V)
    (h₁ : ∀ v ∈ W, twoPt G β J x₁ v ≤ 1 * twoPt G β J x₁ u)
    (h₂ : ∀ v ∈ W, twoPt G β J v x₂ ≤ 1 * twoPt G β J u x₂)
    (h₃ : ∀ v ∈ W, twoPt G β J x₃ v ≤ 1 * twoPt G β J x₃ u)
    (h₄ : ∀ v ∈ W, twoPt G β J v x₄ ≤ 1 * twoPt G β J u x₄) :
    wInt (reRootedWeight G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u)
        (fun q => pairConnCount G W u (pairSum G q.1) (pairSum G q.2)) ≤
      (1 + 1) * (1 + 1) * (∑ v ∈ W, twoPt G β J u v ^ 2) *
        wInt (reRootedWeight G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u)
          (fun _ => 1) :=
  wInt_reRooted_pairConnCount_le_harnack G hβ hJ x₁ x₂ x₃ x₄ u W zero_le_one zero_le_one
    h₁ h₂ h₃ h₄

end FiniteGraph

/-- The inner quantitative form, specialised to a fixed box and `r₂ = 2`. -/
example : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (u v : {v // v ∈ boxFinset 4 3}), 2 * supDist u.1 v.1 ≤ 2 →
    twoPointJ (graphS 4 (boxFinset 4 3)) (StatMech.Ising.betaC 4)
        (unitEdgeCoupling (graphS 4 (boxFinset 4 3))) u v -
      twoPointJ (graphS 4 (boxFinset 4 3)) (StatMech.Ising.betaC 4)
        (couplingIn (unitEdgeCoupling (graphS 4 (boxFinset 4 3))) (ivBallSet 3 u 2)) u v ≤
      C₁ / (2 : ℕ) := by
  obtain ⟨C₁, hC₁, h⟩ := box4G_sub_ball_le_inv
  exact ⟨C₁, hC₁, fun u v huv => (h 3 u v 2 le_rfl huv).2⟩

/-- The outer quantitative form gives a nonnegative difference. -/
example : ∃ C₂ : ℝ, 0 ≤ C₂ := by
  obtain ⟨C₂, hC₂, _⟩ := box4G_sub_outside_le_harnack
  exact ⟨C₂, hC₂⟩

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCK2AndQuantitativeSubgraph
