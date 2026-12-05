/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCFirstMomentBubbleLower
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCFirstMomentBubbleLower`

* The sharp first-moment lower bound, its exchanged and squared-bubble forms, and Griffiths II.
* The wide count: rooted and re-rooted lower bounds, the normalization, the ratio form.
* The interior lower bound and the box form at `β_c(4)`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCFirstMomentBubbleLower

open StatMech.Ising.Triviality StatMech.Ising.Criticality StatMech.Sharpness Filter
open StatMech.Ising StatMech.Lattice

section FiniteGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
include hβ hJ

open Classical in
example (x₁ u x₂ v : V) :
    (currentSum G β J ∅) ^ 2 * (twoPt G β J x₁ v * twoPt G β J u v * twoPt G β J u x₂) ≤
      doubleCurrentEventSum G β J (pairSrc x₁ u) (pairSrc u x₂)
        (fun m => CurrentConnected G m u v) :=
  dce_firstMoment_conn_ge G hβ hJ x₁ u x₂ v

open Classical in
example (x₁ u x₂ v : V) :
    (currentSum G β J ∅) ^ 2 * (twoPt G β J x₁ u * twoPt G β J u v * twoPt G β J v x₂) ≤
      doubleCurrentEventSum G β J (pairSrc x₁ u) (pairSrc u x₂)
        (fun m => CurrentConnected G m u v) :=
  dce_firstMoment_conn_ge_symm G hβ hJ x₁ u x₂ v

open Classical in
example (x₁ u x₂ v : V) :
    (currentSum G β J ∅) ^ 2 * (twoPt G β J x₁ u * twoPt G β J u x₂ * twoPt G β J u v ^ 2) ≤
      doubleCurrentEventSum G β J (pairSrc x₁ u) (pairSrc u x₂)
        (fun m => CurrentConnected G m u v) :=
  dce_firstMoment_conn_ge_sq G hβ hJ x₁ u x₂ v

example (x u v : V) : twoPt G β J x u * twoPt G β J u v ≤ twoPt G β J x v :=
  twoPt_mul_twoPt_le G hβ hJ x u v

/-- Degenerate case `v = u`: the bound reads `Z₀² G(x₁,u) G(u,x₂) ≤ Z(x₁u) Z(ux₂)`. -/
example (x₁ u x₂ : V) :
    (currentSum G β J ∅) ^ 2 * (twoPt G β J x₁ u * twoPt G β J u u * twoPt G β J u x₂) ≤
      currentSum G β J (pairSrc x₁ u) * currentSum G β J (pairSrc u x₂) := by
  classical
  refine (dce_firstMoment_conn_ge G hβ hJ x₁ u x₂ u).trans (le_of_eq ?_)
  rw [← dce_true_ws]
  exact dce_congr_ws G β J _ _ fun m => ⟨fun _ => trivial, fun _ => SimpleGraph.Reachable.refl u⟩

example (x₁ x₂ x₃ x₄ u : V) (W : Finset V) :
    (currentSum G β J ∅) ^ 4 * ∑ v ∈ W,
        (twoPt G β J x₁ v * twoPt G β J u v * twoPt G β J u x₂) *
          (twoPt G β J x₃ v * twoPt G β J u v * twoPt G β J u x₄) ≤
      wInt (reRootedWeight G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u)
        (fun q => pairConnCount G W u (pairSum G q.1) (pairSum G q.2)) :=
  wInt_reRooted_pairConnCount_ge G hβ hJ x₁ x₂ x₃ x₄ u W

example (x₁ x₂ x₃ x₄ u : V) (W : Finset V) :
    wInt (reRootedWeight G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u) (fun _ => 1) *
        ∑ v ∈ W, twoPt G β J x₁ v * twoPt G β J x₃ v * twoPt G β J u v ^ 2 ≤
      twoPt G β J x₁ u * twoPt G β J x₃ u *
        wInt (reRootedWeight G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u)
          (fun q => pairConnCount G W u (pairSum G q.1) (pairSum G q.2)) :=
  reRooted_pairConnCount_ratio_ge G hβ hJ x₁ x₂ x₃ x₄ u W

end FiniteGraph

example (M : ℕ) :
    ∀ᶠ n in atTop, ∀ a b : {v // v ∈ boxFinset 4 n}, a.1 ∈ boxFinset 4 M →
      b.1 ∈ boxFinset 4 M →
        (1 / 2 : ℝ) * freePhysTwoPoint 4 (StatMech.Ising.betaC 4) (b.1 - a.1) ≤
          freeCorr 4 (StatMech.Ising.betaC 4) (boxFinset 4 n) a b :=
  freeCorr_box_ge_uniform betaC_four_pos.le (by norm_num) M

example (M : ℕ) := ivRW_pairConnCount_ge_freePhys M

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCFirstMomentBubbleLower
