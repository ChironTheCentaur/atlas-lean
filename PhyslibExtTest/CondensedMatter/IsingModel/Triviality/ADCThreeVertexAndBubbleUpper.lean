/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCThreeVertexAndBubbleUpper
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCThreeVertexAndBubbleUpper`

* The sourceless three-vertex bound in both forms, and its diagonal tightness.
* The harmonic bound at small radii.
* The three 4D bubble bounds, from the hypothesis and with the constant of #25.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCThreeVertexAndBubbleUpper

open StatMech.Ising.Triviality StatMech.Ising.Criticality StatMech.Sharpness
open StatMech.Ising StatMech.Lattice
open scoped symmDiff

section FiniteGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
example {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (a b c : V) :
    doubleCurrentEventSum G β J ∅ ∅
        (fun m => CurrentConnected G m a b ∧ CurrentConnected G m a c) /
      (currentSum G β J ∅) ^ 2 ≤
    ∑ z : V, twoPt G β J a z * twoPt G β J z b * twoPt G β J z c * fourPt G β J a b c z :=
  sourceless_doubleCurrent_threeVertex_le_fourPt G hβ hJ a b c

open Classical in
/-- The diagonal `b = c`: the same bound at a repeated vertex. -/
example {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (a b : V) :
    doubleCurrentEventSum G β J ∅ ∅
        (fun m => CurrentConnected G m a b ∧ CurrentConnected G m a b) /
      (currentSum G β J ∅) ^ 2 ≤
    ∑ z : V, twoPt G β J a z * twoPt G β J z b * twoPt G β J z b *
      (twoPt G β J a b * twoPt G β J b z + twoPt G β J a b * twoPt G β J b z +
        twoPt G β J a z * twoPt G β J b b) :=
  sourceless_doubleCurrent_threeVertex_le G hβ hJ a b b

example {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (a b : V) :
    twoPt G β J a b ^ 2 ≤
      ∑ z : V, twoPt G β J a z * twoPt G β J z b * twoPt G β J z a * fourPt G β J a b a z :=
  threeVertex_diag_ge G hβ hJ a b

open Classical in
example (β : ℝ) (J : Sym2 V → ℝ) (a b c : V) :
    doubleCurrentEventSum G β J ∅ ∅
        (fun m => CurrentConnected G m a b ∧ CurrentConnected G m a c) =
      sourcePairConnSum G β J (pairSrc a b) (pairSrc a b) a c :=
  doubleCurrentEventSum_conn_conn_eq G β J a b c

end FiniteGraph

example :
    ∑ r ∈ Finset.Icc (1 : ℕ) 3, (1 : ℝ) / r ≤ Real.log (((3 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) + 1 :=
  sum_Icc_inv_le_log_div le_rfl (by norm_num)

example {C : ℝ} (hIR : Box4IR C) (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) :
    ∑ v ∈ (Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
        (fun v => supDist u.1 v.1 ≤ 10), box4G n u v ^ 2 ≤
      1 + 216 * C ^ 2 * (Real.log (10 : ℕ) + 1) :=
  box4_bubble_le_log hIR n u 10

example {C : ℝ} (hIR : Box4IR C) (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) :
    ∑ v ∈ (Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
        (fun v => 2 ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < 16), box4G n u v ^ 2 ≤
      216 * C ^ 2 * (Real.log ((16 : ℕ) / (2 : ℕ) : ℝ) + 1) :=
  box4_annulus_bubble_le_log hIR n u (by norm_num) (by norm_num)

example : ∃ C : ℝ, 0 < C ∧ Box4IR C := box4IR_exists

/-- The wide double bubble at `C` of #25, with no hypothesis. -/
example : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (r₁ r₂ : ℕ),
    ∑ v ∈ (Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
        (fun v => r₁ ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < r₂),
      ∑ v' ∈ (Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
        (fun v => r₁ ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < r₂),
        box4G n u v ^ 2 * box4G n v v' ^ 2 ≤
      (∑ v ∈ (Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
        (fun v => r₁ ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < r₂), box4G n u v ^ 2) *
        (1 + 216 * C ^ 2 * (Real.log ((2 * r₂ : ℕ) : ℝ) + 1)) := by
  obtain ⟨C, hC, _, _, _, h⟩ := box4_bubble_bounds
  exact ⟨C, hC, h⟩

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCThreeVertexAndBubbleUpper
