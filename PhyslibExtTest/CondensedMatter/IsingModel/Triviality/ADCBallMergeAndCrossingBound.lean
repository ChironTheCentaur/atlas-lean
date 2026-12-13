/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCBallMergeAndCrossingBound
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCBallMergeAndCrossingBound`

* The good / bad deficit split on a two-point type, and with no bad set.
* The exact exterior total.
* The crossing merge with `K = {c}`.
* The union bound, the sphere count and the annulus crossing bounds with the constant of #25.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCBallMergeAndCrossingBound

open StatMech.Ising.Triviality StatMech.Ising.Criticality StatMech.Sharpness
open StatMech.Ising StatMech.Lattice
open scoped symmDiff

/-- The split with everything good: the deficit is at most `ε Σ X S`. -/
example {X S SE : Bool → ℝ} (hX : ∀ a, 0 ≤ X a) (hS : ∀ a, 0 ≤ S a) (hSE : ∀ a, 0 ≤ SE a)
    {c₀ ε : ℝ} (hc₀ : 0 ≤ c₀) (hε : 0 ≤ ε) (hgood : ∀ a, c₀ * S a ≤ SE a + ε * S a) :
    ∑' a, X a * max 0 (c₀ * S a - SE a) ≤
      c₀ * ∑' a, X a * (if (fun _ => True) a then 0 else 1) * S a + ε * ∑' a, X a * S a :=
  tsum_deficit_le_goodBad (fun _ => True) hX hS hSE (Summable.of_finite) hc₀ hε
    fun a _ => hgood a

section FiniteGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

example (β : ℝ) (J : Sym2 V → ℝ) (Q : Sym2 V → Prop) (A : Finset V) :
    ∑' a, extW G β J Q a * wInt (inPairW G β J Q A a) (fun _ => 1) =
      wInt (pairW G β J A A) (fun _ => 1) :=
  (tsum_extW_mul_inPair_eq G β J Q A).2

/-- Both crossings pass through `c`: no two disjoint crossings. -/
example {Pin Pext : Sym2 V → Prop} [DecidablePred Pin] [DecidablePred Pext]
    (m₁ m₂ : ↥G.edgeFinset → ℕ) (c : V)
    (hcov : ∀ a b, OnEdges G Pin a → OnEdges G Pext b →
      bufConn G Pin Pext (pairSumE G (m₁, m₂)) a b →
        bufConn G Pin Pext (pairSumE G (m₁, m₂)) a c) :
    ¬ TwoDisjointBufferCrossings G Pin Pext (pairSumE G (m₁, m₂)) :=
  not_twoDisjointBufferCrossings_of_merge G m₁ m₂ c {c}
    (fun v hv => Or.inl (by rw [Set.mem_singleton_iff.1 hv]))
    fun a b ha hb hab => ⟨c, rfl, hcov a b ha hb hab⟩

open Classical in
example {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (a b c : V) :
    doubleCurrentEventSum G β J ∅ ∅
        (fun m => ∃ i ∈ ({b, c} : Finset V), CurrentConnected G m a i) ≤
      ∑ i ∈ ({b, c} : Finset V), doubleCurrentEventSum G β J ∅ ∅
        (fun m => CurrentConnected G m a i) :=
  dce_exists_le_sum G hβ hJ ∅ ∅ {b, c} fun i m => CurrentConnected G m a i

end FiniteGraph

example (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) :
    ((box4Sphere n u 1).card : ℝ) ≤ 216 * (1 : ℝ) ^ 3 := by
  exact_mod_cast card_box4Sphere_le n u (le_refl 1)

open Classical in
/-- The 0-Prop bounds at `r₁ = 1, r₂ = 2` and at `r₁ = 2, r₂ = 16`. -/
example : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (u : {v // v ∈ boxFinset 4 n}),
    doubleCurrentEventSum (graphS 4 (boxFinset 4 n)) (StatMech.Ising.betaC 4)
        (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) ∅ ∅
        (fun m => ∃ a ∈ box4Sphere n u 1, ∃ b ∈ box4Sphere n u 2,
          CurrentConnected (graphS 4 (boxFinset 4 n)) m a b) /
      (currentSum (graphS 4 (boxFinset 4 n)) (StatMech.Ising.betaC 4)
        (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) ∅) ^ 2 ≤
    (216 * ((1 : ℕ) : ℝ) ^ 3) * (216 * ((2 : ℕ) : ℝ) ^ 3) *
      (C / (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) ^ 2) ^ 2 := by
  obtain ⟨C, hC, h, -⟩ := box4_sourceless_annulus_crossing_bounds
  exact ⟨C, hC, fun n u => h n u 1 2 le_rfl (by norm_num)⟩

open Classical in
example : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (u : {v // v ∈ boxFinset 4 n}),
    doubleCurrentEventSum (graphS 4 (boxFinset 4 n)) (StatMech.Ising.betaC 4)
        (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) ∅ ∅
        (fun m => ∃ a ∈ box4Sphere n u 2, ∃ b ∈ box4Sphere n u (2 ^ 4),
          CurrentConnected (graphS 4 (boxFinset 4 n)) m a b) /
      (currentSum (graphS 4 (boxFinset 4 n)) (StatMech.Ising.betaC 4)
        (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) ∅) ^ 2 ≤
    746496 * C ^ 2 / ((2 : ℕ) : ℝ) := by
  obtain ⟨C, hC, -, h⟩ := box4_sourceless_annulus_crossing_bounds
  exact ⟨C, hC, fun n u => h n u 2 le_rfl⟩

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCBallMergeAndCrossingBound
