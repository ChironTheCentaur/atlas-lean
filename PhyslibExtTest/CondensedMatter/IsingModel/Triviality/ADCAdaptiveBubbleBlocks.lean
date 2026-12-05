/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCAdaptiveBubbleBlocks
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCAdaptiveBubbleBlocks`

* The bubble diverges and doubles on the infinite-bubble branch.
* The first block's radii, and the scale facts on `T_adapt`.
* `J → ∞`, `#T_adapt → ∞`, `M → ∞`.
* Uniform bubble doubling.
* The two-branch headline, both branches.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCAdaptiveBubbleBlocks

open Filter Finset
open scoped Topology
open StatMech.Ising.Triviality StatMech.Sharpness
open StatMech.Ising StatMech.Lattice

local notation "Gc" => StatMech.Ising.Triviality.freePhysTwoPoint 4 (StatMech.Ising.betaC 4)

example (hS : ¬ Summable fun z : Site 4 => Gc z ^ 2) : Tendsto ivBubble4 atTop atTop :=
  tendsto_ivBubble4_of_not_summable hS

/-- The doubling exponent exists after `a = 2`. -/
example (hS : ¬ Summable fun z : Site 4 => Gc z ^ 2) :
    ∃ b, 5 ≤ b ∧ 2 * ivBubble4 (4 ^ 4) + 1 ≤ ivBubble4 (4 ^ b - 1) :=
  exists_bubble_doubling hS 2

/-- The first block starts at `a₀ = 2`, `rlo₀ = 16`, `wlo₀ = 256`. -/
example : adA 0 = 2 ∧ adRlo 0 = 16 ∧ adWlo 0 = 256 := by
  refine ⟨rfl, ?_, ?_⟩ <;> simp [adRlo, adWlo, adA]

example (j : ℕ) : 2 * adA j + 1 ≤ adB j := adB_ge j

example (j : ℕ) : adRlo (j + 1) = 4 * adOut j := adRlo_succ j

example (j : ℕ) : adRhi j ^ 4 ^ (j + 2) = adOut j := adRhi_pow j

example {j j' : ℕ} (h : j < j') : adOut j ≤ adRlo j' := adOut_le_adRlo h

example {R j : ℕ} (hj : j ∈ adT R) : adRlo j ^ 7 ≤ adOut j ∧ adOut j ≤ adL R :=
  ⟨(adT_scales hj).2.2.2.2.1, (adT_scales hj).2.2.2.2.2.1⟩

example : Tendsto adJ atTop atTop := tendsto_adJ

example : Tendsto (fun R => (adT R).card) atTop atTop := tendsto_card_adT

example : Tendsto adSubM atTop atTop := tendsto_adSubM

example {R j i : ℕ} (hj : j ∈ adT R) (hi : i ≤ adSubM R) : adSubR j i = adRhi j ^ 4 ^ i :=
  adSubR_eq hj hi

example (L : ℕ) : (Set.univ : Set ℕ).PairwiseDisjoint (adBlock L) := adBlock_disjoint L _

example (hS : ¬ Summable fun z : Site 4 => Gc z ^ 2) (j : ℕ) : 1 ≤ adBub j :=
  one_le_adBub hS j

example : ∃ C' : ℝ, 0 < C' ∧ ∀ (_ : ¬ Summable fun z : Site 4 => Gc z ^ 2) (j : ℕ),
    ivBubble4 (2 * adWhi j) ≤ C' * adBub j :=
  exists_ivBubble4_two_adWhi_le

/-- The finite branch of the two-branch headline needs none of the hypotheses. -/
example (hS : Summable fun z : Site 4 => Gc z ^ 2) :
    Tendsto ivBlockM2 atTop atTop := by
  have h := adc_4d_block_wick_two_branch (Good := fun _ _ _ _ _ _ => True) (c := 1) (C := 1)
    (c₁ := 1) one_pos one_pos one_pos le_rfl (ηL := 0) (ηU := 0) (η' := 0) (fun _ => le_rfl)
    (fun _ => le_rfl) (fun _ => le_rfl) tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
    0 0 (fun _ _ => le_rfl) (fun _ _ => le_rfl) (by simp)
    (fun h => absurd hS h) (fun h => absurd hS h) (fun h => absurd hS h) (fun h => absurd hS h)
  exact h.2

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCAdaptiveBubbleBlocks
