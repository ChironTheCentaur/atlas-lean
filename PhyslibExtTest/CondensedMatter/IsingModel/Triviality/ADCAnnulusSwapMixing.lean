/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCAnnulusSwapMixing
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCAnnulusSwapMixing`

* Lemma B feeds Lemma A: the not-crossing witness switches the pair `(wy, x₀w)` back to
  `(∅, x₀y)` (the identity read right to left).
* The witness gives `x₀ ↔ w` in the summed current.
* The two-step bound at numbers.
* The axioms of every declaration.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCAnnulusSwapMixing

open Finset
open scoped symmDiff
open StatMech.Sharpness StatMech.Ising.Triviality

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
/-- Lemma B's witness, read on the summed current, makes Lemma A applicable. -/
example {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    (Pin Pout : Sym2 V → Prop) (x₀ w y : V) (F H : (↥G.edgeFinset → ℕ) → Prop) :
    pairEventSum G β J ∅ (pairSrc x₀ y)
        (fun p q => F (restrictCur G Pin p) ∧ H (restrictCur G Pout q) ∧
          SwapWitness G Pin Pout (pairSrc w y) (fun e => p e + q e)) =
      pairEventSum G β J (pairSrc w y) (pairSrc x₀ w)
        (fun p q => F (restrictCur G Pin p) ∧ H (restrictCur G Pout p) ∧
          SwapWitness G Pin Pout (pairSrc w y) (fun e => p e + q e)) :=
  pairEventSum_annulusSwap_pair G hβ hJ Pin Pout x₀ w y F H _ fun _ h => h

/-- On the not-crossing event the summed current joins `x₀` to `w`. -/
example (Pin Pout : Sym2 V → Prop) (D Far : Finset V)
    (hPin : ∀ e, Pin e → ∃ v ∈ e, v ∈ D) (hPout : ∀ e, Pout e → ∃ v ∈ e, v ∈ Far)
    {x₀ w y : V} (hx₀ : x₀ ∈ D) (hy : y ∈ Far) {m₁ m₂ : ↥G.edgeFinset → ℕ}
    (h₁ : StatMech.Sharpness.sources G (ofEdgeFun G m₁) = pairSrc w y)
    (h₂ : StatMech.Sharpness.sources G (ofEdgeFun G m₂) = pairSrc x₀ w)
    (hH : ∀ a ∈ D, ∀ b ∈ Far, ¬ CurrentConnected G (ofEdgeFun G m₁) b a)
    (hF : ∀ a ∈ Far, ∀ b ∈ D, ¬ CurrentConnected G (ofEdgeFun G m₂) b a) :
    CurrentConnected G (ofEdgeFun G (fun e => m₁ e + m₂ e)) x₀ w := by
  refine connected_of_swapWitness G
    (swapWitness_of_not_crossing G Pin Pout D Far hPin hPout hx₀ hy h₁ h₂ hH hF) ?_
  rw [← ofEdgeFun_add, StatMech.Sharpness.sources_add G, h₁, h₂, symmDiff_comm (pairSrc w y),
    symmDiff_assoc, symmDiff_self, symmDiff_bot]

/-- The two-step bound at numbers. -/
example : |(1 : ℝ) / 2 - 1 * (1 / 2)| ≤ 0 + 0 :=
  two_step_mixing (p' := 1) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)

#print axioms pairEventSum
#print axioms pairEventSum_eq_copy
#print axioms pairEventSum_congr_on
#print axioms profileFlux_symmDiff_lt_of_zero
#print axioms profileFlux_compl_symmDiff_lt_of_full
#print axioms SwapWitness
#print axioms pairEventSum_annulusSwap
#print axioms pairEventSum_annulusSwap_pair
#print axioms pairEventSum_innerSwap
#print axioms aswap_ofEdgeFun_of_mem
#print axioms aswap_conn_symm
#print axioms aswap_conn_trans
#print axioms aswap_conn_of_mem_edge
#print axioms curCompOn
#print axioms curCompOff
#print axioms curCompOn_le
#print axioms incidentFlux_curCompOn
#print axioms sources_curCompOn
#print axioms sources_curCompOff
#print axioms swapWitness_of_not_crossing
#print axioms connected_of_swapWitness
#print axioms wInt_singleW_offCluster_le
#print axioms wInt_singleW_conn_mul_le
#print axioms aswap_even_card_pairSrc
#print axioms swapWitness_of_connected
#print axioms pairEventSum_switch_k2_eq
#print axioms pairEventSum_conn_two_le
#print axioms wInt_mul_sq_le
#print axioms abs_wInt_mul_sub_le_sqrt
#print axioms two_step_mixing

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCAnnulusSwapMixing
