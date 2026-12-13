/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCBufferTwoCrossings
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCBufferTwoCrossings`

* Handshake: sources have even size, clusters meet sources evenly.
* The source split `C_buf = C_in ⊔ C_ext` and the parity agreement on buffer clusters.
* Two disjoint crossings from buffer switching failure.
* The plug-in chain into P35-C8a and P35-C7a, run on the trivial value `ε ≡ 1`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCBufferTwoCrossings

open StatMech.Ising.Triviality StatMech.Ising.Criticality StatMech.Sharpness Filter
open scoped symmDiff

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

example (k : ↥G.edgeFinset → ℕ) : Even (StatMech.Sharpness.sources G (ofEdgeFun G k)).card :=
  even_card_sources G k

open Classical in
example (k : ↥G.edgeFinset → ℕ) (x : V) :
    Even ((StatMech.Sharpness.sources G (ofEdgeFun G k)).filter fun y =>
      CurrentConnected G (ofEdgeFun G k) x y).card :=
  even_card_sources_filter_conn G k x

example (Pin Pext : Sym2 V → Prop) [DecidablePred Pin] [DecidablePred Pext]
    (hdisj : ∀ e, ¬ (Pin e ∧ Pext e))
    (hvd : ∀ e₁ e₂ : Sym2 V, Pin e₁ → Pext e₂ → ∀ v ∈ e₁, v ∉ e₂) (m : ↥G.edgeFinset → ℕ)
    (hm : StatMech.Sharpness.sources G (ofEdgeFun G m) = ∅) :
    srcR G (fun e => ¬ Pin e ∧ ¬ Pext e) m = srcR G Pin m ∪ srcR G Pext m ∧
      Disjoint (srcR G Pin m) (srcR G Pext m) ∧ Even (srcR G Pext m).card :=
  ⟨(srcR_buf_eq_union G hdisj hvd m hm).1, (srcR_buf_eq_union G hdisj hvd m hm).2,
    even_card_srcR G Pext m⟩

open Classical in
example (Pin Pext : Sym2 V → Prop) [DecidablePred Pin] [DecidablePred Pext]
    (hdisj : ∀ e, ¬ (Pin e ∧ Pext e))
    (hvd : ∀ e₁ e₂ : Sym2 V, Pin e₁ → Pext e₂ → ∀ v ∈ e₁, v ∉ e₂) (m : ↥G.edgeFinset → ℕ)
    (hm : StatMech.Sharpness.sources G (ofEdgeFun G m) = ∅) (x : V) :
    Odd ((srcR G Pext m).filter fun y => bufConn G Pin Pext m x y).card ↔
      Odd ((srcR G Pin m).filter fun y => bufConn G Pin Pext m x y).card :=
  odd_ext_iff_odd_in G hdisj hvd m hm x

example (Pin Pext : Sym2 V → Prop) [DecidablePred Pin] [DecidablePred Pext]
    (hdisj : ∀ e, ¬ (Pin e ∧ Pext e))
    (hvd : ∀ e₁ e₂ : Sym2 V, Pin e₁ → Pext e₂ → ∀ v ∈ e₁, v ∉ e₂) (m : ↥G.edgeFinset → ℕ)
    (hm : StatMech.Sharpness.sources G (ofEdgeFun G m) = ∅)
    (hfail : ¬ SubSrcOn G (fun e => ¬ Pin e ∧ ¬ Pext e) (srcR G Pext m) m) :
    TwoDisjointBufferCrossings G Pin Pext m :=
  twoDisjointBufferCrossings_of_not_subSrcOn G hdisj hvd m hm hfail

/-- With no exterior edges, `C_ext = ∅` is always carried, so the failure hypothesis is never
met: the theorem is not vacuous in the wrong direction. -/
example (Pin : Sym2 V → Prop) [DecidablePred Pin] (m : ↥G.edgeFinset → ℕ) :
    SubSrcOn G (fun e => ¬ Pin e ∧ ¬ False) (srcR G (fun _ => False) m) m := by
  have : srcR G (fun _ => False) m = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨e, he, -⟩ := exists_edge_of_mem_srcR G hx
    exact he
  rw [this]
  exact subSrcOn_of_even_components G _ ∅ m (by simp)

/-- The plug-in chain, run on the trivial value `ε ≡ 1`. -/
example (T : ℕ → Finset ℕ) (ρ : ℕ → ℕ → ℕ) :
    InfVol4SingleCurrentBoxMixing T ρ ρ fun _ => 1 :=
  singleCurrentBoxMixing_of_twoCrossings (fun _ _ => le_rfl) (bufferTwoCrossings_one T ρ ρ)

example (T : ℕ → Finset ℕ) (ρin ρout : ℕ → ℕ → ℕ) (ε : ℕ → ℝ)
    (hρ : ∀ R j, ρin R j ≤ ρout R j) (h : InfVol4BufferTwoDisjointCrossings T ρin ρout ε) :
    InfVol4SingleCurrentBufferSwitch T ρin ρout ε :=
  bufferSwitch_of_twoCrossings hρ h

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCBufferTwoCrossings
