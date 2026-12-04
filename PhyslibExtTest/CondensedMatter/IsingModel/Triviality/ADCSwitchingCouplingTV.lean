/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCSwitchingCouplingTV
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCSwitchingCouplingTV`

* Part 1, subgraph switching coupling, at `B₁ = B₂` (the failure event is then empty-sourced).
* Part 2, the three-region joint bound, and its rectangle form.
* Part 3, the connectivity criterion: the empty source set is always reachable.
* The plug-in into P35-C7a's single-current Prop.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCSwitchingCouplingTV

open StatMech.Ising.Triviality StatMech.Ising.Criticality StatMech.Sharpness Filter
open scoped symmDiff

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
example {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    (Pin : Sym2 V → Prop) [DecidablePred Pin] (A B₁ B₂ : Finset V)
    (F : Set (↥G.edgeFinset → ℕ)) :
    |wInt (singleW G β J (A ∆ B₁)) (fun n => if restrictCur G Pin n ∈ F then 1 else 0) *
          wInt (singleW G β J (A ∆ B₂)) (fun _ => 1) -
        wInt (singleW G β J (A ∆ B₁)) (fun _ => 1) *
          wInt (singleW G β J (A ∆ B₂)) (fun n => if restrictCur G Pin n ∈ F then 1 else 0)| ≤
      wInt (pairW G β J (A ∆ B₁) (A ∆ B₂))
        (fun p => if SubSrcOn G (fun e => ¬ Pin e) (B₁ ∆ B₂) (pairSumE G p) then 0 else 1) :=
  switchingCoupling_TV G hβ hJ Pin A B₁ B₂ F

/-- With `B₁ = B₂` the target is `∅`, which every current carries (part 3 with no point of `C`
to check), so the right side of part 1 is `0`. -/
example (P : Sym2 V → Prop) [DecidablePred P] (m : ↥G.edgeFinset → ℕ) :
    SubSrcOn G P ∅ m :=
  subSrcOn_of_even_components G P ∅ m (by simp)

example (P : Sym2 V → Prop) [DecidablePred P] (C : Finset V) (m : ↥G.edgeFinset → ℕ)
    (hC : Even C.card)
    (h : ∀ x ∈ C, ∀ y ∈ C, CurrentConnected G (ofEdgeFun G (restrictCur G P m)) x y) :
    SubSrcOn G P C m :=
  subSrcOn_of_connected G P C m hC h

open Classical in
example {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    (Pin Pext : Sym2 V → Prop) [DecidablePred Pin] [DecidablePred Pext]
    (hdisj : ∀ e, ¬ (Pin e ∧ Pext e)) (A : Finset V) (F B : Set (↥G.edgeFinset → ℕ)) :
    |innerOuterDefect (singleW G β J A) (restrictCur G Pin) (restrictCur G Pext) F B| *
        wInt (singleW G β J A) (fun _ => 1) ≤
      wInt (pairW G β J A A) (fun p => if SubSrcOn G (fun e => ¬ Pin e ∧ ¬ Pext e)
          (StatMech.Sharpness.sources G (ofEdgeFun G (restrictCur G Pext (pairSumE G p))))
          (pairSumE G p) then 0 else 1) :=
  abs_innerOuterDefect_singleW_mul_le G hβ hJ Pin Pext hdisj A F B

/-- The plug-in, run on the trivial value: `ε ≡ 1` buffer switching gives `ε ≡ 1` single-current
box mixing. -/
example (T : ℕ → Finset ℕ) (ρ : ℕ → ℕ → ℕ) :
    InfVol4SingleCurrentBoxMixing T ρ ρ fun _ => 1 :=
  singleCurrentBoxMixing_of_bufferSwitch (fun _ _ => le_rfl) (bufferSwitch_one T ρ ρ)

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCSwitchingCouplingTV
