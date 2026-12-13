/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCSwitchingCouplingTV
public import Mathlib.Algebra.BigOperators.Ring.Nat

/-!
# Buffer switching failure gives two disjoint buffer crossings (P35-C9a)

A deterministic statement about one summed current `m = n₁ + n₂` on a finite graph, and its
plug-in to P35-C8a's buffer switching Prop.

Split the edges into inner `Pin`, exterior `Pext` (disjoint) and buffer (the rest). Write
`C_P = ∂(m|_P)` for the sources of the restriction of `m` to the edges `P`.

## 1. Sources split (proved)

* `even_card_sources`: every current has an even number of sources (handshake).
* `even_card_sources_filter_conn`: every cluster of a current meets its sources evenly.
* `srcR_buf_eq_symmDiff`: if `∂m = ∅`, then `C_buf = C_in ∆ C_ext`.
* With `Pin` and `Pext` *vertex*-disjoint (no vertex lies on both an inner and an exterior edge),
  `disjoint_srcR_in_ext` and `srcR_buf_eq_union`: `C_buf = C_in ⊔ C_ext`, a disjoint union.
* `odd_ext_iff_odd_in`: on every cluster `K` of `m|_buf`, `#(K ∩ C_ext)` and `#(K ∩ C_in)` have the
  same parity.

## 2. Two disjoint crossings (proved)

`twoCrossings_of_not_subSrcOn`: if `m|_buf ∉ ℱ_{C_ext}` (no sub-current of the buffer part has
sources `C_ext`), there are `a₁, a₂ ∈ C_in` and `b₁, b₂ ∈ C_ext` with `a₁ ↔ b₁` and `a₂ ↔ b₂` in
`m|_buf` and `a₁ ↮ a₂`: two different clusters of `m|_buf` cross the buffer.
Route: by `subSrcOn_of_even_components` (P35-C8a) some cluster `K₁` meets `C_ext` oddly; by the
parity agreement it meets `C_in` too. If no other cluster met `C_ext` oddly, the set
`C_ext \ K₁` would be the source set of a sub-current of `m|_buf` (P35-C8a again), so would have
even size; but `#C_ext` is even and `#(C_ext ∩ K₁)` is odd.
`TwoDisjointBufferCrossings` is the geometric form (endpoints on inner, resp. exterior, edges of
the graph); `twoDisjointBufferCrossings_of_not_subSrcOn` derives it.

## 3. Plug-in (proved)

`bufferSwitch_of_twoCrossings`: the new named Prop `InfVol4BufferTwoDisjointCrossings ε`
(the `Z^{xu} ⊗ Z^{xu}` weight of two disjoint buffer crossings is at most `ε (Z^{xu})²`)
implies P35-C8a's `InfVol4SingleCurrentBufferSwitch ε`, hence (with
`singleCurrentBoxMixing_of_twoCrossings`) P35-C7a's `InfVol4SingleCurrentBoxMixing ε`.

## Named Props

* `InfVol4BufferTwoDisjointCrossings` (`ε`; `ε ≡ 1` proved, `bufferTwoCrossings_one`).

## What stays open

`ε → 0` for two disjoint crossings of the buffer annulus by `n₁ + n₂` under
`P^{xu} ⊗ P^{xu}` at `β_c(4)`, uniformly in `n` and over the chosen blocks.

## References

- M. Aizenman and H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D
  Ising and φ⁴_4 models*, Ann. of Math. (2) 194 (2021), 163–235 (arXiv:1912.07973), §6.
-/

@[expose] public section

open Filter Finset
open scoped symmDiff

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Sharpness.FluxEdgeCopy
open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality

section Crossings

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ## A. Handshake facts -/

/-- **Handshake on copies.** A set of edge copies has an even number of odd-degree vertices. -/
theorem even_card_sources_copy (k : ↥G.edgeFinset → ℕ) (K : Finset (Copy G k)) :
    Even #(RandomCurrent.sources (endsM G k) K) := by
  classical
  have h2 : ∀ i : Copy G k, #(univ.filter fun x : V => x ∈ endsM G k i) = 2 := by
    intro i
    obtain ⟨⟨a, b⟩, hab⟩ := Quot.exists_rep (endsM G k i)
    have hab' : endsM G k i = s(a, b) := hab.symm
    have hne : a ≠ b := by
      intro h; subst h
      exact endsM_not_isDiag G k i (hab' ▸ Sym2.mk_isDiag_iff.2 rfl)
    have : (univ.filter fun x : V => x ∈ endsM G k i) = {a, b} := by
      ext x; simp [hab', Sym2.mem_iff]
    rw [this, card_pair hne]
  have hsum : ∑ x : V, RandomCurrent.degK (endsM G k) K x =
      ∑ i ∈ K, #(univ.filter fun x : V => x ∈ endsM G k i) := by
    unfold RandomCurrent.degK
    simp only [card_filter]
    exact Finset.sum_comm
  have heven : Even (∑ x : V, RandomCurrent.degK (endsM G k) K x) := by
    rw [hsum]
    exact Finset.even_sum _ fun i _ => by rw [h2]; exact even_two
  rw [Finset.even_sum_iff_even_card_odd] at heven
  unfold RandomCurrent.sources
  exact heven

/-- **Handshake.** Every current on `G` has an even number of sources. -/
theorem even_card_sources (k : ↥G.edgeFinset → ℕ) :
    Even (Sharpness.sources G (ofEdgeFun G k)).card := by
  have := even_card_sources_copy G k univ
  rwa [FluxEdgeCopy.sources_eq, profileFlux_univ] at this

open Classical in
/-- **Clusters carry evenly many sources.** Every cluster of a current on `G` meets its sources
in an even number of points. -/
theorem even_card_sources_filter_conn (k : ↥G.edgeFinset → ℕ) (x : V) :
    Even ((Sharpness.sources G (ofEdgeFun G k)).filter fun y =>
      CurrentConnected G (ofEdgeFun G k) x y).card := by
  have h := RandomCurrent.sum_deg_comp_even (endsM G k) univ
    (fun i _ => endsM_not_isDiag G k i) x
  rw [Finset.even_sum_iff_even_card_odd] at h
  convert h using 2
  ext y
  rw [mem_filter, mem_filter, RandomCurrent.mem_compOf, connK_univ_iff, ← profileFlux_univ G k,
    ← FluxEdgeCopy.sources_eq, RandomCurrent.mem_sources, profileFlux_univ]
  exact and_comm

/-! ## B. The sources of the three restrictions -/

/-- The source set `C_P = ∂(m|_P)` of the restriction of `m` to the edges `P`. -/
noncomputable abbrev srcR (P : Sym2 V → Prop) [DecidablePred P] (m : ↥G.edgeFinset → ℕ) :
    Finset V :=
  Sharpness.sources G (ofEdgeFun G (restrictCur G P m))

/-- `x ∈ C_P` lies on an edge of `G` in `P` carrying positive current. -/
theorem exists_edge_of_mem_srcR {P : Sym2 V → Prop} [DecidablePred P]
    {m : ↥G.edgeFinset → ℕ} {x : V} (hx : x ∈ srcR G P m) :
    ∃ e : ↥G.edgeFinset, P e.1 ∧ x ∈ e.1 ∧ 0 < m e := by
  rw [srcR, Sharpness.mem_sources] at hx
  have hne : Sharpness.incidentFlux G (ofEdgeFun G (restrictCur G P m)) x ≠ 0 := by
    rintro h; rw [h] at hx; exact Nat.not_odd_zero hx
  unfold Sharpness.incidentFlux at hne
  obtain ⟨e, he, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨heG, hxe⟩ := mem_filter.1 he
  refine ⟨⟨e, heG⟩, ?_⟩
  unfold ofEdgeFun at hne'
  rw [dite_eq_left heG] at hne'
  unfold restrictCur at hne'
  split_ifs at hne' with hP
  · exact ⟨hP, hxe, Nat.pos_of_ne_zero hne'⟩
  · exact absurd rfl hne'

/-- **Sources of the buffer.** If `∂m = ∅` and the inner and exterior edges are disjoint, the
buffer part of `m` has sources `C_buf = C_in ∆ C_ext`. -/
theorem srcR_buf_eq_symmDiff (Pin Pext : Sym2 V → Prop) [DecidablePred Pin] [DecidablePred Pext]
    (hdisj : ∀ e, ¬ (Pin e ∧ Pext e)) (m : ↥G.edgeFinset → ℕ)
    (hm : Sharpness.sources G (ofEdgeFun G m) = ∅) :
    srcR G (fun e => ¬ Pin e ∧ ¬ Pext e) m = srcR G Pin m ∆ srcR G Pext m := by
  classical
  have hX : ∀ (P : Sym2 V → Prop) [DecidablePred P],
      srcR G P m = RandomCurrent.sources (endsM G m) (univ.filter fun i : Copy G m => P i.1.1) :=
    fun P _ => by rw [FluxEdgeCopy.sources_eq, profileFlux_filter]
  have hU : RandomCurrent.sources (endsM G m) (univ : Finset (Copy G m)) = ∅ := by
    rw [FluxEdgeCopy.sources_eq, profileFlux_univ, hm]
  have hset : (univ.filter fun i : Copy G m => ¬ Pin i.1.1 ∧ ¬ Pext i.1.1) =
      univ ∆ ((univ.filter fun i : Copy G m => Pin i.1.1) ∆
        (univ.filter fun i : Copy G m => Pext i.1.1)) := by
    ext i
    have := hdisj i.1.1
    simp only [mem_filter, mem_univ, true_and, mem_symmDiff]
    tauto
  rw [hX, hX, hX, hset, RandomCurrent.sources_symmDiff, RandomCurrent.sources_symmDiff, hU]
  exact bot_symmDiff _

/-- **Vertex-disjointness gives disjoint source sets.** -/
theorem disjoint_srcR_in_ext {Pin Pext : Sym2 V → Prop} [DecidablePred Pin]
    [DecidablePred Pext] (hvd : ∀ e₁ e₂ : Sym2 V, Pin e₁ → Pext e₂ → ∀ v ∈ e₁, v ∉ e₂)
    (m : ↥G.edgeFinset → ℕ) : Disjoint (srcR G Pin m) (srcR G Pext m) := by
  rw [Finset.disjoint_left]
  intro x hin hext
  obtain ⟨e₁, h₁, hx₁, -⟩ := exists_edge_of_mem_srcR G hin
  obtain ⟨e₂, h₂, hx₂, -⟩ := exists_edge_of_mem_srcR G hext
  exact hvd _ _ h₁ h₂ x hx₁ hx₂

/-- **Disjoint union.** With `∂m = ∅` and vertex-disjoint inner and exterior edges,
`C_buf = C_in ⊔ C_ext`. -/
theorem srcR_buf_eq_union {Pin Pext : Sym2 V → Prop} [DecidablePred Pin] [DecidablePred Pext]
    (hdisj : ∀ e, ¬ (Pin e ∧ Pext e))
    (hvd : ∀ e₁ e₂ : Sym2 V, Pin e₁ → Pext e₂ → ∀ v ∈ e₁, v ∉ e₂) (m : ↥G.edgeFinset → ℕ)
    (hm : Sharpness.sources G (ofEdgeFun G m) = ∅) :
    srcR G (fun e => ¬ Pin e ∧ ¬ Pext e) m = srcR G Pin m ∪ srcR G Pext m ∧
      Disjoint (srcR G Pin m) (srcR G Pext m) := by
  have hd := disjoint_srcR_in_ext G hvd m
  refine ⟨?_, hd⟩
  rw [srcR_buf_eq_symmDiff G Pin Pext hdisj m hm, hd.symmDiff_eq_sup]

/-- `#C_ext` is even. -/
theorem even_card_srcR (P : Sym2 V → Prop) [DecidablePred P] (m : ↥G.edgeFinset → ℕ) :
    Even (srcR G P m).card :=
  even_card_sources G _

/-- Connectivity in the buffer part of `m`. -/
abbrev bufConn (Pin Pext : Sym2 V → Prop) [DecidablePred Pin] [DecidablePred Pext]
    (m : ↥G.edgeFinset → ℕ) (x y : V) : Prop :=
  CurrentConnected G (ofEdgeFun G (restrictCur G (fun e => ¬ Pin e ∧ ¬ Pext e) m)) x y

open Classical in
/-- **Parity agreement on buffer clusters.** For every cluster `K` of `m|_buf`,
`#(K ∩ C_ext)` is odd iff `#(K ∩ C_in)` is odd. -/
theorem odd_ext_iff_odd_in {Pin Pext : Sym2 V → Prop} [DecidablePred Pin] [DecidablePred Pext]
    (hdisj : ∀ e, ¬ (Pin e ∧ Pext e))
    (hvd : ∀ e₁ e₂ : Sym2 V, Pin e₁ → Pext e₂ → ∀ v ∈ e₁, v ∉ e₂) (m : ↥G.edgeFinset → ℕ)
    (hm : Sharpness.sources G (ofEdgeFun G m) = ∅) (x : V) :
    Odd ((srcR G Pext m).filter fun y => bufConn G Pin Pext m x y).card ↔
      Odd ((srcR G Pin m).filter fun y => bufConn G Pin Pext m x y).card := by
  obtain ⟨hU, hd⟩ := srcR_buf_eq_union G hdisj hvd m hm
  have h := even_card_sources_filter_conn G (restrictCur G (fun e => ¬ Pin e ∧ ¬ Pext e) m) x
  change Even ((srcR G (fun e => ¬ Pin e ∧ ¬ Pext e) m).filter
    fun y => bufConn G Pin Pext m x y).card at h
  rw [hU, filter_union, card_union_of_disjoint (disjoint_filter_filter hd), Nat.even_add] at h
  rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd, h]

/-! ## C. Two disjoint crossings -/

open Classical in
/-- **Buffer switching failure gives two disjoint crossings (P35-C9a).** If `∂m = ∅`, the inner
and exterior edges are vertex-disjoint, and the buffer part of `m` carries no sub-current with
sources `C_ext`, then two different clusters of `m|_buf` join `C_in` to `C_ext`. -/
theorem twoCrossings_of_not_subSrcOn {Pin Pext : Sym2 V → Prop} [DecidablePred Pin]
    [DecidablePred Pext] (hdisj : ∀ e, ¬ (Pin e ∧ Pext e))
    (hvd : ∀ e₁ e₂ : Sym2 V, Pin e₁ → Pext e₂ → ∀ v ∈ e₁, v ∉ e₂) (m : ↥G.edgeFinset → ℕ)
    (hm : Sharpness.sources G (ofEdgeFun G m) = ∅)
    (hfail : ¬ SubSrcOn G (fun e => ¬ Pin e ∧ ¬ Pext e) (srcR G Pext m) m) :
    ∃ a₁ a₂ b₁ b₂ : V, a₁ ∈ srcR G Pin m ∧ a₂ ∈ srcR G Pin m ∧ b₁ ∈ srcR G Pext m ∧
      b₂ ∈ srcR G Pext m ∧ bufConn G Pin Pext m a₁ b₁ ∧ bufConn G Pin Pext m a₂ b₂ ∧
      ¬ bufConn G Pin Pext m a₁ a₂ := by
  set Cin := srcR G Pin m
  set Cext := srcR G Pext m
  set conn := bufConn G Pin Pext m
  -- a cluster meeting `C_ext` oddly also meets `C_in`
  have hcross : ∀ b, Odd (Cext.filter fun y => conn b y).card → ∃ a ∈ Cin, conn b a := by
    intro b hb
    have := (odd_ext_iff_odd_in G hdisj hvd m hm b).1 hb
    obtain ⟨a, ha⟩ := card_pos.1 this.pos
    exact ⟨a, (mem_filter.1 ha).1, (mem_filter.1 ha).2⟩
  -- the first odd cluster
  have h1 : ∃ b ∈ Cext, Odd (Cext.filter fun y => conn b y).card := by
    by_contra hno
    push Not at hno
    exact hfail (subSrcOn_of_even_components G _ Cext m fun x hx => hno x hx)
  obtain ⟨b₁, hb₁, hodd₁⟩ := h1
  obtain ⟨a₁, ha₁, hab₁⟩ := hcross b₁ hodd₁
  -- a second odd cluster, away from the first
  set C' := Cext.filter fun y => ¬ conn b₁ y with hC'
  have h2 : ∃ b ∈ C', Odd (Cext.filter fun y => conn b y).card := by
    by_contra hno
    push Not at hno
    have hsub : SubSrcOn G (fun e => ¬ Pin e ∧ ¬ Pext e) C' m := by
      refine subSrcOn_of_even_components G _ C' m fun x hx => ?_
      have hx' := hx
      rw [hC', mem_filter] at hx'
      have heq : (C'.filter fun y => conn x y) = Cext.filter fun y => conn x y := by
        ext y
        simp only [hC', mem_filter]
        constructor
        · exact fun h => ⟨h.1.1, h.2⟩
        · rintro ⟨hy, hxy⟩
          exact ⟨⟨hy, fun hb => hx'.2
            (SimpleGraph.Reachable.trans hb (SimpleGraph.Reachable.symm hxy))⟩, hxy⟩
      change Even (C'.filter fun y => conn x y).card
      rw [heq]
      exact hno x hx
    obtain ⟨k, -, hk⟩ := hsub
    have hC'even : Even C'.card := hk ▸ even_card_sources G k
    have hsplit := card_filter_add_card_filter_not (s := Cext) fun y => conn b₁ y
    have hCe : Even Cext.card := even_card_srcR G Pext m
    rw [← hsplit, Nat.even_add] at hCe
    exact (Nat.not_even_iff_odd.2 hodd₁) (hCe.2 hC'even)
  obtain ⟨b₂, hb₂, hodd₂⟩ := h2
  obtain ⟨a₂, ha₂, hab₂⟩ := hcross b₂ hodd₂
  obtain ⟨hb₂e, hnb⟩ := mem_filter.1 hb₂
  refine ⟨a₁, a₂, b₁, b₂, ha₁, ha₂, hb₁, hb₂e, hab₁.symm, hab₂.symm, fun h12 => hnb ?_⟩
  exact SimpleGraph.Reachable.trans (SimpleGraph.Reachable.trans hab₁ h12)
    (SimpleGraph.Reachable.symm hab₂)

/-- `v` is an endpoint of an edge of `G` in `P` (`v ∈ V(P)`). -/
def OnEdges (P : Sym2 V → Prop) (v : V) : Prop :=
  ∃ e ∈ G.edgeFinset, P e ∧ v ∈ e

/-- **Two disjoint buffer crossings.** Two clusters of `m|_buf`, not connected to each other in
`m|_buf`, each joining a vertex on an inner edge to a vertex on an exterior edge. -/
def TwoDisjointBufferCrossings (Pin Pext : Sym2 V → Prop) [DecidablePred Pin]
    [DecidablePred Pext] (m : ↥G.edgeFinset → ℕ) : Prop :=
  ∃ a₁ a₂ b₁ b₂ : V, OnEdges G Pin a₁ ∧ OnEdges G Pin a₂ ∧ OnEdges G Pext b₁ ∧
    OnEdges G Pext b₂ ∧ bufConn G Pin Pext m a₁ b₁ ∧ bufConn G Pin Pext m a₂ b₂ ∧
    ¬ bufConn G Pin Pext m a₁ a₂

/-- **Geometric form.** Buffer switching failure implies two disjoint buffer crossings. -/
theorem twoDisjointBufferCrossings_of_not_subSrcOn {Pin Pext : Sym2 V → Prop}
    [DecidablePred Pin] [DecidablePred Pext] (hdisj : ∀ e, ¬ (Pin e ∧ Pext e))
    (hvd : ∀ e₁ e₂ : Sym2 V, Pin e₁ → Pext e₂ → ∀ v ∈ e₁, v ∉ e₂) (m : ↥G.edgeFinset → ℕ)
    (hm : Sharpness.sources G (ofEdgeFun G m) = ∅)
    (hfail : ¬ SubSrcOn G (fun e => ¬ Pin e ∧ ¬ Pext e) (srcR G Pext m) m) :
    TwoDisjointBufferCrossings G Pin Pext m := by
  obtain ⟨a₁, a₂, b₁, b₂, ha₁, ha₂, hb₁, hb₂, h₁, h₂, h₁₂⟩ :=
    twoCrossings_of_not_subSrcOn G hdisj hvd m hm hfail
  have on : ∀ {P : Sym2 V → Prop} [DecidablePred P] {v : V}, v ∈ srcR G P m → OnEdges G P v :=
    fun hv => by
      obtain ⟨e, hP, hve, -⟩ := exists_edge_of_mem_srcR G hv
      exact ⟨e.1, e.2, hP, hve⟩
  exact ⟨a₁, a₂, b₁, b₂, on ha₁, on ha₂, on hb₁, on hb₂, h₁, h₂, h₁₂⟩

/-! ## D. Summed currents of a pair -/

lemma ofEdgeFun_pairSumE (p : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) :
    ofEdgeFun G (pairSumE G p) = fun e => ofEdgeFun G p.1 e + ofEdgeFun G p.2 e := by
  funext e
  unfold ofEdgeFun pairSumE
  split_ifs <;> simp

/-- On the support of `Z^{A,A}`, the summed current has no sources. -/
lemma sources_pairSumE_of_pairW_ne_zero {β : ℝ} {J : Sym2 V → ℝ} {A : Finset V}
    {p : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)} (hp : pairW G β J A A p ≠ 0) :
    Sharpness.sources G (ofEdgeFun G (pairSumE G p)) = ∅ := by
  unfold pairW at hp
  have h₁ : Sharpness.sources G (ofEdgeFun G p.1) = A := by
    by_contra h; simp [h] at hp
  have h₂ : Sharpness.sources G (ofEdgeFun G p.2) = A := by
    by_contra h; simp [h] at hp
  rw [ofEdgeFun_pairSumE, Sharpness.sources_add, h₁, h₂, symmDiff_self, bot_eq_empty]

/-- Monotonicity of `wInt` from a pointwise bound on the support of the weight. -/
lemma wInt_mono_of_ne_zero {Ω : Type*} {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) {f g : Ω → ℝ}
    (hf : Summable fun ω => w ω * f ω) (hg : Summable fun ω => w ω * g ω)
    (h : ∀ ω, w ω ≠ 0 → f ω ≤ g ω) : wInt w f ≤ wInt w g := by
  refine Summable.tsum_le_tsum (fun ω => ?_) hf hg
  by_cases hω : w ω = 0
  · simp [hω]
  · exact mul_le_mul_of_nonneg_left (h ω hω) (hw0 ω)

open Classical in
/-- **Pair form.** Under `Z^{A,A}`, the buffer switching failure weight is at most the weight
of two disjoint buffer crossings of `n₁ + n₂`. -/
theorem bufferFail_le_twoCrossings {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (Pin Pext : Sym2 V → Prop) [DecidablePred Pin]
    [DecidablePred Pext] (hdisj : ∀ e, ¬ (Pin e ∧ Pext e))
    (hvd : ∀ e₁ e₂ : Sym2 V, Pin e₁ → Pext e₂ → ∀ v ∈ e₁, v ∉ e₂) (A : Finset V) :
    wInt (pairW G β J A A) (fun p => if SubSrcOn G (fun e => ¬ Pin e ∧ ¬ Pext e)
        (Sharpness.sources G (ofEdgeFun G (restrictCur G Pext (pairSumE G p))))
        (pairSumE G p) then 0 else 1) ≤
      wInt (pairW G β J A A) (fun p =>
        if TwoDisjointBufferCrossings G Pin Pext (pairSumE G p) then 1 else 0) := by
  have hw0 := pairW_nonneg G hβ hJ A A
  have hws := summable_pairW G β J A A
  refine wInt_mono_of_ne_zero hw0
    (summable_mul_of_abs_le hws hw0 (C := 1) fun p => by split_ifs <;> simp)
    (summable_mul_of_abs_le hws hw0 (C := 1) fun p => by split_ifs <;> simp) fun p hp => ?_
  by_cases hs : SubSrcOn G (fun e => ¬ Pin e ∧ ¬ Pext e)
      (Sharpness.sources G (ofEdgeFun G (restrictCur G Pext (pairSumE G p)))) (pairSumE G p)
  · simp only [hs, ↓reduceIte]; split_ifs <;> norm_num
  · have hc := twoDisjointBufferCrossings_of_not_subSrcOn G hdisj hvd _
      (sources_pairSumE_of_pairW_ne_zero G hp) hs
    simp only [hs, hc, ↓reduceIte, le_refl]

end Crossings

/-! ## E. Plug-in for P35-C8a: buffer switching from two disjoint crossings -/

open Classical in
/-- **Named Prop (P35-C9a-T): two disjoint buffer crossings.** Eventually in `R` and `n`, for
every chosen block `j`, every `u` and every source `x` with `|x - u|_∞ ≥ ρout R j`, the weight
under `Z^{xu} ⊗ Z^{xu}` of two disjoint crossings of the buffer `B(u, ρout) \ B(u, ρin)` by
`n₁ + n₂` is at most `ε R (Z^{xu})²`. `ε ≡ 1` is proved (`bufferTwoCrossings_one`). -/
def InfVol4BufferTwoDisjointCrossings (T : ℕ → Finset ℕ) (ρin ρout : ℕ → ℕ → ℕ) (ε : ℕ → ℝ) :
    Prop :=
  ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop, ∀ j ∈ T R, ∀ u x : {v // v ∈ boxFinset 4 n},
    ρout R j ≤ supDist u.1 x.1 →
      wInt (pairW (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (pairSrc x u) (pairSrc x u))
        (fun p => if TwoDisjointBufferCrossings (graphS 4 (boxFinset 4 n))
            (ivInnerEdge n u (ρin R j)) (ivOuterEdge n u (ρout R j))
            (pairSumE (graphS 4 (boxFinset 4 n)) p) then 1 else 0) ≤
        ε R * wInt (ivSingleW n x u) (fun _ => 1) ^ 2

/-- Inner edges of `B(u, r)` and exterior edges of `B(u, s)` share no vertex when `r ≤ s`. -/
lemma ivInner_ivOuter_vertexDisjoint {n : ℕ} (u : {v // v ∈ boxFinset 4 n}) {r s : ℕ}
    (hrs : r ≤ s) (e₁ e₂ : Sym2 {v // v ∈ boxFinset 4 n}) (h₁ : ivInnerEdge n u r e₁)
    (h₂ : ivOuterEdge n u s e₂) : ∀ v ∈ e₁, v ∉ e₂ := by
  intro v hv₁ hv₂
  have := h₁ v hv₁
  have := h₂ v hv₂
  omega

/-- **Reduction (P35-C9a → P35-C8a).** Two disjoint buffer crossings with `ε` give
`InfVol4SingleCurrentBufferSwitch` with the same `ε`. -/
theorem bufferSwitch_of_twoCrossings {T : ℕ → Finset ℕ} {ρin ρout : ℕ → ℕ → ℕ}
    {ε : ℕ → ℝ} (hρ : ∀ R j, ρin R j ≤ ρout R j)
    (h : InfVol4BufferTwoDisjointCrossings T ρin ρout ε) :
    InfVol4SingleCurrentBufferSwitch T ρin ρout ε := by
  classical
  filter_upwards [h] with R hR
  filter_upwards [hR] with n hn j hj u x hux
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  exact (bufferFail_le_twoCrossings G betaC_four_pos.le hJ (ivInnerEdge n u (ρin R j))
    (ivOuterEdge n u (ρout R j)) (ivInner_ivOuter_disjoint u (hρ R j))
    (ivInner_ivOuter_vertexDisjoint u (hρ R j)) (pairSrc x u)).trans (hn j hj u x hux)

/-- **Reduction (P35-C9a → P35-C7a).** Two disjoint buffer crossings with `ε` give #125's
`InfVol4SingleCurrentBoxMixing` with the same `ε`. -/
theorem singleCurrentBoxMixing_of_twoCrossings {T : ℕ → Finset ℕ} {ρin ρout : ℕ → ℕ → ℕ}
    {ε : ℕ → ℝ} (hρ : ∀ R j, ρin R j ≤ ρout R j)
    (h : InfVol4BufferTwoDisjointCrossings T ρin ρout ε) :
    InfVol4SingleCurrentBoxMixing T ρin ρout ε :=
  singleCurrentBoxMixing_of_bufferSwitch hρ (bufferSwitch_of_twoCrossings hρ h)

/-- **Sanity:** two disjoint crossings holds with `ε ≡ 1`; its content is `ε → 0`. -/
theorem bufferTwoCrossings_one (T : ℕ → Finset ℕ) (ρin ρout : ℕ → ℕ → ℕ) :
    InfVol4BufferTwoDisjointCrossings T ρin ρout fun _ => 1 := by
  classical
  refine Eventually.of_forall fun R => Eventually.of_forall fun n j _ u x _ => ?_
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  have hβ := betaC_four_pos.le
  have hs := summable_singleW G (Ising.betaC 4) (unitEdgeCoupling G) (pairSrc x u)
  have h0 := singleW_nonneg G hβ hJ (pairSrc x u)
  rw [one_mul, sq, ← wInt_one_prodW hs hs h0 h0, ← pairW_eq_prodW]
  refine wInt_mono (pairW_nonneg G hβ hJ _ _)
    (summable_mul_of_abs_le (summable_pairW G _ _ _ _) (pairW_nonneg G hβ hJ _ _) (C := 1)
      fun p => by split_ifs <;> simp)
    (summable_mul_of_abs_le (summable_pairW G _ _ _ _) (pairW_nonneg G hβ hJ _ _) (C := 1)
      fun _ => by simp) fun p => by split_ifs <;> norm_num

end Triviality
end Ising
end StatMech
