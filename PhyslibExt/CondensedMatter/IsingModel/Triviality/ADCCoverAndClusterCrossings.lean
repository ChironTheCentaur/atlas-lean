/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCSingleTwoCrossingsAndCover

/-!
# Pair cluster conditioning, cover failure and the direct merge failure (P35-C20b)

Base: #158 (`ADCSingleTwoCrossingsAndCover`). That file reduced `θ₁` (one current with two
crossings) to an in-cluster Prop by conditioning on `C_u(n)`, and left `θ₂` (the pair cover
failure) in its two-source form. Here the same conditioning is done for a current *pair* on
`C_u(n₁ + n₂)`, which settles the off-cluster part of `θ₂`, and a direct merge failure event is
introduced that replaces all three of #153's failure Props (`θ₁` twice and `θ₂`) by one.

## A. Conditioning a pair on `C_u(n₁ + n₂)` (any finite graph, 0 Props)

* `mem_of_mem_sources_in_of_le`, `sources_out_eq_empty`: when `C_u(k) = C` for some `k ≥ b`,
  the sources of the inner part lie in `C`, so the outer part is sourceless.
* `pairCluster_split_iff`: the pair cluster is read off the inner parts.
* `pairW_split_cluster`: `w_{A,B}(a + b) = w_{∅,∅}(a) w_{A,B}(b)` on `C_u = C` when the sources
  lie in the pair cluster.
* `wInt_pairW_cluster_le`: an event forcing an outer functional `F_C` with
  `Z^{∅,∅}_{out C}[F_C] ≤ γ Z^{∅,∅}_{out C}[1]` for each `C` has `Z^{A,B}[E] ≤ γ Z^{A,B}[1]`.

## B. The outer sourceless pair (0 Props)

* `wInt_curOnPair_eq_restrJ`: the outer pair weight is the full pair weight with couplings `restrJ`.
* `wInt_curOnPair_conn_le`:
  `Z^{∅,∅}_Q[∃ (a, b) ∈ S, a ↔ b in n₁ + n₂] ≤ (Σ_S ⟨σ_a σ_b⟩²) Z^{∅,∅}_Q[1]`
  via `dce_exists_le_sum`, `dce_empty_conn_ws` and Griffiths II (`twoPt_restrJ_le`).

## C. Deterministic splits

* `notCover_cluster_or_off`: `¬Cov ⇒ ClusterCoverFailure ∨ OffClusterBufferCrossing(n₁ + n₂)`.
* `InterExtraCrossing` := `BufCrossInter ∧ TwoDisjointBufferCrossings(n₁ + n₂)` (the direct
  merge failure). `merge_or_interExtra`: `BufCrossInter ⇒ ivSubMergeD ∨ InterExtraCrossing`.
  `interExtra_imp_pieces`: `InterExtraCrossing ⇒ 2C(n₁) ∨ 2C(n₂) ∨ ¬Cov`.
  `interExtra_cluster_or_off`: `InterExtra ⇒ InterClusterTwoCrossings ∨ OffCluster(n₁ + n₂)`.

## D-E. `θ₂`: the off-cluster part is proved

* `ivPairOffClusterCrossing_le` (box, `β_c(4)`, under `Box4IR C`): for `1 ≤ ρin`,
  `ρin + 1 < ρout`: `Z^{x₁u,x₂u}[OffCluster(n₁ + n₂)] ≤ offClusterK C ρin ρout · Z^{x₁u} Z^{x₂u}`.
* Named Prop `InfVol4ClusterCoverFailure2` (`θ₂'`). `pairCoverFailure2_of_cluster`: #153's
  `InfVol4PairCoverFailure2` with `θ₂ = θ₂' + κ`, `κ ≥ offClusterK`.

## F-G. The direct merge Prop

* `InfVol4InterExtraCrossing2` (`θ_D`) and the named in-cluster residual
  `InfVol4InterClusterTwoCrossings2` (`θ_D'`). `interExtra2_of_cluster`: `θ_D = θ_D' + κ`.
  `interExtra2_of_pieces`: `θ_D ≤ 2θ₁ + θ₂` from #153's `θ₁` and `θ₂` Props, so the new
  Prop is never stronger than the old ones.
* `pairCoverFailure2_of_cluster_pow4`, `interExtra2_of_cluster_pow4`: at `r_{i+1} = r_i⁴ + 1`,
  `r_i ≥ 2`, `κ = 746496 C² / r_i` with `C` from `box4IR_exists`, as in #158.

## H. Good exteriors and the headline

* `ivBallInterExtraSum2_eq` (exact): `Σ_a w(a) Z_a[InterExtra] = Z^{x₁u,x₂u}[InterExtra]`.
* `exists_goodExt_merge2`: `GoodExt := MixGood ∧ Z_a[InterExtra] ≤ τ Z_a` gives merge slack
  `ε₁ + τ` and bad weight `≤ (δ_mix + θ_D/τ) Z₁ Z₂` (Markov).
* `adc_4d_block_wick_two_branch_summed5_of_interCluster`: #152's block-summed two-branch theorem
  on `InfVol4BallInterMixing` and `InfVol4InterClusterTwoCrossings2` only; `InfVol4BallMergePieces`,
  `InfVol4SingleTwoCrossings` and `InfVol4PairCoverFailure2` are no longer inputs.

## Numerics (exact enumeration + Monte Carlo, `/mnt/project-files/p35c20b-*/num/`)

On 40 (graph, β, annulus) rows of small polar graphs: 0 violations of
`InterExtra ⇒ pieces`, `InterExtra ⇒ in ∨ off`, `¬Cov ⇒ in ∨ off`; planted drops of a disjunct
are caught (828, 604, 350 violations). `θ_D / (2θ₁ + θ₂)` ranges over `[0.0016, 0.60]`; the
in-cluster share of `θ_D` is `≥ 0.74`. In-cluster `θ'` is ≥ 95% even-parity crossing clusters, so
a parity argument on `[t, t⁴)` alone does not close `InfVol4ClusterTwoCrossings`.

## Not proved here

`InfVol4InterClusterTwoCrossings2` (`θ_D'`), `InfVol4ClusterCoverFailure2` (`θ₂'`),
`InfVol4ClusterTwoCrossings` (`θ'`) and `InfVol4BallInterMixing` stay named Props.
-/

@[expose] public section

open Filter Finset Topology
open scoped symmDiff

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Sharpness.FluxEdgeCopy
open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality

/-! ## A. Conditioning a current pair on the cluster of `u` in `n₁ + n₂` (any finite graph) -/

section PairCluster

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `ofEdgeFun` is monotone. -/
lemma ofEdgeFun_mono {b k : ↥G.edgeFinset → ℕ} (h : ∀ e, b e ≤ k e) (e : Sym2 V) :
    ofEdgeFun G b e ≤ ofEdgeFun G k e := by
  unfold ofEdgeFun
  split_ifs
  · exact h _
  · exact le_rfl

/-- `∂b ⊆ C` for `b` touching `C`, when some `k ≥ b` has `C_u(k) = C`. -/
lemma mem_of_mem_sources_in_of_le {C : Finset V} {u : V}
    (b : CurOn G (fun e => ¬ OutEdge C e)) {k : ↥G.edgeFinset → ℕ} (hk : ∀ e, b.1 e ≤ k e)
    (hb : curCluster G k u = C) {v : V} (hv : v ∈ Sharpness.sources G (ofEdgeFun G b.1)) :
    v ∈ C := by
  by_contra hvC
  rw [Sharpness.mem_sources] at hv
  have h0 : Sharpness.incidentFlux G (ofEdgeFun G b.1) v = 0 := by
    unfold Sharpness.incidentFlux
    refine Finset.sum_eq_zero fun e he => ?_
    obtain ⟨heG, hve⟩ := Finset.mem_filter.1 he
    by_cases hO : OutEdge C e
    · exact ofEdgeFun_in_eq_zero G b hO
    · by_contra hne
      have hpos : 1 ≤ ofEdgeFun G k e :=
        (Nat.one_le_iff_ne_zero.2 hne).trans (ofEdgeFun_mono G hk e)
      simp only [OutEdge, not_forall, not_not] at hO
      obtain ⟨w, hwe, hwC⟩ := hO
      have hvw : v ≠ w := fun h => hvC (h ▸ hwC)
      have he' : e = s(w, v) := by
        rw [Sym2.mem_iff_exists] at hwe
        obtain ⟨z, hz⟩ := hwe
        rw [hz] at hve ⊢
        rcases Sym2.mem_iff.1 hve with h | h
        · exact absurd h hvw
        · rw [h]
      rw [he'] at heG hpos
      have hadj : G.Adj w v := SimpleGraph.mem_edgeFinset.1 heG
      have hw : w ∈ curCluster G k u := by rw [hb]; exact hwC
      have : v ∈ curCluster G k u := (mem_curCluster G).2
        (SimpleGraph.Reachable.trans ((mem_curCluster G).1 hw)
          (SimpleGraph.Adj.reachable (G := currentSubgraph G _) ⟨hadj, hpos⟩))
      rw [hb] at this
      exact hvC this
  rw [h0] at hv
  exact Nat.not_odd_zero hv

/-- An outer current whose sources must sit in `C` has no sources. -/
lemma sources_out_eq_empty {C X : Finset V} {u : V} (a : CurOn G (OutEdge C))
    (b : CurOn G (fun e => ¬ OutEdge C e)) {k : ↥G.edgeFinset → ℕ} (hk : ∀ e, b.1 e ≤ k e)
    (hb : curCluster G k u = C) (hX : X ⊆ C)
    (hs : Sharpness.sources G (ofEdgeFun G b.1) = Sharpness.sources G (ofEdgeFun G a.1) ∆ X) :
    Sharpness.sources G (ofEdgeFun G a.1) = ∅ := by
  by_contra ha
  obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.2 ha
  have hvC : v ∉ C := fun h => not_mem_sources_out G a h hv
  have hvX : v ∉ X := fun h => hvC (hX h)
  have hvb : v ∈ Sharpness.sources G (ofEdgeFun G b.1) := by
    rw [hs, Finset.mem_symmDiff]
    exact Or.inl ⟨hv, hvX⟩
  exact hvC (mem_of_mem_sources_in_of_le G b hk hb hvb)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- The sum of two currents on the same edges. -/
def curOnAdd {Q : Sym2 V → Prop} (a b : CurOn G Q) : CurOn G Q :=
  ⟨fun e => a.1 e + b.1 e, fun e he => by simp [a.2 e he, b.2 e he]⟩

omit [DecidableEq V] in
/-- The summed current of a split pair is the split of the summed parts. -/
lemma pairSumE_pairSplit_symm (Q : Sym2 V → Prop) (a : CurOn G Q × CurOn G Q)
    (b : CurOn G (fun e => ¬ Q e) × CurOn G (fun e => ¬ Q e)) :
    pairSumE G ((pairSplit G Q).symm (a, b)) =
      (curSplit G Q).symm (curOnAdd G a.1 a.2, curOnAdd G b.1 b.2) := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  funext e
  change (a₁.1 e + b₁.1 e) + (a₂.1 e + b₂.1 e) = (a₁.1 e + a₂.1 e) + (b₁.1 e + b₂.1 e)
  omega

/-- **The pair cluster is read off the inner parts.** -/
lemma pairCluster_split_iff {C : Finset V} {u : V}
    (a : CurOn G (OutEdge C) × CurOn G (OutEdge C))
    (b : CurOn G (fun e => ¬ OutEdge C e) × CurOn G (fun e => ¬ OutEdge C e)) :
    curCluster G (pairSumE G ((pairSplit G (OutEdge C)).symm (a, b))) u = C ↔
      curCluster G (pairSumE G (b.1.1, b.2.1)) u = C := by
  rw [pairSumE_pairSplit_symm]
  exact curCluster_split_iff G (curOnAdd G a.1 a.2) (curOnAdd G b.1 b.2)

omit [DecidableEq V] in
/-- The split of a pair is the pair of splits. -/
lemma pairSplit_symm_eq (Q : Sym2 V → Prop) (a : CurOn G Q × CurOn G Q)
    (b : CurOn G (fun e => ¬ Q e) × CurOn G (fun e => ¬ Q e)) :
    (pairSplit G Q).symm (a, b) =
      ((curSplit G Q).symm (a.1, b.1), (curSplit G Q).symm (a.2, b.2)) :=
  rfl

/-- **Pair weight split along the cluster of `u` in `n₁ + n₂`.** If the sources `A, B` of every
`(A, B)`-pair lie in the cluster of `u` in the sum, and `C_u(b₁ + b₂) = C`, then
`w_{A,B}(a + b) = w_{∅,∅}(a) w_{A,B}(b)`. -/
lemma pairW_split_cluster (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V) {C : Finset V} {u : V}
    (a : CurOn G (OutEdge C) × CurOn G (OutEdge C))
    (b : CurOn G (fun e => ¬ OutEdge C e) × CurOn G (fun e => ¬ OutEdge C e))
    (hb : curCluster G (pairSumE G (b.1.1, b.2.1)) u = C)
    (hAB : ∀ p, Sharpness.sources G (ofEdgeFun G p.1) = A →
      Sharpness.sources G (ofEdgeFun G p.2) = B → A ∪ B ⊆ curCluster G (pairSumE G p) u) :
    pairW G β J A B ((pairSplit G (OutEdge C)).symm (a, b)) =
      pairW G β J ∅ ∅ (a.1.1, a.2.1) * pairW G β J A B (b.1.1, b.2.1) := by
  have hcl := (pairCluster_split_iff G a b).2 hb
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  rw [pairSplit_symm_apply] at hcl ⊢
  simp only [pairW_eq_prodW]
  unfold prodW
  dsimp only at hb hcl ⊢
  rw [singleW_add_of_disjoint G β J A _ _ (curOn_disjoint G a₁ b₁),
    singleW_add_of_disjoint G β J B _ _ (curOn_disjoint G a₂ b₂)]
  by_cases h0 : Sharpness.sources G (ofEdgeFun G a₁.1) = ∅ ∧
      Sharpness.sources G (ofEdgeFun G a₂.1) = ∅
  · obtain ⟨h1, h2⟩ := h0
    have e1 : singleW G β J ∅ a₁.1 = weight G β J (ofEdgeFun G a₁.1) := by
      unfold singleW; rw [ite_eq_left h1]
    have e2 : singleW G β J ∅ a₂.1 = weight G β J (ofEdgeFun G a₂.1) := by
      unfold singleW; rw [ite_eq_left h2]
    rw [e1, e2, h1, h2, show (∅ : Finset V) ∆ A = A by simp,
      show (∅ : Finset V) ∆ B = B by simp]
    ring
  · have hR : singleW G β J ∅ a₁.1 * singleW G β J ∅ a₂.1 = 0 := by
      unfold singleW
      by_cases h1 : Sharpness.sources G (ofEdgeFun G a₁.1) = ∅
      · rw [ite_eq_right fun h2 => h0 ⟨h1, h2⟩, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
    have hL : singleW G β J (Sharpness.sources G (ofEdgeFun G a₁.1) ∆ A) b₁.1 *
        singleW G β J (Sharpness.sources G (ofEdgeFun G a₂.1) ∆ B) b₂.1 = 0 := by
      by_cases hs : Sharpness.sources G (ofEdgeFun G b₁.1) =
            Sharpness.sources G (ofEdgeFun G a₁.1) ∆ A ∧
          Sharpness.sources G (ofEdgeFun G b₂.1) = Sharpness.sources G (ofEdgeFun G a₂.1) ∆ B
      · exfalso
        obtain ⟨hs1, hs2⟩ := hs
        have hsrc1 : Sharpness.sources G (ofEdgeFun G fun e => a₁.1 e + b₁.1 e) = A := by
          rw [sources_ofEdgeFun_add_symmDiff, hs1, symmDiff_symmDiff_cancel_left]
        have hsrc2 : Sharpness.sources G (ofEdgeFun G fun e => a₂.1 e + b₂.1 e) = B := by
          rw [sources_ofEdgeFun_add_symmDiff, hs2, symmDiff_symmDiff_cancel_left]
        have hABC : A ∪ B ⊆ C := by
          have := hAB (fun e => a₁.1 e + b₁.1 e, fun e => a₂.1 e + b₂.1 e) hsrc1 hsrc2
          rwa [hcl] at this
        have h1 := sources_out_eq_empty G a₁ b₁ (k := pairSumE G (b₁.1, b₂.1))
          (fun e => Nat.le_add_right _ _) hb (Finset.subset_union_left.trans hABC) hs1
        have h2 := sources_out_eq_empty G a₂ b₂ (k := pairSumE G (b₁.1, b₂.1))
          (fun e => Nat.le_add_left _ _) hb (Finset.subset_union_right.trans hABC) hs2
        exact h0 ⟨h1, h2⟩
      · unfold singleW
        by_cases hs1 : Sharpness.sources G (ofEdgeFun G b₁.1) =
            Sharpness.sources G (ofEdgeFun G a₁.1) ∆ A
        · rw [ite_eq_right fun hs2 => hs ⟨hs1, hs2⟩, mul_zero]
        · rw [ite_eq_right hs1, zero_mul]
    calc weight G β J (ofEdgeFun G a₁.1) *
          singleW G β J (Sharpness.sources G (ofEdgeFun G a₁.1) ∆ A) b₁.1 *
          (weight G β J (ofEdgeFun G a₂.1) *
            singleW G β J (Sharpness.sources G (ofEdgeFun G a₂.1) ∆ B) b₂.1)
        = weight G β J (ofEdgeFun G a₁.1) * weight G β J (ofEdgeFun G a₂.1) *
          (singleW G β J (Sharpness.sources G (ofEdgeFun G a₁.1) ∆ A) b₁.1 *
            singleW G β J (Sharpness.sources G (ofEdgeFun G a₂.1) ∆ B) b₂.1) := by ring
      _ = 0 := by rw [hL, mul_zero]
      _ = _ := by rw [hR, zero_mul]

/-- The outer pair weight `w_{∅,∅}` on `CurOn Q × CurOn Q` is summable. -/
lemma summable_outPairW (β : ℝ) (J : Sym2 V → ℝ) (Q : Sym2 V → Prop) (A B : Finset V) :
    Summable fun a : CurOn G Q × CurOn G Q => pairW G β J A B (a.1.1, a.2.1) := by
  have hi : Function.Injective fun a : CurOn G Q × CurOn G Q =>
      ((a.1.1, a.2.1) : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) := by
    intro a a' h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  exact (summable_pairW G β J A B).comp_injective hi

omit [DecidableEq V] in
/-- The outer part of each current of a split pair. -/
lemma restrictCur_pairSplit_out {C : Finset V} [DecidablePred (OutEdge C)]
    (a : CurOn G (OutEdge C) × CurOn G (OutEdge C))
    (b : CurOn G (fun e => ¬ OutEdge C e) × CurOn G (fun e => ¬ OutEdge C e)) :
    (restrictCur G (OutEdge C) ((pairSplit G (OutEdge C)).symm (a, b)).1,
      restrictCur G (OutEdge C) ((pairSplit G (OutEdge C)).symm (a, b)).2) = (a.1.1, a.2.1) := by
  rw [pairSplit_symm_eq]
  exact Prod.ext (restrictCur_curSplit_out G a.1 b.1) (restrictCur_curSplit_out G a.2 b.2)

open Classical in
/-- **Factorisation on a fixed pair cluster.** For a fixed `C` and any event `P` of the outer
pair: `Z^{A,B}[C_u(n₁+n₂) = C, P(n|_{out C})] = Z^{∅,∅}_{out C}[P] · Z^{A,B}_{in C}[C_u = C]`. -/
lemma wInt_pairW_cluster_eq {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A B : Finset V) (u : V)
    (hAB : ∀ p, Sharpness.sources G (ofEdgeFun G p.1) = A →
      Sharpness.sources G (ofEdgeFun G p.2) = B → A ∪ B ⊆ curCluster G (pairSumE G p) u)
    (C : Finset V) (P : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) → Prop) :
    wInt (pairW G β J A B) (fun m =>
        if curCluster G (pairSumE G m) u = C ∧
          P (restrictCur G (OutEdge C) m.1, restrictCur G (OutEdge C) m.2) then 1 else 0) =
      wInt (fun a : CurOn G (OutEdge C) × CurOn G (OutEdge C) => pairW G β J ∅ ∅ (a.1.1, a.2.1))
          (fun a => if P (a.1.1, a.2.1) then 1 else 0) *
        wInt (fun b : CurOn G (fun e => ¬ OutEdge C e) × CurOn G (fun e => ¬ OutEdge C e) =>
            pairW G β J A B (b.1.1, b.2.1))
          (fun b => if curCluster G (pairSumE G (b.1.1, b.2.1)) u = C then 1 else 0) := by
  rw [← wInt_prodW_mul (summable_outPairW G β J (OutEdge C) ∅ ∅)
    (summable_outPairW G β J (fun e => ¬ OutEdge C e) A B)
    (fun a => pairW_nonneg G hβ hJ ∅ ∅ _) (fun b => pairW_nonneg G hβ hJ A B _) (C := 1) (D := 1)
    (fun a => by split_ifs <;> norm_num) (fun b => by split_ifs <;> norm_num)]
  unfold wInt
  rw [← (pairSplit G (OutEdge C)).symm.tsum_eq]
  refine tsum_congr fun p => ?_
  obtain ⟨a, b⟩ := p
  unfold prodW
  dsimp only
  rw [restrictCur_pairSplit_out G a b]
  by_cases hb : curCluster G (pairSumE G (b.1.1, b.2.1)) u = C
  · rw [pairW_split_cluster G β J A B a b hb hAB, ite_eq_left hb]
    have hcl := (pairCluster_split_iff G a b).2 hb
    by_cases hP : P (a.1.1, a.2.1)
    · rw [ite_eq_left ⟨hcl, hP⟩, ite_eq_left hP]; ring
    · rw [ite_eq_right fun h => hP h.2, ite_eq_right hP]; ring
  · have hcl : ¬ curCluster G (pairSumE G ((pairSplit G (OutEdge C)).symm (a, b))) u = C :=
      fun h => hb ((pairCluster_split_iff G a b).1 h)
    rw [ite_eq_right fun h => hcl h.1, ite_eq_right hb]
    ring

open Classical in
/-- **Cluster conditioning for a current pair (0 Props, any finite graph).** If an event `E` of
the pair forces an outer event `F_C` of `(n₁, n₂)|_{out C}` with `C = C_u(n₁ + n₂)`, and on every
`C` the sourceless outer pair weight has `Z^{∅,∅}_{out C}[F_C] ≤ γ Z^{∅,∅}_{out C}[1]`, then
`Z^{A,B}[E] ≤ γ Z^{A,B}[1]`. -/
theorem wInt_pairW_cluster_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A B : Finset V) (u : V)
    (hAB : ∀ p, Sharpness.sources G (ofEdgeFun G p.1) = A →
      Sharpness.sources G (ofEdgeFun G p.2) = B → A ∪ B ⊆ curCluster G (pairSumE G p) u)
    (E : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) → Prop)
    (F : Finset V → (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) → Prop)
    (hEF : ∀ m, E m → F (curCluster G (pairSumE G m) u)
      (restrictCur G (OutEdge (curCluster G (pairSumE G m) u)) m.1,
        restrictCur G (OutEdge (curCluster G (pairSumE G m) u)) m.2))
    {γ : ℝ}
    (hF : ∀ C : Finset V,
      wInt (fun a : CurOn G (OutEdge C) × CurOn G (OutEdge C) => pairW G β J ∅ ∅ (a.1.1, a.2.1))
          (fun a => if F C (a.1.1, a.2.1) then 1 else 0) ≤
        γ * wInt (fun a : CurOn G (OutEdge C) × CurOn G (OutEdge C) =>
          pairW G β J ∅ ∅ (a.1.1, a.2.1)) (fun _ => 1)) :
    wInt (pairW G β J A B) (fun m => if E m then 1 else 0) ≤
      γ * wInt (pairW G β J A B) (fun _ => 1) := by
  set w := pairW G β J A B
  have hs := summable_pairW G β J A B
  have h0 := pairW_nonneg G hβ hJ A B
  have hsu : ∀ f : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) → ℝ, (∀ m, |f m| ≤ 1) →
      Summable fun m => w m * f m :=
    fun f hf => summable_mul_of_abs_le hs h0 hf
  set K : ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) → Finset V :=
    fun m => curCluster G (pairSumE G m) u
  set ρ : Finset V → ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) →
      ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) :=
    fun C m => (restrictCur G (OutEdge C) m.1, restrictCur G (OutEdge C) m.2)
  have hdec : ∀ (X : Finset V → (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) → Prop) m,
      (∑ C : Finset V, if K m = C ∧ X C (ρ C m) then (1 : ℝ) else 0) =
        if X (K m) (ρ (K m) m) then 1 else 0 := by
    intro X m
    rw [Finset.sum_eq_single (K m)]
    · simp
    · intro C _ hC
      rw [ite_eq_right fun h => hC h.1.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmono : wInt w (fun m => if E m then 1 else 0) ≤
      wInt w (fun m => if F (K m) (ρ (K m) m) then 1 else 0) := by
    unfold wInt
    refine Summable.tsum_le_tsum (fun m => mul_le_mul_of_nonneg_left ?_ (h0 m))
      (hsu _ fun m => by split_ifs <;> norm_num) (hsu _ fun m => by split_ifs <;> norm_num)
    dsimp only
    by_cases hE : E m
    · rw [ite_eq_left hE, ite_eq_left (hEF m hE)]
    · rw [ite_eq_right hE]; split_ifs <;> norm_num
  have hsplit : ∀ X : Finset V → (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) → Prop,
      wInt w (fun m => if X (K m) (ρ (K m) m) then 1 else 0) =
      ∑ C : Finset V, wInt w (fun m => if K m = C ∧ X C (ρ C m) then 1 else 0) := by
    intro X
    rw [← wInt_finset_sum _ _ fun C _ => hsu _ fun m => by split_ifs <;> norm_num]
    unfold wInt
    exact tsum_congr fun m => by dsimp only; rw [hdec X m]
  have htot : wInt w (fun _ => 1) = ∑ C : Finset V, wInt w (fun m =>
      if K m = C ∧ True then 1 else 0) := by
    rw [← wInt_finset_sum _ _ fun C _ => hsu _ fun m => by split_ifs <;> norm_num]
    unfold wInt
    refine tsum_congr fun m => ?_
    dsimp only
    simp
  refine hmono.trans ?_
  rw [hsplit, htot, Finset.mul_sum]
  refine Finset.sum_le_sum fun C _ => ?_
  have e1 := wInt_pairW_cluster_eq G hβ hJ A B u hAB C (F C)
  have e2 := wInt_pairW_cluster_eq G hβ hJ A B u hAB C (fun _ => True)
  simp only [and_true, ite_true] at e2 ⊢
  change wInt w (fun m => if K m = C ∧ F C (ρ C m) then 1 else 0) ≤
    γ * wInt w (fun m => if K m = C then 1 else 0)
  rw [e1, e2]
  have hW2 : 0 ≤ wInt (fun b : CurOn G (fun e => ¬ OutEdge C e) ×
      CurOn G (fun e => ¬ OutEdge C e) =>
      pairW G β J A B (b.1.1, b.2.1))
      (fun b => if curCluster G (pairSumE G (b.1.1, b.2.1)) u = C then 1 else 0) :=
    tsum_nonneg fun b => mul_nonneg (pairW_nonneg G hβ hJ A B _)
      (by dsimp only; split_ifs <;> norm_num)
  calc _ ≤ γ * wInt (fun a : CurOn G (OutEdge C) × CurOn G (OutEdge C) =>
          pairW G β J ∅ ∅ (a.1.1, a.2.1)) (fun _ => 1) *
        wInt (fun b : CurOn G (fun e => ¬ OutEdge C e) × CurOn G (fun e => ¬ OutEdge C e) =>
            pairW G β J A B (b.1.1, b.2.1))
          (fun b => if curCluster G (pairSumE G (b.1.1, b.2.1)) u = C then 1 else 0) :=
        mul_le_mul_of_nonneg_right (hF C) hW2
    _ = _ := by ring

end PairCluster

/-! ## B. The sourceless outer pair: restricted couplings and the double-current crossing bound -/

section OuterPair

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
/-- On `CurOn Q` the restricted couplings give the same single weight. -/
lemma singleW_restrJ_of_on (β : ℝ) (J : Sym2 V → ℝ) (Q : Sym2 V → Prop) (A : Finset V)
    {m : ↥G.edgeFinset → ℕ} (hm : ∀ e, ¬ Q e.1 → m e = 0) :
    singleW G β (restrJ Q J) A m = singleW G β J A m := by
  unfold singleW
  rw [weight_ofEdgeFun, weight_ofEdgeFun]
  congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  by_cases hQ : Q e.1
  · simp [restrJ, hQ]
  · simp [hm e hQ]

open Classical in
/-- Off `CurOn Q` the restricted couplings give weight `0`. -/
lemma singleW_restrJ_of_not_on (β : ℝ) (J : Sym2 V → ℝ) (Q : Sym2 V → Prop) (A : Finset V)
    {m : ↥G.edgeFinset → ℕ} (hm : ¬ ∀ e, ¬ Q e.1 → m e = 0) :
    singleW G β (restrJ Q J) A m = 0 := by
  simp only [not_forall] at hm
  obtain ⟨e, hQ, he⟩ := hm
  unfold singleW
  split_ifs
  · rw [weight_ofEdgeFun]
    refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
    simp [restrJ, hQ, zero_pow he]
  · rfl

open Classical in
/-- **The outer pair weight is the full pair weight with couplings `J 1_Q`.** -/
lemma wInt_curOnPair_eq_restrJ (β : ℝ) (J : Sym2 V → ℝ) (Q : Sym2 V → Prop) (A B : Finset V)
    (f : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) → ℝ) :
    wInt (fun a : CurOn G Q × CurOn G Q => pairW G β J A B (a.1.1, a.2.1))
        (fun a => f (a.1.1, a.2.1)) =
      wInt (pairW G β (restrJ Q J) A B) f := by
  set S : Set ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) :=
    {p | (∀ e, ¬ Q e.1 → p.1 e = 0) ∧ (∀ e, ¬ Q e.1 → p.2 e = 0)}
  have hsupp : Function.support (fun p => pairW G β (restrJ Q J) A B p * f p) ⊆ S := by
    intro p hp
    by_contra h
    apply hp
    simp only [S, Set.mem_ofPred_eq, not_and_or] at h
    rw [pairW_eq_prodW]
    unfold prodW
    dsimp only
    rcases h with h | h
    · rw [singleW_restrJ_of_not_on G β J Q A h, zero_mul, zero_mul]
    · rw [singleW_restrJ_of_not_on G β J Q B h, mul_zero, zero_mul]
  unfold wInt
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  let e : CurOn G Q × CurOn G Q ≃ S :=
    { toFun := fun a => ⟨(a.1.1, a.2.1), a.1.2, a.2.2⟩
      invFun := fun s => (⟨s.1.1, s.2.1⟩, ⟨s.1.2, s.2.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← e.tsum_eq]
  refine tsum_congr fun a => ?_
  change pairW G β J A B (a.1.1, a.2.1) * f (a.1.1, a.2.1) =
    pairW G β (restrJ Q J) A B (a.1.1, a.2.1) * f (a.1.1, a.2.1)
  rw [pairW_eq_prodW, pairW_eq_prodW]
  unfold prodW
  dsimp only
  rw [singleW_restrJ_of_on G β J Q A a.1.2, singleW_restrJ_of_on G β J Q B a.2.2]

open Classical in
/-- **The sourceless double current crossing bound on any `CurOn Q` (0 Props).** For `J ≥ 0` and
any pair family `S`: `Z^{∅,∅}_{CurOn Q}[∃ p ∈ S, p.1 ↔ p.2 in n₁ + n₂]
  ≤ (Σ_{p ∈ S} ⟨σ_{p.1} σ_{p.2}⟩_J²) Z^{∅,∅}_{CurOn Q}[1]`. -/
theorem wInt_curOnPair_conn_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (Q : Sym2 V → Prop) (S : Finset (V × V)) :
    wInt (fun a : CurOn G Q × CurOn G Q => pairW G β J ∅ ∅ (a.1.1, a.2.1))
        (fun a => if ∃ p ∈ S, CurrentConnected G (ofEdgeFun G (pairSumE G (a.1.1, a.2.1)))
          p.1 p.2 then 1 else 0) ≤
      (∑ p ∈ S, twoPt G β J p.1 p.2 ^ 2) *
        wInt (fun a : CurOn G Q × CurOn G Q => pairW G β J ∅ ∅ (a.1.1, a.2.1)) (fun _ => 1) := by
  set J' := restrJ Q J
  have hJ' : ∀ e ∈ G.edgeFinset, 0 ≤ J' e := fun e he => by
    unfold J' restrJ; split_ifs
    · exact hJ e he
    · exact le_rfl
  rw [wInt_curOnPair_eq_restrJ G β J Q ∅ ∅ (fun p => if ∃ q ∈ S, CurrentConnected G
      (ofEdgeFun G (pairSumE G p)) q.1 q.2 then 1 else 0),
    wInt_curOnPair_eq_restrJ G β J Q ∅ ∅ (fun _ => 1), wInt_pairW_one G hβ hJ' ∅ ∅]
  have hdce : wInt (pairW G β J' ∅ ∅) (fun p => if ∃ q ∈ S, CurrentConnected G
      (ofEdgeFun G (pairSumE G p)) q.1 q.2 then 1 else 0) =
      doubleCurrentEventSum G β J' ∅ ∅ (fun k => ∃ q ∈ S, CurrentConnected G k q.1 q.2) := by
    unfold wInt doubleCurrentEventSum pairW
    refine tsum_congr fun p => ?_
    simp only [ofEdgeFun_pairSumE]
  rw [hdce]
  have hZpos : 0 < currentSum G β J' ∅ := currentSum_empty_pos G β J'
  have key := (dce_exists_le_sum G hβ hJ' ∅ ∅ S
    (fun q k => CurrentConnected G k q.1 q.2)).trans (le_of_eq
      (Finset.sum_congr rfl fun q _ => dce_empty_conn_ws G β J' q.1 q.2))
  have hsum : ∑ p ∈ S, currentSum G β J' ∅ ^ 2 * twoPt G β J' p.1 p.2 ^ 2 ≤
      currentSum G β J' ∅ ^ 2 * ∑ p ∈ S, twoPt G β J p.1 p.2 ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h0 : 0 ≤ twoPt G β J' p.1 p.2 := twoPt_nonneg_of_ferro G hβ hJ' p.1 p.2
    exact pow_le_pow_left₀ h0 (twoPt_restrJ_le G hβ hJ Q p.1 p.2) 2
  calc _ ≤ _ := key.trans hsum
    _ = _ := by ring

end OuterPair

/-! ## C. Deterministic splits of the cover failure and of the direct merge failure -/

section Splits

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The sources `{x₁, u}` and `{x₂, u}` of a pair lie in the cluster of `u` in `n₁ + n₂`. -/
lemma pairSrc_union_subset_pairCluster {x₁ x₂ u : V}
    (p : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ))
    (h1 : Sharpness.sources G (ofEdgeFun G p.1) = pairSrc x₁ u)
    (h2 : Sharpness.sources G (ofEdgeFun G p.2) = pairSrc x₂ u) :
    pairSrc x₁ u ∪ pairSrc x₂ u ⊆ curCluster G (pairSumE G p) u := by
  have hmono : ∀ k : ↥G.edgeFinset → ℕ, (∀ e, ofEdgeFun G k e ≤ ofEdgeFun G (pairSumE G p) e) →
      curCluster G k u ⊆ curCluster G (pairSumE G p) u := fun k hk v hv => by
    rw [mem_curCluster] at hv ⊢
    exact currentConnected_mono G hk hv
  refine Finset.union_subset ((pairSrc_subset_curCluster G h1).trans (hmono _ fun e => ?_))
    ((pairSrc_subset_curCluster G h2).trans (hmono _ fun e => ?_))
  · simp only [ofEdgeFun_pairSumE]; omega
  · simp only [ofEdgeFun_pairSumE]; omega

open Classical in
omit [DecidableEq V] in
/-- Restriction commutes with the sum of a pair. -/
lemma restrictCur_pairSumE (P : Sym2 V → Prop) (m : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) :
    pairSumE G (restrictCur G P m.1, restrictCur G P m.2) = restrictCur G P (pairSumE G m) := by
  funext e
  simp only [pairSumE, restrictCur]
  split_ifs <;> simp

/-- **Residual of the cover failure (inside the pair cluster):** a buffer crossing cluster of
`n₁ + n₂` that starts in `C_u(n₁ + n₂)` and meets no crossing cluster of `n₁` or of `n₂`. -/
def ClusterCoverFailure (Pin Pext : Sym2 V → Prop) [DecidablePred Pin] [DecidablePred Pext]
    (u : V) (m₁ m₂ : ↥G.edgeFinset → ℕ) : Prop :=
  ∃ a b : V, OnEdges G Pin a ∧ OnEdges G Pext b ∧ bufConn G Pin Pext (pairSumE G (m₁, m₂)) a b ∧
    (∀ v, BufCrossVert G Pin Pext m₁ v ∨ BufCrossVert G Pin Pext m₂ v →
      ¬ bufConn G Pin Pext (pairSumE G (m₁, m₂)) a v) ∧
    CurrentConnected G (ofEdgeFun G (pairSumE G (m₁, m₂))) u a

/-- **Deterministic split of the cover failure:** the uncovered crossing cluster of `n₁ + n₂`
starts in the cluster of `u` in `n₁ + n₂`, or it is an off-cluster crossing of the sum. -/
theorem notCover_cluster_or_off {Pin Pext : Sym2 V → Prop} [DecidablePred Pin]
    [DecidablePred Pext] (u : V) {m₁ m₂ : ↥G.edgeFinset → ℕ}
    (h : ¬ BufCrossCover G Pin Pext m₁ m₂) :
    ClusterCoverFailure G Pin Pext u m₁ m₂ ∨
      OffClusterBufferCrossing G Pin Pext u (pairSumE G (m₁, m₂)) := by
  unfold BufCrossCover at h
  simp only [not_forall, not_exists, not_and] at h
  obtain ⟨a, b, ha, hb, hab, hno⟩ := h
  by_cases hc : CurrentConnected G (ofEdgeFun G (pairSumE G (m₁, m₂))) u a
  · exact Or.inl ⟨a, b, ha, hb, hab, fun v hv => hno v hv, hc⟩
  · exact Or.inr ⟨a, b, ha, hb, hab, hc⟩

/-- **Direct merge failure:** a crossing cluster of `n₁` meets one of `n₂`, and still `n₁ + n₂`
has two disjoint buffer crossings. On the intersection event it is exactly the failure of #142's
merge event. -/
def InterExtraCrossing (Pin Pext : Sym2 V → Prop) [DecidablePred Pin] [DecidablePred Pext]
    (m₁ m₂ : ↥G.edgeFinset → ℕ) : Prop :=
  BufCrossInter G Pin Pext m₁ m₂ ∧ TwoDisjointBufferCrossings G Pin Pext (pairSumE G (m₁, m₂))

/-- **Residual of the direct merge failure (inside the pair cluster).** -/
def InterClusterTwoCrossings (Pin Pext : Sym2 V → Prop) [DecidablePred Pin] [DecidablePred Pext]
    (u : V) (m₁ m₂ : ↥G.edgeFinset → ℕ) : Prop :=
  BufCrossInter G Pin Pext m₁ m₂ ∧ ClusterTwoBufferCrossings G Pin Pext u (pairSumE G (m₁, m₂))

/-- **Deterministic split of the direct merge failure.** -/
theorem interExtra_cluster_or_off {Pin Pext : Sym2 V → Prop} [DecidablePred Pin]
    [DecidablePred Pext] (u : V) {m₁ m₂ : ↥G.edgeFinset → ℕ}
    (h : InterExtraCrossing G Pin Pext m₁ m₂) :
    InterClusterTwoCrossings G Pin Pext u m₁ m₂ ∨
      OffClusterBufferCrossing G Pin Pext u (pairSumE G (m₁, m₂)) := by
  rcases twoCross_cluster_or_off G u h.2 with h' | h'
  · exact Or.inl ⟨h.1, h'⟩
  · exact Or.inr h'

/-- **The direct merge failure lies under #153's three failure events** (`¬One₁`, `¬One₂`,
`¬Cov`): it is a sub-event of their union. -/
theorem interExtra_imp_pieces {Pin Pext : Sym2 V → Prop} [DecidablePred Pin]
    [DecidablePred Pext] {m₁ m₂ : ↥G.edgeFinset → ℕ} (h : InterExtraCrossing G Pin Pext m₁ m₂) :
    TwoDisjointBufferCrossings G Pin Pext m₁ ∨ TwoDisjointBufferCrossings G Pin Pext m₂ ∨
      ¬ BufCrossCover G Pin Pext m₁ m₂ := by
  by_contra hc
  simp only [not_or, not_not] at hc
  exact not_twoDisjointBufferCrossings_of_inter_cover G m₁ m₂ hc.1 hc.2.1 h.1 hc.2.2 h.2

/-- On the intersection event, the merge event or the direct merge failure holds. -/
theorem merge_or_interExtra {Pin Pext : Sym2 V → Prop} [DecidablePred Pin]
    [DecidablePred Pext] {m₁ m₂ : ↥G.edgeFinset → ℕ} (h : BufCrossInter G Pin Pext m₁ m₂) :
    ¬ TwoDisjointBufferCrossings G Pin Pext (pairSumE G (m₁, m₂)) ∨
      InterExtraCrossing G Pin Pext m₁ m₂ := by
  by_cases h2 : TwoDisjointBufferCrossings G Pin Pext (pairSumE G (m₁, m₂))
  · exact Or.inr ⟨h, h2⟩
  · exact Or.inl h2

/-- The intersection event only reads the two currents on the buffer. -/
lemma bufCrossInter_congr {Pin Pext : Sym2 V → Prop} [DecidablePred Pin] [DecidablePred Pext]
    {m₁ m₂ m₁' m₂' : ↥G.edgeFinset → ℕ}
    (h₁ : restrictCur G (fun e => ¬ Pin e ∧ ¬ Pext e) m₁ =
      restrictCur G (fun e => ¬ Pin e ∧ ¬ Pext e) m₁')
    (h₂ : restrictCur G (fun e => ¬ Pin e ∧ ¬ Pext e) m₂ =
      restrictCur G (fun e => ¬ Pin e ∧ ¬ Pext e) m₂') :
    BufCrossInter G Pin Pext m₁ m₂ ↔ BufCrossInter G Pin Pext m₁' m₂' := by
  unfold BufCrossInter BufCrossVert
  simp only [bufConn, h₁, h₂]

end Splits

/-! ## D. The off-cluster crossing of `n₁ + n₂` in the box (0 Props) -/

section BoxPair

open Classical in
/-- **The off-cluster crossing of the sum is a sourceless double-current crossing (P35-C20b,
0 Props).** For `1 ≤ ρin`, `ρin + 1 < ρout`, any `C` with the box infrared bound, every `n`,
`x₁`, `x₂`, `u`:
`Z^{x₁u,x₂u}[a buffer crossing of n₁ + n₂ starts off C_u(n₁ + n₂)]
  ≤ offClusterK C ρin ρout · Z^{x₁u}[1] Z^{x₂u}[1]`. -/
theorem ivPairOffClusterCrossing_le {C : ℝ} (hC : 0 ≤ C) (hIR : Box4IR C) (n : ℕ)
    (x₁ x₂ u : {v // v ∈ boxFinset 4 n}) {ρin ρout : ℕ} (h1 : 1 ≤ ρin) (h12 : ρin + 1 < ρout) :
    wInt (ivPairW2 n x₁ x₂ u) (fun p =>
        if OffClusterBufferCrossing (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u ρin)
          (fun e => ¬ ivInnerEdge n u ρout e) u (pairSumE (graphS 4 (boxFinset 4 n)) p)
        then 1 else 0) ≤
      offClusterK C ρin ρout *
        (wInt (ivSingleW n x₁ u) (fun _ => 1) * wInt (ivSingleW n x₂ u) (fun _ => 1)) := by
  set G := graphS 4 (boxFinset 4 n)
  set J := unitEdgeCoupling G
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e := fun e _ => unitEdgeCoupling_nonneg G e
  have hβ := betaC_four_pos.le
  set S := box4Sphere n u ρin ×ˢ box4Sphere n u (ρout - 1)
  set Pin := ivInnerEdge n u ρin
  set Pext : Sym2 {v // v ∈ boxFinset 4 n} → Prop := fun e => ¬ ivInnerEdge n u ρout e
  have hlt : ρin < ρout - 1 := by omega
  have key := wInt_pairW_cluster_le G hβ hJ (pairSrc x₁ u) (pairSrc x₂ u) u
    (fun p hp1 hp2 => pairSrc_union_subset_pairCluster G p hp1 hp2)
    (fun p => OffClusterBufferCrossing G Pin Pext u (pairSumE G p))
    (fun _ k => ∃ q ∈ S, CurrentConnected G (ofEdgeFun G (pairSumE G k)) q.1 q.2)
    (γ := ∑ p ∈ S, twoPt G (Ising.betaC 4) J p.1 p.2 ^ 2) ?_ ?_
  · rw [← wInt_ivPairW2_one]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · exact sum_box4G_sq_spheres_le hC hIR n u h1 hlt
    · exact tsum_nonneg fun p => mul_nonneg (pairW_nonneg G hβ hJ _ _ p) zero_le_one
  · intro m hm
    set M := pairSumE G m
    obtain ⟨a, b, ha, hb, hab, hua⟩ := hm
    have hda := supDist_lt_of_onEdges_inner ha
    have hdb := le_supDist_of_onEdges_outer hb
    have hk : ∀ e, ofEdgeFun G (restrictCur G (fun e => ¬ Pin e ∧ ¬ Pext e) M) e ≤
        ofEdgeFun G M e := ofEdgeFun_restrictCur_le G _ M
    obtain ⟨a', haa', hra'⟩ := exists_supDist_eq_of_connected _ u.1 hab
      (r := ρin) hda.le (by omega)
    obtain ⟨b', hab', hrb'⟩ := exists_supDist_eq_of_connected _ u.1 hab
      (r := ρout - 1) (by omega) (by omega)
    refine ⟨(a', b'), Finset.mem_product.2 ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hra'⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hrb'⟩
    · rw [restrictCur_pairSumE]
      exact SimpleGraph.Reachable.trans
        (SimpleGraph.Reachable.symm (conn_out_of_not_conn G hk hua haa'))
        (conn_out_of_not_conn G hk hua hab')
  · intro Cl
    convert wInt_curOnPair_conn_le G hβ hJ (OutEdge Cl) S

end BoxPair

/-! ## E. `θ₂`: the off-cluster part of the cover failure is proved -/

section ThetaTwo

open Classical in
/-- **Named Prop (P35-C20b): the in-cluster cover failure, two far sources.** Under
`Z^{x₁u, x₂u}`, the weight of "a buffer crossing cluster of `n₁ + n₂` starting in
`C_u(n₁ + n₂)` meets no crossing cluster of `n₁` or `n₂`" is `≤ θ₂' Z^{x₁u}[1] Z^{x₂u}[1]`. -/
def InfVol4ClusterCoverFailure2 (T : ℕ → Finset ℕ) (ρout : ℕ → ℕ → ℕ) (M : ℕ → ℕ)
    (r : ℕ → ℕ → ℕ → ℕ) (θ₂' : ℕ → ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop, ∀ j ∈ T R, ∀ u x₁ x₂ : {v // v ∈ boxFinset 4 n},
    ρout R j ≤ supDist u.1 x₁.1 → ρout R j ≤ supDist u.1 x₂.1 → ∀ i < M R,
      wInt (ivPairW2 n x₁ x₂ u) (fun p =>
          if ClusterCoverFailure (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (r R j i))
            (fun e => ¬ ivInnerEdge n u (r R j (i + 1)) e) u p.1 p.2 then 1 else 0) ≤
        θ₂' R i * (wInt (ivSingleW n x₁ u) (fun _ => 1) * wInt (ivSingleW n x₂ u) (fun _ => 1))

open Classical in
/-- **`θ₂` reduction (P35-C20b).** Under the box infrared bound, with annuli of width `≥ 2` and
`κ` dominating `offClusterK`, the two-source cover Prop holds with `θ₂ = θ₂' + κ`, where `θ₂'`
is the in-cluster residual. -/
theorem pairCoverFailure2_of_cluster {C : ℝ} (hC : 0 ≤ C) (hIR : Box4IR C)
    {T : ℕ → Finset ℕ} {ρout : ℕ → ℕ → ℕ} {M : ℕ → ℕ} {r : ℕ → ℕ → ℕ → ℕ}
    {θ₂' κ : ℕ → ℕ → ℝ}
    (hr : ∀ᶠ R in atTop, ∀ j ∈ T R, ∀ i < M R, 1 ≤ r R j i ∧ r R j i + 1 < r R j (i + 1))
    (hκ : ∀ᶠ R in atTop, ∀ j ∈ T R, ∀ i < M R, offClusterK C (r R j i) (r R j (i + 1)) ≤ κ R i)
    (hcl : InfVol4ClusterCoverFailure2 T ρout M r θ₂') :
    InfVol4PairCoverFailure2 T ρout M r (fun R i => θ₂' R i + κ R i) := by
  filter_upwards [hcl, hr, hκ] with R hclR hrR hκR
  filter_upwards [hclR] with n hn j hj u x₁ x₂ hx₁ hx₂ i hi
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e :=
    fun e _ => unitEdgeCoupling_nonneg G e
  have hw := summable_pairW G (Ising.betaC 4) (unitEdgeCoupling G) (pairSrc x₁ u) (pairSrc x₂ u)
  have hw0 := pairW_nonneg G betaC_four_pos.le hJ (pairSrc x₁ u) (pairSrc x₂ u)
  have hZ0 : 0 ≤ wInt (ivSingleW n x₁ u) (fun _ => 1) * wInt (ivSingleW n x₂ u) (fun _ => 1) := by
    rw [← wInt_ivPairW2_one]
    exact tsum_nonneg fun p => mul_nonneg (hw0 p) zero_le_one
  obtain ⟨h1, h12⟩ := hrR j hj i hi
  set Pin := ivInnerEdge n u (r R j i)
  set Pext : Sym2 {v // v ∈ boxFinset 4 n} → Prop := fun e => ¬ ivInnerEdge n u (r R j (i + 1)) e
  have hflip : wInt (ivPairW2 n x₁ x₂ u) (fun p =>
      if BufCrossCover G Pin Pext p.1 p.2 then 0 else 1) =
      wInt (ivPairW2 n x₁ x₂ u) (fun p => if ¬ BufCrossCover G Pin Pext p.1 p.2 then 1 else 0) := by
    unfold wInt
    refine tsum_congr fun p => ?_
    dsimp only
    split_ifs <;> simp_all
  have hsplit := wInt_ind_or_le hw hw0 (fun p => ¬ BufCrossCover G Pin Pext p.1 p.2)
    (fun p => ClusterCoverFailure G Pin Pext u p.1 p.2)
    (fun p => OffClusterBufferCrossing G Pin Pext u (pairSumE G p))
    (fun p hp => by
      have := notCover_cluster_or_off G u hp
      exact this)
  have hoff := ivPairOffClusterCrossing_le hC hIR n x₁ x₂ u h1 h12
  have hκ' := mul_le_mul_of_nonneg_right (hκR j hj i hi) hZ0
  have hcl' := hn j hj u x₁ x₂ hx₁ hx₂ i hi
  change wInt (ivPairW2 n x₁ x₂ u) (fun p =>
      if BufCrossCover G Pin Pext p.1 p.2 then 0 else 1) ≤ _
  rw [hflip]
  refine hsplit.trans ?_
  rw [add_mul]
  exact add_le_add hcl' (hoff.trans hκ')

end ThetaTwo

/-! ## F. The direct merge failure: one global Prop, its off-cluster part proved -/

section DirectMerge

open Classical in
/-- **Named Prop (P35-C20b): the direct merge failure, two far sources.** Under `Z^{x₁u, x₂u}`,
the weight of "a crossing cluster of `n₁` meets one of `n₂`, and `n₁ + n₂` still has two
disjoint buffer crossings" is `≤ θ_D Z^{x₁u}[1] Z^{x₂u}[1]`. -/
def InfVol4InterExtraCrossing2 (T : ℕ → Finset ℕ) (ρout : ℕ → ℕ → ℕ) (M : ℕ → ℕ)
    (r : ℕ → ℕ → ℕ → ℕ) (θD : ℕ → ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop, ∀ j ∈ T R, ∀ u x₁ x₂ : {v // v ∈ boxFinset 4 n},
    ρout R j ≤ supDist u.1 x₁.1 → ρout R j ≤ supDist u.1 x₂.1 → ∀ i < M R,
      wInt (ivPairW2 n x₁ x₂ u) (fun p =>
          if InterExtraCrossing (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (r R j i))
            (fun e => ¬ ivInnerEdge n u (r R j (i + 1)) e) p.1 p.2 then 1 else 0) ≤
        θD R i * (wInt (ivSingleW n x₁ u) (fun _ => 1) * wInt (ivSingleW n x₂ u) (fun _ => 1))

open Classical in
/-- **Named Prop (P35-C20b): the in-cluster residual of the direct merge failure.** -/
def InfVol4InterClusterTwoCrossings2 (T : ℕ → Finset ℕ) (ρout : ℕ → ℕ → ℕ) (M : ℕ → ℕ)
    (r : ℕ → ℕ → ℕ → ℕ) (θD' : ℕ → ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop, ∀ j ∈ T R, ∀ u x₁ x₂ : {v // v ∈ boxFinset 4 n},
    ρout R j ≤ supDist u.1 x₁.1 → ρout R j ≤ supDist u.1 x₂.1 → ∀ i < M R,
      wInt (ivPairW2 n x₁ x₂ u) (fun p =>
          if InterClusterTwoCrossings (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (r R j i))
            (fun e => ¬ ivInnerEdge n u (r R j (i + 1)) e) u p.1 p.2 then 1 else 0) ≤
        θD' R i * (wInt (ivSingleW n x₁ u) (fun _ => 1) * wInt (ivSingleW n x₂ u) (fun _ => 1))

open Classical in
/-- **Direct merge reduction (P35-C20b).** Under the box infrared bound, with annuli of width
`≥ 2` and `κ` dominating `offClusterK`, the direct merge failure Prop holds with
`θ_D = θ_D' + κ`, where `θ_D'` is the in-cluster residual. -/
theorem interExtra2_of_cluster {C : ℝ} (hC : 0 ≤ C) (hIR : Box4IR C)
    {T : ℕ → Finset ℕ} {ρout : ℕ → ℕ → ℕ} {M : ℕ → ℕ} {r : ℕ → ℕ → ℕ → ℕ}
    {θD' κ : ℕ → ℕ → ℝ}
    (hr : ∀ᶠ R in atTop, ∀ j ∈ T R, ∀ i < M R, 1 ≤ r R j i ∧ r R j i + 1 < r R j (i + 1))
    (hκ : ∀ᶠ R in atTop, ∀ j ∈ T R, ∀ i < M R, offClusterK C (r R j i) (r R j (i + 1)) ≤ κ R i)
    (hcl : InfVol4InterClusterTwoCrossings2 T ρout M r θD') :
    InfVol4InterExtraCrossing2 T ρout M r (fun R i => θD' R i + κ R i) := by
  filter_upwards [hcl, hr, hκ] with R hclR hrR hκR
  filter_upwards [hclR] with n hn j hj u x₁ x₂ hx₁ hx₂ i hi
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e :=
    fun e _ => unitEdgeCoupling_nonneg G e
  have hw := summable_pairW G (Ising.betaC 4) (unitEdgeCoupling G) (pairSrc x₁ u) (pairSrc x₂ u)
  have hw0 := pairW_nonneg G betaC_four_pos.le hJ (pairSrc x₁ u) (pairSrc x₂ u)
  have hZ0 : 0 ≤ wInt (ivSingleW n x₁ u) (fun _ => 1) * wInt (ivSingleW n x₂ u) (fun _ => 1) := by
    rw [← wInt_ivPairW2_one]
    exact tsum_nonneg fun p => mul_nonneg (hw0 p) zero_le_one
  obtain ⟨h1, h12⟩ := hrR j hj i hi
  set Pin := ivInnerEdge n u (r R j i)
  set Pext : Sym2 {v // v ∈ boxFinset 4 n} → Prop := fun e => ¬ ivInnerEdge n u (r R j (i + 1)) e
  have hsplit := wInt_ind_or_le hw hw0 (fun p => InterExtraCrossing G Pin Pext p.1 p.2)
    (fun p => InterClusterTwoCrossings G Pin Pext u p.1 p.2)
    (fun p => OffClusterBufferCrossing G Pin Pext u (pairSumE G p))
    (fun p hp => interExtra_cluster_or_off G u hp)
  have hoff := ivPairOffClusterCrossing_le hC hIR n x₁ x₂ u h1 h12
  have hκ' := mul_le_mul_of_nonneg_right (hκR j hj i hi) hZ0
  have hcl' := hn j hj u x₁ x₂ hx₁ hx₂ i hi
  refine hsplit.trans ?_
  rw [add_mul]
  exact add_le_add hcl' (hoff.trans hκ')

open Classical in
/-- **The direct Prop is implied by #153/#158's failure Props (0 Props):** `θ_D ≤ 2θ₁ + θ₂`.
So replacing `InfVol4SingleTwoCrossings` and `InfVol4PairCoverFailure2` by
`InfVol4InterExtraCrossing2` never asks for more. -/
theorem interExtra2_of_pieces {T : ℕ → Finset ℕ} {ρout : ℕ → ℕ → ℕ} {M : ℕ → ℕ}
    {r : ℕ → ℕ → ℕ → ℕ} {θ₁ θ₂ : ℕ → ℕ → ℝ}
    (h₁ : InfVol4SingleTwoCrossings T ρout M r θ₁)
    (h₂ : InfVol4PairCoverFailure2 T ρout M r θ₂) :
    InfVol4InterExtraCrossing2 T ρout M r (fun R i => 2 * θ₁ R i + θ₂ R i) := by
  filter_upwards [h₁, h₂] with R h₁R h₂R
  filter_upwards [h₁R, h₂R] with n h₁n h₂n j hj u x₁ x₂ hx₁ hx₂ i hi
  set G := graphS 4 (boxFinset 4 n)
  set J := unitEdgeCoupling G
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e := fun e _ => unitEdgeCoupling_nonneg G e
  have hβ := betaC_four_pos.le
  set A := pairSrc x₁ u
  set B := pairSrc x₂ u
  set Pin := ivInnerEdge n u (r R j i)
  set Pext : Sym2 {v // v ∈ boxFinset 4 n} → Prop := fun e => ¬ ivInnerEdge n u (r R j (i + 1)) e
  have hw := summable_pairW G (Ising.betaC 4) J A B
  have hw0 := pairW_nonneg G hβ hJ A B
  have hsA := summable_singleW G (Ising.betaC 4) J A
  have hsB := summable_singleW G (Ising.betaC 4) J B
  have h0A := singleW_nonneg G hβ hJ A
  have h0B := singleW_nonneg G hβ hJ B
  have hu1 := wInt_ind_or_le hw hw0 (fun p => InterExtraCrossing G Pin Pext p.1 p.2)
    (fun p => TwoDisjointBufferCrossings G Pin Pext p.1)
    (fun p => TwoDisjointBufferCrossings G Pin Pext p.2 ∨ ¬ BufCrossCover G Pin Pext p.1 p.2)
    (fun p hp => interExtra_imp_pieces G hp)
  have hu2 := wInt_ind_or_le hw hw0
    (fun p => TwoDisjointBufferCrossings G Pin Pext p.2 ∨ ¬ BufCrossCover G Pin Pext p.1 p.2)
    (fun p => TwoDisjointBufferCrossings G Pin Pext p.2)
    (fun p => ¬ BufCrossCover G Pin Pext p.1 p.2) (fun p hp => hp)
  have f1 : wInt (pairW G (Ising.betaC 4) J A B)
      (fun p => if TwoDisjointBufferCrossings G Pin Pext p.1 then 1 else 0) =
      wInt (ivSingleW n x₁ u) (fun m => if TwoDisjointBufferCrossings G Pin Pext m then 1 else 0) *
        wInt (ivSingleW n x₂ u) (fun _ => 1) := by
    rw [pairW_eq_prodW]
    have := wInt_prodW_mul hsA hsB h0A h0B
      (f := fun m => if TwoDisjointBufferCrossings G Pin Pext m then (1 : ℝ) else 0)
      (g := fun _ => (1 : ℝ)) (C := 1) (D := 1) (fun m => by split_ifs <;> norm_num)
      (fun _ => by norm_num)
    simpa using this
  have f2 : wInt (pairW G (Ising.betaC 4) J A B)
      (fun p => if TwoDisjointBufferCrossings G Pin Pext p.2 then 1 else 0) =
      wInt (ivSingleW n x₁ u) (fun _ => 1) *
        wInt (ivSingleW n x₂ u)
          (fun m => if TwoDisjointBufferCrossings G Pin Pext m then 1 else 0) := by
    rw [pairW_eq_prodW]
    have := wInt_prodW_mul hsA hsB h0A h0B (f := fun _ => (1 : ℝ))
      (g := fun m => if TwoDisjointBufferCrossings G Pin Pext m then (1 : ℝ) else 0)
      (C := 1) (D := 1) (fun _ => by norm_num) (fun m => by split_ifs <;> norm_num)
    simpa using this
  have hflip : wInt (ivPairW2 n x₁ x₂ u) (fun p =>
      if ¬ BufCrossCover G Pin Pext p.1 p.2 then 1 else 0) =
      wInt (ivPairW2 n x₁ x₂ u) (fun p => if BufCrossCover G Pin Pext p.1 p.2 then 0 else 1) := by
    unfold wInt
    refine tsum_congr fun p => ?_
    dsimp only
    split_ifs <;> simp_all
  have hZ0 : ∀ x : {v // v ∈ boxFinset 4 n}, 0 ≤ wInt (ivSingleW n x u) (fun _ => 1) :=
    fun x => tsum_nonneg fun m =>
      mul_nonneg (singleW_nonneg G hβ hJ (pairSrc x u) m) zero_le_one
  have a1 := mul_le_mul_of_nonneg_right (h₁n j hj u x₁ hx₁ i hi) (hZ0 x₂)
  have a2 := mul_le_mul_of_nonneg_left (h₁n j hj u x₂ hx₂ i hi) (hZ0 x₁)
  have a3 := h₂n j hj u x₁ x₂ hx₁ hx₂ i hi
  change wInt (pairW G (Ising.betaC 4) J A B) _ ≤ _
  change wInt (pairW G (Ising.betaC 4) J A B) _ ≤ _ at a3
  have hf : wInt (pairW G (Ising.betaC 4) J A B)
      (fun p => if ¬ BufCrossCover G Pin Pext p.1 p.2 then 1 else 0) ≤
      θ₂ R i * (wInt (ivSingleW n x₁ u) (fun _ => 1) * wInt (ivSingleW n x₂ u) (fun _ => 1)) :=
    (le_of_eq hflip).trans a3
  rw [f1] at hu1
  rw [f2] at hu2
  nlinarith

end DirectMerge

/-! ## G. Unconditional constants at `r_{i+1} = r_i⁴ + 1` -/

section Pow4

/-- The `r_{i+1} = r_i⁴ + 1` scales have width `≥ 2` and `offClusterK ≤ 746496 C² / r_i`. -/
lemma pow4_scales_of {T : ℕ → Finset ℕ} {M : ℕ → ℕ} {r : ℕ → ℕ → ℕ → ℕ} {s : ℕ → ℕ → ℕ} {C : ℝ}
    (hr : ∀ᶠ R in atTop, ∀ j ∈ T R, ∀ i < M R,
      2 ≤ s R i ∧ r R j i = s R i ∧ r R j (i + 1) = s R i ^ 4 + 1) :
    (∀ᶠ R in atTop, ∀ j ∈ T R, ∀ i < M R, 1 ≤ r R j i ∧ r R j i + 1 < r R j (i + 1)) ∧
      ∀ᶠ R in atTop, ∀ j ∈ T R, ∀ i < M R,
        offClusterK C (r R j i) (r R j (i + 1)) ≤ 746496 * C ^ 2 / (s R i : ℝ) := by
  constructor
  · filter_upwards [hr] with R hR j hj i hi
    obtain ⟨h2, hi1, hi2⟩ := hR j hj i hi
    rw [hi1, hi2]
    have : s R i < s R i ^ 4 := by
      calc s R i = s R i ^ 1 := (pow_one _).symm
        _ < s R i ^ 4 := Nat.pow_lt_pow_right (by omega) (by norm_num)
    omega
  · filter_upwards [hr] with R hR j hj i hi
    obtain ⟨h2, hi1, hi2⟩ := hR j hj i hi
    rw [hi1, hi2]
    exact offClusterK_pow4_le h2

/-- **Unconditional `θ₂` reduction with the constant of #25.** -/
theorem pairCoverFailure2_of_cluster_pow4 :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℕ → Finset ℕ} {ρout : ℕ → ℕ → ℕ} {M : ℕ → ℕ}
      {r : ℕ → ℕ → ℕ → ℕ} {θ₂' : ℕ → ℕ → ℝ} {s : ℕ → ℕ → ℕ},
      (∀ᶠ R in atTop, ∀ j ∈ T R, ∀ i < M R,
        2 ≤ s R i ∧ r R j i = s R i ∧ r R j (i + 1) = s R i ^ 4 + 1) →
      InfVol4ClusterCoverFailure2 T ρout M r θ₂' →
      InfVol4PairCoverFailure2 T ρout M r
        (fun R i => θ₂' R i + 746496 * C ^ 2 / (s R i : ℝ)) := by
  obtain ⟨C, hC, hIR⟩ := box4IR_exists
  refine ⟨C, hC, fun {T ρout M r θ₂' s} hr hcl => ?_⟩
  obtain ⟨h1, h2⟩ := pow4_scales_of (C := C) hr
  exact pairCoverFailure2_of_cluster hC.le hIR h1 h2 hcl

/-- **Unconditional direct merge reduction with the constant of #25.** -/
theorem interExtra2_of_cluster_pow4 :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℕ → Finset ℕ} {ρout : ℕ → ℕ → ℕ} {M : ℕ → ℕ}
      {r : ℕ → ℕ → ℕ → ℕ} {θD' : ℕ → ℕ → ℝ} {s : ℕ → ℕ → ℕ},
      (∀ᶠ R in atTop, ∀ j ∈ T R, ∀ i < M R,
        2 ≤ s R i ∧ r R j i = s R i ∧ r R j (i + 1) = s R i ^ 4 + 1) →
      InfVol4InterClusterTwoCrossings2 T ρout M r θD' →
      InfVol4InterExtraCrossing2 T ρout M r
        (fun R i => θD' R i + 746496 * C ^ 2 / (s R i : ℝ)) := by
  obtain ⟨C, hC, hIR⟩ := box4IR_exists
  refine ⟨C, hC, fun {T ρout M r θD' s} hr hcl => ?_⟩
  obtain ⟨h1, h2⟩ := pow4_scales_of (C := C) hr
  exact interExtra2_of_cluster hC.le hIR h1 h2 hcl

end Pow4

/-! ## H. Per exterior: the Markov choice from the direct Prop, and the headline -/

section Exterior

open Classical in
/-- The interior direct merge failure weight `Z_a[InterExtra]` of `[ρin, ρout)`, two sources. -/
noncomputable def ivBallInterExtra2 (n : ℕ) (x₁ x₂ u : {v // v ∈ boxFinset 4 n}) (ρin ρout : ℕ)
    (a : IvExtPair n u ρout) : ℝ :=
  wInt (ivBallW2 n x₁ x₂ u ρout a) (fun b =>
    if InterExtraCrossing (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u ρin)
      (fun e => ¬ ivInnerEdge n u ρout e) b.1.1 b.2.1 then 1 else 0)

open Classical in
/-- **Exact exterior sum of the direct merge failure (0 Props):**
`Σ_a w(a) Z_a[InterExtra] = Z^{x₁u,x₂u}[InterExtra]`. -/
theorem ivBallInterExtraSum2_eq (n : ℕ) (x₁ x₂ u : {v // v ∈ boxFinset 4 n}) (ρin ρout : ℕ) :
    ∑' a, ivExtW n u ρout a * ivBallInterExtra2 n x₁ x₂ u ρin ρout a =
      wInt (ivPairW2 n x₁ x₂ u) (fun p =>
        if InterExtraCrossing (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u ρin)
          (fun e => ¬ ivInnerEdge n u ρout e) p.1 p.2 then 1 else 0) := by
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  set Q : Sym2 {v // v ∈ boxFinset 4 n} → Prop := fun e => ¬ ivInnerEdge n u ρout e
  set Pin := ivInnerEdge n u ρin
  have hbuf : ∀ e, ¬ Pin e ∧ ¬ Q e → ¬ Q e := fun e h => h.2
  have hX : ∀ a b, InterExtraCrossing G Pin Q ((pairSplit G Q).symm (a, b)).1
      ((pairSplit G Q).symm (a, b)).2 ↔ InterExtraCrossing G Pin Q b.1.1 b.2.1 := fun a b =>
    and_congr (bufCrossInter_congr G
      (restrictCur_congr_of_sub G hbuf (restrictCur_split_fst G Q a b))
      (restrictCur_congr_of_sub G hbuf (restrictCur_split_snd G Q a b)))
      (twoCross_congr G hbuf (by convert restrictCur_pairSumE_split_in G Q a b))
  have e := (tsum_extW_mul_inPair2_fun_eq G betaC_four_pos.le hJ Q (pairSrc x₁ u) (pairSrc x₂ u)
    (g := fun p => if InterExtraCrossing G Pin Q p.1 p.2 then 1 else 0) (C := 1)
    (fun p => by split_ifs <;> norm_num)).2
  simp only [hX] at e
  exact e

open Classical in
/-- **The Markov choice of the good exteriors from the direct Prop (0 Props).** For one block,
scale and source pair: `GoodExt a := MixGood a ∧ Z_a[InterExtra] ≤ τ Z_a` gives the merge bound
`c₁ Z_a ≤ Z_a[merge] + (ε₁ + τ) Z_a` on good exteriors, and the bad weight
`≤ (δ_mix + θ / τ) Z^{x₁u}[1] Z^{x₂u}[1]`. -/
theorem exists_goodExt_merge2 (n : ℕ) (x₁ x₂ u : {v // v ∈ boxFinset 4 n}) (r : ℕ → ℕ) (i : ℕ)
    {c₁ ε₁ δm θ τ : ℝ} (hτ : 0 < τ) (MixGood : IvExtPair n u (r (i + 1)) → Prop)
    (hMG : ∀ a, MixGood a →
      c₁ * wInt (ivBallW2 n x₁ x₂ u (r (i + 1)) a) (fun _ => 1) ≤
        ivBallInter2 n x₁ x₂ u (r i) (r (i + 1)) a +
          ε₁ * wInt (ivBallW2 n x₁ x₂ u (r (i + 1)) a) (fun _ => 1))
    (hMB : ∑' a, ivExtW n u (r (i + 1)) a * (if MixGood a then 0 else 1) *
        wInt (ivBallW2 n x₁ x₂ u (r (i + 1)) a) (fun _ => 1) ≤
      δm * (wInt (ivSingleW n x₁ u) (fun _ => 1) * wInt (ivSingleW n x₂ u) (fun _ => 1)))
    (hX : wInt (ivPairW2 n x₁ x₂ u) (fun p =>
        if InterExtraCrossing (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (r i))
          (fun e => ¬ ivInnerEdge n u (r (i + 1)) e) p.1 p.2 then 1 else 0) ≤
      θ * (wInt (ivSingleW n x₁ u) (fun _ => 1) * wInt (ivSingleW n x₂ u) (fun _ => 1))) :
    ∃ GoodExt : IvExtPair n u (r (i + 1)) → Prop,
      (∀ a, GoodExt a →
        c₁ * wInt (ivBallW2 n x₁ x₂ u (r (i + 1)) a) (fun _ => 1) ≤
          wInt (ivBallW2 n x₁ x₂ u (r (i + 1)) a)
              (fun b => if ivSubMergeD n u r i (b.1.1, b.2.1) then 1 else 0) +
            (ε₁ + τ) * wInt (ivBallW2 n x₁ x₂ u (r (i + 1)) a) (fun _ => 1)) ∧
      ∑' a, ivExtW n u (r (i + 1)) a * (if GoodExt a then 0 else 1) *
          wInt (ivBallW2 n x₁ x₂ u (r (i + 1)) a) (fun _ => 1) ≤
        (δm + θ / τ) *
          (wInt (ivSingleW n x₁ u) (fun _ => 1) * wInt (ivSingleW n x₂ u) (fun _ => 1)) := by
  have hJ : ∀ e ∈ (graphS 4 (boxFinset 4 n)).edgeFinset,
      0 ≤ unitEdgeCoupling (graphS 4 (boxFinset 4 n)) e := fun e _ =>
    unitEdgeCoupling_nonneg _ e
  obtain ⟨hs, hXn, hS, -⟩ := ivExtBall2_basics n x₁ x₂ u (r (i + 1))
  have hXb : ∀ a, 0 ≤ ivBallInterExtra2 n x₁ x₂ u (r i) (r (i + 1)) a ∧
      ivBallInterExtra2 n x₁ x₂ u (r i) (r (i + 1)) a ≤
        wInt (ivBallW2 n x₁ x₂ u (r (i + 1)) a) (fun _ => 1) := fun a =>
    ivBallW2_unit n x₁ x₂ u (r (i + 1)) a (fun b => by split_ifs <;> norm_num)
      (fun b => by split_ifs <;> norm_num)
  have hsX : Summable fun a =>
      ivExtW n u (r (i + 1)) a * ivBallInterExtra2 n x₁ x₂ u (r i) (r (i + 1)) a :=
    Summable.of_nonneg_of_le (fun a => mul_nonneg (hXn a) (hXb a).1)
      (fun a => mul_le_mul_of_nonneg_left (hXb a).2 (hXn a)) hs
  refine ⟨fun a => MixGood a ∧ ivBallInterExtra2 n x₁ x₂ u (r i) (r (i + 1)) a ≤
    τ * wInt (ivBallW2 n x₁ x₂ u (r (i + 1)) a) (fun _ => 1), fun a ha => ?_, ?_⟩
  · have hw := summable_inPairW2 (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
      (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (fun e => ¬ ivInnerEdge n u (r (i + 1)) e)
      (pairSrc x₁ u) (pairSrc x₂ u) a
    have hw0 := inPairW2_nonneg (graphS 4 (boxFinset 4 n)) betaC_four_pos.le hJ
      (fun e => ¬ ivInnerEdge n u (r (i + 1)) e) (pairSrc x₁ u) (pairSrc x₂ u) a
    have hor := wInt_ind_or_le hw hw0
      (fun b => BufCrossInter (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (r i))
        (fun e => ¬ ivInnerEdge n u (r (i + 1)) e) b.1.1 b.2.1)
      (fun b => ivSubMergeD n u r i (b.1.1, b.2.1))
      (fun b => InterExtraCrossing (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (r i))
        (fun e => ¬ ivInnerEdge n u (r (i + 1)) e) b.1.1 b.2.1)
      (fun b hb => merge_or_interExtra _ hb)
    have h1 : c₁ * wInt (ivBallW2 n x₁ x₂ u (r (i + 1)) a) (fun _ => 1) ≤
        wInt (ivBallW2 n x₁ x₂ u (r (i + 1)) a) (fun b =>
          if BufCrossInter (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (r i))
            (fun e => ¬ ivInnerEdge n u (r (i + 1)) e) b.1.1 b.2.1 then 1 else 0) +
        ε₁ * wInt (ivBallW2 n x₁ x₂ u (r (i + 1)) a) (fun _ => 1) := hMG a ha.1
    have h2 : wInt (ivBallW2 n x₁ x₂ u (r (i + 1)) a) (fun b =>
          if InterExtraCrossing (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (r i))
            (fun e => ¬ ivInnerEdge n u (r (i + 1)) e) b.1.1 b.2.1 then 1 else 0) ≤
        τ * wInt (ivBallW2 n x₁ x₂ u (r (i + 1)) a) (fun _ => 1) := ha.2
    have h3 : wInt (ivBallW2 n x₁ x₂ u (r (i + 1)) a) (fun b =>
          if BufCrossInter (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (r i))
            (fun e => ¬ ivInnerEdge n u (r (i + 1)) e) b.1.1 b.2.1 then 1 else 0) ≤
        wInt (ivBallW2 n x₁ x₂ u (r (i + 1)) a)
            (fun b => if ivSubMergeD n u r i (b.1.1, b.2.1) then 1 else 0) +
          wInt (ivBallW2 n x₁ x₂ u (r (i + 1)) a) (fun b =>
            if InterExtraCrossing (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (r i))
              (fun e => ¬ ivInnerEdge n u (r (i + 1)) e) b.1.1 b.2.1 then 1 else 0) := hor
    linarith
  · have hbnd : ∀ (P : IvExtPair n u (r (i + 1)) → Prop) [DecidablePred P],
        Summable fun a => ivExtW n u (r (i + 1)) a * (if P a then 0 else 1) *
          wInt (ivBallW2 n x₁ x₂ u (r (i + 1)) a) (fun _ => 1) := fun P _ =>
      Summable.of_nonneg_of_le
        (fun a => mul_nonneg (mul_nonneg (hXn a) (by split_ifs <;> norm_num)) (hS a))
        (fun a => by
          have h01 : (if P a then (0 : ℝ) else 1) ≤ 1 := by split_ifs <;> norm_num
          calc ivExtW n u (r (i + 1)) a * (if P a then 0 else 1) *
                wInt (ivBallW2 n x₁ x₂ u (r (i + 1)) a) (fun _ => 1)
              ≤ ivExtW n u (r (i + 1)) a * 1 *
                  wInt (ivBallW2 n x₁ x₂ u (r (i + 1)) a) (fun _ => 1) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h01 (hXn a)) (hS a)
            _ = _ := by ring) hs
    have hmk := tsum_markov_bad_le hXn hS (fun a => (hXb a).1) hsX hτ
    have hpt : ∀ a, ivExtW n u (r (i + 1)) a * (if MixGood a ∧
          ivBallInterExtra2 n x₁ x₂ u (r i) (r (i + 1)) a ≤
            τ * wInt (ivBallW2 n x₁ x₂ u (r (i + 1)) a) (fun _ => 1) then 0 else 1) *
          wInt (ivBallW2 n x₁ x₂ u (r (i + 1)) a) (fun _ => 1) ≤
        ivExtW n u (r (i + 1)) a * (if MixGood a then 0 else 1) *
            wInt (ivBallW2 n x₁ x₂ u (r (i + 1)) a) (fun _ => 1) +
          ivExtW n u (r (i + 1)) a * (if ivBallInterExtra2 n x₁ x₂ u (r i) (r (i + 1)) a ≤
            τ * wInt (ivBallW2 n x₁ x₂ u (r (i + 1)) a) (fun _ => 1) then 0 else 1) *
            wInt (ivBallW2 n x₁ x₂ u (r (i + 1)) a) (fun _ => 1) := by
      intro a
      have h := ite_and_bad_le (MixGood a) (ivBallInterExtra2 n x₁ x₂ u (r i) (r (i + 1)) a ≤
        τ * wInt (ivBallW2 n x₁ x₂ u (r (i + 1)) a) (fun _ => 1))
      have hXS := mul_nonneg (hXn a) (hS a)
      nlinarith
    have hsum := Summable.tsum_le_tsum hpt (hbnd _) ((hbnd _).add (hbnd _))
    rw [(hbnd _).tsum_add (hbnd _)] at hsum
    have hθ : (∑' a, ivExtW n u (r (i + 1)) a *
        ivBallInterExtra2 n x₁ x₂ u (r i) (r (i + 1)) a) / τ ≤
        θ / τ * (wInt (ivSingleW n x₁ u) (fun _ => 1) * wInt (ivSingleW n x₂ u) (fun _ => 1)) := by
      rw [ivBallInterExtraSum2_eq, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hX hτ.le
    have hfin := hsum.trans (add_le_add hMB (hmk.trans hθ))
    rw [← add_mul] at hfin
    convert hfin using 1
    exact tsum_congr fun a => by dsimp only; split_ifs <;> rfl

open Classical in
/-- **Two-source good-exterior merge bound (P35-C20b, 0 Props beyond the two inputs).** From
two-source mixing and the direct Prop: slack `ε₁ + τ`, bad weight `δ_mix + θ_D / τ`. -/
theorem goodMerge2_of_mixing_interExtra {T : ℕ → Finset ℕ} {ρout : ℕ → ℕ → ℕ} {M : ℕ → ℕ}
    {r : ℕ → ℕ → ℕ → ℕ} {c₁ : ℝ} {ε₁ δm θD τ : ℕ → ℕ → ℝ} (hτ : ∀ R i, 0 < τ R i)
    (hmix : InfVol4BallInterMixing2 T ρout M r c₁ ε₁ δm)
    (hX : InfVol4InterExtraCrossing2 T ρout M r θD) :
    ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop, ∀ j ∈ T R, ∀ u x₁ x₂ : {v // v ∈ boxFinset 4 n},
      ρout R j ≤ supDist u.1 x₁.1 → ρout R j ≤ supDist u.1 x₂.1 → ∀ i < M R,
        ∃ GoodExt : IvExtPair n u (r R j (i + 1)) → Prop,
          (∀ a, GoodExt a →
            c₁ * wInt (ivBallW2 n x₁ x₂ u (r R j (i + 1)) a) (fun _ => 1) ≤
              wInt (ivBallW2 n x₁ x₂ u (r R j (i + 1)) a)
                  (fun b => if ivSubMergeD n u (r R j) i (b.1.1, b.2.1) then 1 else 0) +
                (ε₁ R i + τ R i) * wInt (ivBallW2 n x₁ x₂ u (r R j (i + 1)) a) (fun _ => 1)) ∧
          ∑' a, ivExtW n u (r R j (i + 1)) a * (if GoodExt a then 0 else 1) *
              wInt (ivBallW2 n x₁ x₂ u (r R j (i + 1)) a) (fun _ => 1) ≤
            (δm R i + θD R i / τ R i) *
              (wInt (ivSingleW n x₁ u) (fun _ => 1) * wInt (ivSingleW n x₂ u) (fun _ => 1)) := by
  filter_upwards [hmix, hX] with R hmR hXR
  filter_upwards [hmR, hXR] with n hmn hXn j hj u x₁ x₂ h₁ h₂ i hi
  obtain ⟨MixGood, hMG, hMB⟩ := hmn j hj u x₁ x₂ h₁ h₂ i hi
  exact exists_goodExt_merge2 n x₁ x₂ u (r R j) i (hτ R i) MixGood hMG hMB
    (hXn j hj u x₁ x₂ h₁ h₂ i hi)

open Classical in
/-- **#145's good-exterior ball bound from one-source mixing and the direct Prop (P35-C20b).**
Slack `ε₁ + τ`, bad weight `δ_mix + θ_D / τ`; no single-current two-crossings Prop and no
cover Prop are used. -/
theorem goodBall_of_mixing_interExtra {T : ℕ → Finset ℕ} {ρout : ℕ → ℕ → ℕ} {M : ℕ → ℕ}
    {r : ℕ → ℕ → ℕ → ℕ} {c₁ : ℝ} {ε₁ δm θD τ : ℕ → ℕ → ℝ} (hτ : ∀ R i, 0 < τ R i)
    (hmix : InfVol4BallInterMixing T ρout M r c₁ ε₁ δm)
    (hX : InfVol4InterExtraCrossing2 T ρout M r θD) :
    ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop, ∀ j ∈ T R, ∀ u x : {v // v ∈ boxFinset 4 n},
      ρout R j ≤ supDist u.1 x.1 → ∀ i < M R,
        ∃ GoodExt : IvExtPair n u (r R j (i + 1)) → Prop,
          (∀ a, GoodExt a →
            c₁ * wInt (ivBallW n x u (r R j (i + 1)) a) (fun _ => 1) ≤
              wInt (ivBallW n x u (r R j (i + 1)) a)
                  (fun b => if ivSubMergeD n u (r R j) i (b.1.1, b.2.1) then 1 else 0) +
                (ε₁ R i + τ R i) * wInt (ivBallW n x u (r R j (i + 1)) a) (fun _ => 1)) ∧
          ∑' a, ivExtW n u (r R j (i + 1)) a * (if GoodExt a then 0 else 1) *
              wInt (ivBallW n x u (r R j (i + 1)) a) (fun _ => 1) ≤
            (δm R i + θD R i / τ R i) * wInt (ivSingleW n x u) (fun _ => 1) ^ 2 := by
  filter_upwards [hmix, hX] with R hmR hXR
  filter_upwards [hmR, hXR] with n hmn hXn j hj u x hux i hi
  obtain ⟨MixGood, hMG, hMB⟩ := hmn j hj u x hux i hi
  rw [sq] at hMB
  obtain ⟨GoodExt, hG, hB⟩ := exists_goodExt_merge2 n x x u (r R j) i (hτ R i) MixGood hMG hMB
    (hXn j hj u x x hux hux i hi)
  rw [sq]
  exact ⟨GoodExt, hG, hB⟩

local notation "Gc" => freePhysTwoPoint 4 (Ising.betaC 4)

open Classical in
/-- **Two-branch block-summed theorem from mixing and the direct in-cluster residual
(P35-C20b).** #153/#158's `adc_4d_block_wick_two_branch_summed5_of_cluster` with the three
failure inputs (`θ'` twice through `θ₁`, and `θ₂`) replaced by the single in-cluster residual
`InfVol4InterClusterTwoCrossings2` (`θ_D'`), plus the proved off-cluster bound. -/
theorem adc_4d_block_wick_two_branch_summed5_of_interCluster
    {Good : IvGoodPoint5} {c C c₁ C₀ : ℝ} (hc : 0 < c) (hC : 0 < C) (hc₁ : 0 < c₁)
    (hc₁₁ : c₁ ≤ 1) (hC₀ : 0 ≤ C₀) (hIR : Box4IR C₀)
    {ηL ηU η' : ℕ → ℝ} (hηL : ∀ R, 0 ≤ ηL R) (hηU : ∀ R, 0 ≤ ηU R)
    (hη' : ∀ R, 0 ≤ η' R)
    (hηLt : Tendsto ηL atTop (𝓝 0)) (hηUt : Tendsto ηU atTop (𝓝 0))
    (hη't : Tendsto η' atTop (𝓝 0))
    (δm ε₁ θD' κ τ : ℕ → ℕ → ℝ) (hδm : ∀ R i, 0 ≤ δm R i) (hε₁ : ∀ R i, 0 ≤ ε₁ R i)
    (hθD' : ∀ R i, 0 ≤ θD' R i) (hκ0 : ∀ R i, 0 ≤ κ R i) (hτ : ∀ R i, 0 < τ R i)
    (hsumt : Tendsto (fun R => ∑ i ∈ range (adSubM R),
      (c₁ * (δm R i + (θD' R i + κ R i) / τ R i) + (ε₁ R i + τ R i))) atTop (𝓝 0))
    (hr : ∀ᶠ R in atTop, ∀ j ∈ adT R, ∀ i < adSubM R,
      1 ≤ adSubR j i ∧ adSubR j i + 1 < adSubR j (i + 1))
    (hκ : ∀ᶠ R in atTop, ∀ j ∈ adT R, ∀ i < adSubM R,
      offClusterK C₀ (adSubR j i) (adSubR j (i + 1)) ≤ κ R i)
    (hlow : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4WideFirstMomentLower5 adL adT (fun R j => adBlock (adL R) j)
        (fun _ j => adRlo j) (fun _ j => adRhi j) Good (fun _ j => adBub j) c ηL)
    (hup : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4WideSecondMomentUpper5 adL adT (fun R j => adBlock (adL R) j)
        (fun _ j => adRlo j) (fun _ j => adRhi j) Good (fun _ j => adBub j) C ηU)
    (hbad : ¬ (Summable fun z : Site 4 => Gc z ^ 2) → InfVol4BlockBadWeight5 adL Good η')
    (hmix : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4BallInterMixing adT (fun _ j => adOut j) adSubM (fun _ j i => adSubR j i) c₁ ε₁ δm)
    (hcl : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4InterClusterTwoCrossings2 adT (fun _ j => adOut j) adSubM
        (fun _ j i => adSubR j i) θD') :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop :=
  adc_4d_block_wick_two_branch_summed5 hc hC hc₁ hc₁₁ hηL hηU hη' hηLt hηUt hη't
    (fun R i => δm R i + (θD' R i + κ R i) / τ R i) (fun R i => ε₁ R i + τ R i)
    (fun R i => add_nonneg (hδm R i) (div_nonneg (add_nonneg (hθD' R i) (hκ0 R i)) (hτ R i).le))
    (fun R i => add_nonneg (hε₁ R i) (hτ R i).le) hsumt hlow hup hbad
    fun hS => goodBall_of_mixing_interExtra hτ (hmix hS)
      (interExtra2_of_cluster hC₀ hIR hr hκ (hcl hS))

end Exterior

end Triviality
end Ising
end StatMech
