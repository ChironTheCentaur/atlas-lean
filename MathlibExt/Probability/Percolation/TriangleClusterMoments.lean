/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.AizenmanNewmanTriangle
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.RingTheory.Binomial

/-!
# Cluster moments under the triangle condition

This file proves the Aizenman–Newman tree-graph bound on all cluster moments, the matching
critical upper bounds under the triangle condition, and the gap exponent `Δ = 2` from one named
second-moment lower bound.

## i. Overview

The `k`-th moment of the cluster of the origin is
`E_p[|C|^k] = ∑_{x ∈ (ℤ^d)^k} ℙ_p(0 ↔ x_1, …, 0 ↔ x_k)` (`tcm_moment`, and
`tcm_moment_eq_lintegral` for the expectation form with `|C| = tcm_clusterSize`).

**Root split** (sections A, C). If `o` is joined to the points `x_i`, `i ∈ {i₀} ∪ J`, `J ≠ ∅`, then
some `z` and `T ⊊ J` have `{o ↔ z} □ ({z ↔ x_i, i ∈ {i₀} ∪ T} □ {z ↔ x_i, i ∈ J \ T})`. The
witness is built one point at a time (`tcm_split_insert`): an open path from the new point to the
current witness first hits it either on the path `o → z` (the hit becomes the new branch point,
`tcm_graft`) or in one of the two groups (the point joins that group).

**BK and the box limit** (sections C, D). The three-event BK inequality in a finite box and the
exhaustion of `ℤ^d` by boxes give `tcm_rootSplit_bound`:
`ℙ(o ↔ x_i ∀ i) ≤ ∑_z ∑_{T ⊊ J} τ(o, z) ℙ(z ↔ x_i, i ∈ {i₀} ∪ T) ℙ(z ↔ x_i, i ∈ J \ T)`.

**Induction** (sections B, E, F). Summing over the `x_i` factorises along the split
(`tcm_tsum_factor`), and `∑_z τ(o, z) = χ` by translation invariance, so the coefficients obey the
recursion of rooted binary trees; `tcm_doubleFactorial_split` (Chu–Vandermonde at `±1/2`) closes it:
`∑_{t < m} C(m, t) (2t - 1)‼ (2(m - t) - 3)‼ = (2m - 1)‼`.

## ii. Key results

- `tcm_moment_le` : **rung 1**, `E_p[|C|^k] ≤ (2k - 3)‼ χ(p)^{2k - 1}` for every `d`, `p` and
  `k`, with no hypothesis (values in `[0, ∞]`)
- `tcm_moment_le_chi`, `tcm_moment_lt_top` : the same with the real `χ` below `p_c`; all moments
  are finite there
- `tcm_moment_le_of_triangle` : **rung 2**, under `∇(p_c) < ∞` alone,
  `E_p[|C|^k] ≤ (2k - 3)‼ (c (p_c - p))^{-(2k - 1)}` near `p_c`
- `tcm_moment_sq_le` : log-convexity `E[|C|^{k+1}]² ≤ E[|C|^k] E[|C|^{k+2}]`, no hypothesis
- `tcm_moment_ratio_ge`, `tcm_moment_ge_pow` : a lower bound on `E[|C|²] / E[|C|]` propagates to
  every ratio `E[|C|^{k+2}] / E[|C|^{k+1}]`
- `tcm_SecondMomentLowerBound` : **named Prop**, `E_p[|C|²] ≥ c χ(p)³` near `p_c` under the
  triangle condition (Aizenman–Newman 1984, Nguyen 1987); **not proved here**
- `tcm_moment_ge_of_secondMoment` : from it, `E_p[|C|^{k+1}] ≥ c^k χ^{2k+1}`
- `tcm_gap_eq_two` : **rung 3**, `Δ = 2` for `d ≥ 2` from the triangle condition and
  `tcm_SecondMomentLowerBound`:
  `c₁ (p_c - p)^{-2} E[|C|^{k+1}] ≤ E[|C|^{k+2}] ≤ c₂ (p_c - p)^{-2} E[|C|^{k+1}]`

Supporting results: `tcm_split_exists` (root split in any graph), `tcm_rootSplit_subset`,
`tcm_rootSplit_finset` (BK in a box), `tcm_tsum_groupConn_le` (the bound for any finite index type).

## iii. References

- M. Aizenman, C. M. Newman, *Tree graph inequalities and critical behavior in percolation models*,
  J. Stat. Phys. 36 (1984) 107–143
- B. G. Nguyen, *Gap exponents for percolation processes with triangle condition*, J. Stat. Phys.
  49 (1987) 235–243
- M. Heydenreich, R. van der Hofstad, *Progress in high-dimensional percolation and random
  graphs*, Springer (2017), Chapter 4
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Nat

namespace StatMech

namespace Percolation

open StatMech.Lattice

/-! ## A. Root splits in a graph -/

section RootSplit

variable {V : Type*} {G : SimpleGraph V}

/-- The vertices touched by a set of edges. -/
def tcm_verts (K : Set (Sym2 V)) : Set V := {v | ∃ e ∈ K, v ∈ e}

/-- Reachability using only the edges in `K`. -/
def tcm_Reach (K : Set (Sym2 V)) (a b : V) : Prop := (SimpleGraph.fromEdgeSet K).Reachable a b

theorem tcm_Reach.refl (K : Set (Sym2 V)) (a : V) : tcm_Reach K a a := SimpleGraph.Reachable.refl a

theorem tcm_Reach.trans {K : Set (Sym2 V)} {a b c : V} (h1 : tcm_Reach K a b)
    (h2 : tcm_Reach K b c) : tcm_Reach K a c := SimpleGraph.Reachable.trans h1 h2

theorem tcm_Reach.symm {K : Set (Sym2 V)} {a b : V} (h : tcm_Reach K a b) : tcm_Reach K b a :=
  SimpleGraph.Reachable.symm h

theorem tcm_Reach.mono {K K' : Set (Sym2 V)} (hK : K ⊆ K') {a b : V} (h : tcm_Reach K a b) :
    tcm_Reach K' a b :=
  SimpleGraph.Reachable.mono (SimpleGraph.fromEdgeSet_mono hK) h

/-- A walk reaches each vertex of its support along its own edges. -/
theorem tcm_Reach_walk : ∀ {a b : V} (r : G.Walk a b), ∀ v ∈ r.support,
    tcm_Reach {e | e ∈ r.edges} a v
  | _, _, .nil, v, hv => by
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv; subst hv
      exact tcm_Reach.refl _ _
  | a, _, .cons (v := c) hadj r, v, hv => by
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact tcm_Reach.refl _ _
      · have h1 : tcm_Reach {e | e ∈ (SimpleGraph.Walk.cons hadj r).edges} a c := by
          refine SimpleGraph.Adj.reachable ?_
          rw [SimpleGraph.fromEdgeSet_adj]
          exact ⟨by simp, hadj.ne⟩
        refine h1.trans ((tcm_Reach_walk r v hv).mono ?_)
        intro e he
        simp only [Set.mem_ofPred_eq, SimpleGraph.Walk.edges_cons, List.mem_cons] at he ⊢
        exact Or.inr he

theorem tcm_verts_walk {a b : V} (r : G.Walk a b) :
    tcm_verts {e | e ∈ r.edges} ⊆ {v | v ∈ r.support} := by
  rintro v ⟨e, he, hv⟩
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv
  exact r.fst_mem_support_of_mem_edges he

theorem tcm_walk_edges_subset {a b : V} (r : G.Walk a b) : {e | e ∈ r.edges} ⊆ G.edgeSet :=
  fun _ he => r.edges_subset_edgeSet he

theorem tcm_edge_verts {K : Set (Sym2 V)} {e : Sym2 V} (he : e ∈ K) {v : V} (hv : v ∈ e) :
    v ∈ tcm_verts K := ⟨e, he, hv⟩

/-- **First hit.** A walk ending in `H` has an initial walk ending at its first vertex in `H`;
every edge of that initial walk has an endpoint outside `H`. -/
theorem tcm_exists_hit (H : Set V) : ∀ {y w : V} (_q : G.Walk y w), w ∈ H →
    ∃ z ∈ H, ∃ r : G.Walk y z, ∀ e ∈ r.edges, ∃ v ∈ e, v ∉ H
  | _, _, .nil, hw => ⟨_, hw, .nil, by simp⟩
  | y, _, .cons (v := y') hadj q, hw => by
      by_cases hy : y ∈ H
      · exact ⟨y, hy, .nil, by simp⟩
      · obtain ⟨z, hz, r, hr⟩ := tcm_exists_hit H q hw
        refine ⟨z, hz, .cons hadj r, ?_⟩
        intro e he
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
        rcases he with rfl | he
        · exact ⟨y, Sym2.mem_mk_left _ _, hy⟩
        · exact hr e he

/-- An edge with an endpoint outside `H` is not in a set whose vertices lie in `H`. -/
theorem tcm_not_mem_of_verts {K : Set (Sym2 V)} {H : Set V} (hK : tcm_verts K ⊆ H)
    {e : Sym2 V} (he : ∃ v ∈ e, v ∉ H) : e ∉ K := fun heK => by
  obtain ⟨v, hv, hvH⟩ := he
  exact hvH (hK ⟨e, heK, hv⟩)

variable {ι : Type*} [DecidableEq ι]

/-- **Root split.** For `(o; x_i, i ∈ {i₀} ∪ J)` in `G`: a branch point `z`, a path `o → z`, and
two edge sets disjoint from the path and from each other, at `z`, the first reaching the points
of `{i₀} ∪ T` and the second those of `J \ T`, with `T ⊊ J`. -/
def tcm_Split [DecidableEq V] (G : SimpleGraph V) (o : V) (x : ι → V) (i₀ : ι) (J : Finset ι) :
    Prop :=
  ∃ z : V, ∃ T ⊆ J, T ≠ J ∧ ∃ p : G.Walk o z, p.IsPath ∧ ∃ K₁ K₂ : Set (Sym2 V),
    K₁ ⊆ G.edgeSet ∧ K₂ ⊆ G.edgeSet ∧
    Disjoint {e | e ∈ p.edges} K₁ ∧ Disjoint {e | e ∈ p.edges} K₂ ∧ Disjoint K₁ K₂ ∧
    (∀ v ∈ tcm_verts K₁, tcm_Reach K₁ z v) ∧ (∀ v ∈ tcm_verts K₂, tcm_Reach K₂ z v) ∧
    (∀ i ∈ insert i₀ T, tcm_Reach K₁ z (x i)) ∧ (∀ i ∈ J \ T, tcm_Reach K₂ z (x i))

theorem tcm_verts_union (K K' : Set (Sym2 V)) :
    tcm_verts (K ∪ K') = tcm_verts K ∪ tcm_verts K' := by
  ext v; simp only [tcm_verts, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨e, he | he, hv⟩
    · exact Or.inl ⟨e, he, hv⟩
    · exact Or.inr ⟨e, he, hv⟩
  · rintro (⟨e, he, hv⟩ | ⟨e, he, hv⟩)
    · exact ⟨e, Or.inl he, hv⟩
    · exact ⟨e, Or.inr he, hv⟩

/-- **Graft at the path.** If the new point's first-hit walk lands on the path `o → z` at `w`,
then `w` is the new branch point: the old points hang off the rest of the path and `K`, the
new point off the walk. -/
theorem tcm_graft [DecidableEq V] {o z w : V} {x : ι → V} {i₀ j : ι} {J : Finset ι} (p : G.Walk o z)
    (hp : p.IsPath) (K : Set (Sym2 V)) (hKG : K ⊆ G.edgeSet)
    (hpK : Disjoint {e | e ∈ p.edges} K) (hKv : ∀ v ∈ tcm_verts K, tcm_Reach K z v)
    (hKx : ∀ i ∈ insert i₀ J, tcm_Reach K z (x i)) (hj : j ∉ insert i₀ J)
    (hw : w ∈ p.support) (r : G.Walk (x j) w)
    (hr : ∀ e ∈ r.edges, ∃ v ∈ e, v ∉ ({v | v ∈ p.support} ∪ tcm_verts K)) :
    tcm_Split G o x i₀ (insert j J) := by
  classical
  have hjJ : j ∉ J := fun h => hj (Finset.mem_insert_of_mem h)
  set p₁ := p.takeUntil w hw
  set p₂ := p.dropUntil w hw
  have hsplit : p.edges = p₁.edges ++ p₂.edges := by
    rw [← SimpleGraph.Walk.edges_append, SimpleGraph.Walk.take_spec]
  have hnd := hp.edges_nodup
  rw [hsplit, List.nodup_append] at hnd
  have h12 : Disjoint {e | e ∈ p₁.edges} {e | e ∈ p₂.edges} :=
    Set.disjoint_left.mpr fun e he he' => hnd.2.2 e he e he' rfl
  have hp1 : {e | e ∈ p₁.edges} ⊆ {e | e ∈ p.edges} := fun e he => by
    simp only [Set.mem_ofPred_eq, hsplit, List.mem_append] at he ⊢; exact Or.inl he
  have hp2 : {e | e ∈ p₂.edges} ⊆ {e | e ∈ p.edges} := fun e he => by
    simp only [Set.mem_ofPred_eq, hsplit, List.mem_append] at he ⊢; exact Or.inr he
  set H := {v | v ∈ p.support} ∪ tcm_verts K
  have hpH : tcm_verts {e | e ∈ p.edges} ⊆ H :=
    (tcm_verts_walk p).trans Set.subset_union_left
  have hKH : tcm_verts K ⊆ H := Set.subset_union_right
  have hrp : Disjoint {e | e ∈ p.edges} {e | e ∈ r.edges} :=
    Set.disjoint_right.mpr fun e he => tcm_not_mem_of_verts hpH (hr e he)
  have hrK : Disjoint K {e | e ∈ r.edges} :=
    Set.disjoint_right.mpr fun e he => tcm_not_mem_of_verts hKH (hr e he)
  have hwz : tcm_Reach {e | e ∈ p₂.edges} w z := tcm_Reach_walk p₂ z p₂.end_mem_support
  refine ⟨w, J, Finset.subset_insert _ _, fun h => hjJ (h ▸ Finset.mem_insert_self j J),
    p₁, hp.takeUntil hw, {e | e ∈ p₂.edges} ∪ K, {e | e ∈ r.edges},
    Set.union_subset (tcm_walk_edges_subset _) hKG, tcm_walk_edges_subset _,
    Set.disjoint_union_right.mpr ⟨h12, hpK.mono_left hp1⟩, hrp.mono_left hp1,
    Set.disjoint_union_left.mpr ⟨hrp.mono_left hp2, hrK⟩, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rw [tcm_verts_union] at hv
    rcases hv with hv | hv
    · exact (tcm_Reach_walk p₂ v (tcm_verts_walk p₂ hv)).mono Set.subset_union_left
    · exact (hwz.mono Set.subset_union_left).trans ((hKv v hv).mono Set.subset_union_right)
  · intro v hv
    have hrw : tcm_Reach {e | e ∈ r.edges} (x j) w := tcm_Reach_walk r w r.end_mem_support
    exact hrw.symm.trans (tcm_Reach_walk r v (tcm_verts_walk r hv))
  · intro i hi
    exact (hwz.mono Set.subset_union_left).trans ((hKx i hi).mono Set.subset_union_right)
  · intro i hi
    have hij : i = j := by
      rw [Finset.mem_sdiff, Finset.mem_insert] at hi
      rcases hi.1 with h | h
      · exact h
      · exact absurd h hi.2
    subst hij
    exact (tcm_Reach_walk r w r.end_mem_support).symm

/-- **Adding a point** to a root split. -/
theorem tcm_split_insert [DecidableEq V] {o : V} {x : ι → V} {i₀ j : ι} {J : Finset ι}
    (hS : tcm_Split G o x i₀ J) (hj : j ∉ insert i₀ J) (hoj : G.Reachable o (x j)) :
    tcm_Split G o x i₀ (insert j J) := by
  classical
  obtain ⟨z, T, hTJ, hTne, p, hp, K₁, K₂, hK₁G, hK₂G, hp₁, hp₂, h₁₂, hv₁, hv₂, hx₁, hx₂⟩ := hS
  have hjJ : j ∉ J := fun h => hj (Finset.mem_insert_of_mem h)
  set H := {v | v ∈ p.support} ∪ tcm_verts K₁ ∪ tcm_verts K₂ with hH
  obtain ⟨q⟩ := hoj.symm
  obtain ⟨w, hwH, r, hr⟩ := tcm_exists_hit H q (Set.mem_union_left _
    (Set.mem_union_left _ p.start_mem_support))
  have hpH : tcm_verts {e | e ∈ p.edges} ⊆ H :=
    (tcm_verts_walk p).trans (Set.subset_union_left.trans Set.subset_union_left)
  have hK₁H : tcm_verts K₁ ⊆ H := Set.subset_union_right.trans Set.subset_union_left
  have hK₂H : tcm_verts K₂ ⊆ H := Set.subset_union_right
  have hrp : Disjoint {e | e ∈ p.edges} {e | e ∈ r.edges} :=
    Set.disjoint_right.mpr fun e he => tcm_not_mem_of_verts hpH (hr e he)
  have hr₁ : Disjoint K₁ {e | e ∈ r.edges} :=
    Set.disjoint_right.mpr fun e he => tcm_not_mem_of_verts hK₁H (hr e he)
  have hr₂ : Disjoint K₂ {e | e ∈ r.edges} :=
    Set.disjoint_right.mpr fun e he => tcm_not_mem_of_verts hK₂H (hr e he)
  have hrw : tcm_Reach {e | e ∈ r.edges} w (x j) := (tcm_Reach_walk r w r.end_mem_support).symm
  have hrv : ∀ v ∈ tcm_verts {e | e ∈ r.edges}, tcm_Reach {e | e ∈ r.edges} w v := fun v hv =>
    hrw.trans (tcm_Reach_walk r v (tcm_verts_walk r hv))
  rcases hwH with (hwp | hw₁) | hw₂
  · -- the new point hangs off the path: graft there
    refine tcm_graft p hp (K₁ ∪ K₂) (Set.union_subset hK₁G hK₂G)
      (Set.disjoint_union_right.mpr ⟨hp₁, hp₂⟩) ?_ ?_ hj hwp r ?_
    · intro v hv
      rw [tcm_verts_union] at hv
      rcases hv with hv | hv
      · exact (hv₁ v hv).mono Set.subset_union_left
      · exact (hv₂ v hv).mono Set.subset_union_right
    · intro i hi
      by_cases hiT : i ∈ insert i₀ T
      · exact (hx₁ i hiT).mono Set.subset_union_left
      · refine (hx₂ i ?_).mono Set.subset_union_right
        rw [Finset.mem_insert, not_or] at hiT
        rw [Finset.mem_insert] at hi
        exact Finset.mem_sdiff.mpr ⟨hi.resolve_left hiT.1, hiT.2⟩
    · intro e he
      obtain ⟨v, hv, hvH⟩ := hr e he
      refine ⟨v, hv, fun h => hvH ?_⟩
      rcases h with h | h
      · exact Set.mem_union_left _ (Set.mem_union_left _ h)
      · rw [tcm_verts_union] at h
        rcases h with h | h
        · exact Set.mem_union_left _ (Set.mem_union_right _ h)
        · exact Set.mem_union_right _ h
  · -- the new point hangs off the first group
    obtain ⟨a, haJ, haT⟩ : ∃ a ∈ J, a ∉ T := by
      by_contra h
      push Not at h
      exact hTne (Finset.Subset.antisymm hTJ h)
    have hzw : tcm_Reach K₁ z w := hv₁ w hw₁
    refine ⟨z, insert j T, Finset.insert_subset_insert _ hTJ, fun h => ?_, p, hp,
      K₁ ∪ {e | e ∈ r.edges}, K₂, Set.union_subset hK₁G (tcm_walk_edges_subset r), hK₂G,
      Set.disjoint_union_right.mpr ⟨hp₁, hrp⟩, hp₂,
      Set.disjoint_union_left.mpr ⟨h₁₂, hr₂.symm⟩, ?_, hv₂, ?_, ?_⟩
    · have : a ∈ insert j T := h ▸ Finset.mem_insert_of_mem haJ
      rw [Finset.mem_insert] at this
      rcases this with rfl | h'
      · exact hjJ haJ
      · exact haT h'
    · intro v hv
      rw [tcm_verts_union] at hv
      rcases hv with hv | hv
      · exact (hv₁ v hv).mono Set.subset_union_left
      · exact (hzw.mono Set.subset_union_left).trans ((hrv v hv).mono Set.subset_union_right)
    · intro i hi
      rw [Finset.mem_insert, Finset.mem_insert] at hi
      rcases hi with rfl | rfl | hi
      · exact (hx₁ _ (Finset.mem_insert_self _ _)).mono Set.subset_union_left
      · exact (hzw.mono Set.subset_union_left).trans (hrw.mono Set.subset_union_right)
      · exact (hx₁ i (Finset.mem_insert_of_mem hi)).mono Set.subset_union_left
    · intro i hi
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, not_or] at hi
      exact hx₂ i (Finset.mem_sdiff.mpr ⟨hi.1.resolve_left hi.2.1, hi.2.2⟩)
  · -- the new point hangs off the second group
    have hzw : tcm_Reach K₂ z w := hv₂ w hw₂
    refine ⟨z, T, hTJ.trans (Finset.subset_insert _ _), fun h => hjJ (hTJ (h ▸
      Finset.mem_insert_self j J)), p, hp, K₁, K₂ ∪ {e | e ∈ r.edges}, hK₁G,
      Set.union_subset hK₂G (tcm_walk_edges_subset r), hp₁,
      Set.disjoint_union_right.mpr ⟨hp₂, hrp⟩,
      Set.disjoint_union_right.mpr ⟨h₁₂, hr₁⟩, hv₁, ?_, hx₁, ?_⟩
    · intro v hv
      rw [tcm_verts_union] at hv
      rcases hv with hv | hv
      · exact (hv₂ v hv).mono Set.subset_union_left
      · exact (hzw.mono Set.subset_union_left).trans ((hrv v hv).mono Set.subset_union_right)
    · intro i hi
      rw [Finset.mem_sdiff, Finset.mem_insert] at hi
      rcases hi.1 with rfl | h
      · exact (hzw.mono Set.subset_union_left).trans (hrw.mono Set.subset_union_right)
      · exact (hx₂ i (Finset.mem_sdiff.mpr ⟨h, hi.2⟩)).mono Set.subset_union_left

/-- **The root split exists** for `o` connected to the points of `{i₀} ∪ J`, `J ≠ ∅`, `i₀ ∉ J`. -/
theorem tcm_split_exists [DecidableEq V] {o : V} {x : ι → V} {i₀ : ι} {J : Finset ι}
    (hJ : J.Nonempty) (hi₀ : i₀ ∉ J) (hx : ∀ i ∈ insert i₀ J, G.Reachable o (x i)) :
    tcm_Split G o x i₀ J := by
  classical
  induction hJ using Finset.Nonempty.cons_induction with
  | singleton j =>
    have hj0 : j ≠ i₀ := fun h => hi₀ (h ▸ Finset.mem_singleton_self j)
    obtain ⟨w0⟩ := hx i₀ (Finset.mem_insert_self _ _)
    set p := w0.toPath
    obtain ⟨q⟩ := (hx j (by simp)).symm
    obtain ⟨w, hwH, r, hr⟩ := tcm_exists_hit ({v | v ∈ p.1.support} ∪ tcm_verts ∅) q
      (Set.mem_union_left _ p.1.start_mem_support)
    have hw : w ∈ p.1.support := by
      rcases hwH with h | ⟨e, he, _⟩
      · exact h
      · exact absurd he (Set.notMem_empty e)
    have := tcm_graft (x := x) (i₀ := i₀) (j := j) (J := ∅) p.1 p.2 ∅ (Set.empty_subset _)
      (Set.disjoint_empty _) (fun v ⟨e, he, _⟩ => absurd he (Set.notMem_empty e))
      (fun i hi => by
        rw [Finset.insert_empty, Finset.mem_singleton] at hi; subst hi; exact tcm_Reach.refl _ _)
      (by simp [hj0]) hw r hr
    simpa using this
  | cons j J hjJ hJne ih =>
    rw [Finset.cons_eq_insert] at hi₀ hx ⊢
    have hi₀J : i₀ ∉ J := fun h => hi₀ (Finset.mem_insert_of_mem h)
    have hj0 : j ≠ i₀ := fun h => hi₀ (h ▸ Finset.mem_insert_self j J)
    refine tcm_split_insert (ih hi₀J fun i hi => hx i ?_) ?_ (hx j ?_)
    · rw [Finset.mem_insert] at hi ⊢
      rcases hi with rfl | hi
      · exact Or.inl rfl
      · exact Or.inr (Finset.mem_insert_of_mem hi)
    · rw [Finset.mem_insert, not_or]; exact ⟨hj0, hjJ⟩
    · simp


end RootSplit

/-! ## B. A double-factorial identity -/

section Count

open Polynomial Finset

theorem tcm_desc_neg_half (t : ℕ) :
    (descPochhammer ℤ t).smeval (-1 / 2 : ℚ) = (-1) ^ t * ((2 * t - 1)‼ : ℕ) / 2 ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [descPochhammer_succ_right, smeval_mul, smeval_sub, smeval_X, smeval_natCast, ih]
    simp only [pow_one, pow_zero]
    have h : (2 * (t + 1) - 1) = (2 * t - 1) + 2 ∨ t = 0 := by omega
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · norm_num
    · have : 2 * (t + 1) - 1 = (2 * t - 1) + 2 := by omega
      rw [this, Nat.doubleFactorial_add_two]
      have h2 : ((2 * t - 1 + 2 : ℕ) : ℚ) = 2 * t + 1 := by
        rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
      push_cast [h2]
      field_simp
      ring

theorem tcm_desc_half (s : ℕ) :
    (descPochhammer ℤ (s + 1)).smeval (1 / 2 : ℚ) =
      (-1) ^ s * ((2 * s - 1)‼ : ℕ) / 2 ^ (s + 1) := by
  induction s with
  | zero => simp [descPochhammer_one, smeval_X]
  | succ s ih =>
    rw [descPochhammer_succ_right, smeval_mul, smeval_sub, smeval_X, smeval_natCast, ih]
    simp only [pow_one, pow_zero]
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · norm_num
    · have : 2 * (s + 1) - 1 = (2 * s - 1) + 2 := by omega
      rw [this, Nat.doubleFactorial_add_two]
      have h2 : ((2 * s - 1 + 2 : ℕ) : ℚ) = 2 * s + 1 := by
        rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
      push_cast [h2]
      field_simp
      ring

/-- `∑_{t < m} C(m,t) (2t-1)‼ (2(m-t)-3)‼ = (2m-1)‼` for `m ≥ 1`. -/
theorem tcm_doubleFactorial_split (m : ℕ) (hm : 1 ≤ m) :
    ∑ t ∈ range m, m.choose t * ((2 * t - 1)‼ * (2 * (m - t) - 3)‼) = (2 * m - 1)‼ := by
  have hV := Ring.descPochhammer_smeval_add (R := ℚ) (r := -1 / 2) (s := 1 / 2) m (Commute.all _ _)
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h0 : (descPochhammer ℤ (k + 1)).smeval ((-1 / 2 : ℚ) + 1 / 2) = 0 := by
    rw [descPochhammer_succ_left, smeval_mul, smeval_X]; norm_num
  rw [h0, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ] at hV
  have key : ∀ t ∈ range (k + 1), ((k + 1).choose t : ℚ) *
      ((descPochhammer ℤ t).smeval (-1 / 2 : ℚ) *
        (descPochhammer ℤ (k + 1 - t)).smeval (1 / 2 : ℚ)) =
      (-1) ^ k / 2 ^ (k + 1) *
        (((k + 1).choose t * ((2 * t - 1)‼ * (2 * (k + 1 - t) - 3)‼) : ℕ) : ℚ) := by
    intro t ht
    have ht' : t < k + 1 := Finset.mem_range.mp ht
    have hs : k + 1 - t = (k - t) + 1 := by omega
    rw [hs, tcm_desc_neg_half, tcm_desc_half,
      show 2 * (k - t + 1) - 3 = 2 * (k - t) - 1 by omega]
    have hpow : (2 : ℚ) ^ (k + 1) = 2 ^ t * 2 ^ (k - t + 1) := by
      rw [← pow_add]; congr 1; omega
    have hsgn : ((-1 : ℚ)) ^ k = (-1) ^ t * (-1) ^ (k - t) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, hsgn]
    push_cast
    field_simp
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum, tcm_desc_neg_half, Nat.sub_self,
    descPochhammer_zero, smeval_one, Nat.choose_self] at hV
  simp only [pow_zero, one_smul, Nat.cast_one, one_mul, mul_one] at hV
  have h2 : ((2 : ℚ)) ^ (k + 1) ≠ 0 := by positivity
  have hfinal : ((∑ t ∈ range (k + 1), (k + 1).choose t * ((2 * t - 1)‼ *
      (2 * (k + 1 - t) - 3)‼) : ℕ) : ℚ) = ((2 * (k + 1) - 1)‼ : ℕ) := by
    have := hV
    rw [pow_succ (-1 : ℚ) k] at this
    field_simp at this
    push_cast at this ⊢
    have hne : ((-1 : ℚ)) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [zero_mul, eq_comm, mul_eq_zero] at this
    rcases this with h | h
    · exact absurd h hne
    · linarith
  exact_mod_cast hfinal

end Count

/-! ## C. Multi-point events and the root-split inclusion -/

section Events

variable {d : ℕ} {ι : Type*}

/-- `{z ↔ x_i inside S for every i ∈ A}`. -/
def tcm_groupWithin (d : ℕ) (S : Set (Site d)) (z : Site d) (x : ι → Site d) (A : Finset ι) :
    Set (ConfigSpace (Sym2 (Site d))) :=
  {ω | ∀ i ∈ A, ω ∈ withinConnEvent d S z (x i)}

/-- `{z ↔ x_i for every i ∈ A}`: all the points `x_i`, `i ∈ A`, lie in the open cluster of `z`. -/
def tcm_groupConn (d : ℕ) (z : Site d) (x : ι → Site d) (A : Finset ι) :
    Set (ConfigSpace (Sym2 (Site d))) :=
  {ω | ∀ i ∈ A, Connected d ω z (x i)}

theorem tcm_groupWithin_dependsOn (S : Finset (Site d)) (z : Site d) (x : ι → Site d)
    (A : Finset ι) :
    DependsOn (tcm_groupWithin d (S : Set (Site d)) z x A)
      (edgesWithinFinset S : Set (Sym2 (Site d))) := fun ω ω' hag =>
  forall₂_congr fun i _ => withinConnEvent_dependsOn S z (x i) ω ω' hag

theorem tcm_groupWithin_isIncreasing (S : Set (Site d)) (z : Site d) (x : ι → Site d)
    (A : Finset ι) : IsIncreasing (tcm_groupWithin d S z x A) :=
  fun _ _ hle h i hi => isIncreasing_withinConnEvent S z (x i) hle (h i hi)

theorem tcm_groupWithin_subset (S : Set (Site d)) (z : Site d) (x : ι → Site d)
    (A : Finset ι) : tcm_groupWithin d S z x A ⊆ tcm_groupConn d z x A :=
  fun _ h i hi => let ⟨_, _, hc⟩ := h i hi; ConnectedWithin.connected hc

theorem tcm_occursOn_transfer {A : Set (ConfigSpace (Sym2 (Site d)))}
    {K K' : Set (Sym2 (Site d))} {ω ω' : ConfigSpace (Sym2 (Site d))} (h : OccursOn A K ω)
    (hK : K ⊆ K') (hag : agreeOn K' ω ω') : OccursOn A K ω' := fun ω'' h'' =>
  h ω'' (agreeOn_trans (agreeOn_mono hK hag) h'')

/-- Reachability along edges of `K` inside the open graph on `S` makes `{a ↔ b inside S}` occur
on the lattice edges of `K`. -/
theorem tcm_occursOn_reach {S : Set (Site d)} {ω : ConfigSpace (Sym2 (Site d))}
    {K : Set (Sym2 S)} (hK : K ⊆ (openSubgraphInduce d ω S).edgeSet) {a b : S}
    (h : tcm_Reach K a b) :
    OccursOn (withinConnEvent d S a b) (Sym2.map Subtype.val '' K) ω := by
  obtain ⟨w⟩ := h
  have hle : SimpleGraph.fromEdgeSet K ≤ openSubgraphInduce d ω S := fun u v huv => by
    rw [SimpleGraph.fromEdgeSet_adj] at huv
    exact hK huv.1
  refine OccursOn.mono (anT_occursOn_walk (w.mapLe hle)) ?_
  rintro e ⟨f, hf, rfl⟩
  rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at hf
  have := w.edges_subset_edgeSet hf
  rw [SimpleGraph.edgeSet_fromEdgeSet] at this
  exact ⟨f, this.1, rfl⟩

theorem tcm_walkEdges_eq {S : Set (Site d)} {ω : ConfigSpace (Sym2 (Site d))} {a b : S}
    (w : (openSubgraphInduce d ω S).Walk a b) :
    anT_walkEdges w = Sym2.map Subtype.val '' {e | e ∈ w.edges} := by
  ext e; simp [anT_walkEdges]

theorem tcm_map_val_injective (S : Set (Site d)) :
    Function.Injective (Sym2.map (Subtype.val : S → Site d)) :=
  Sym2.map.injective Subtype.val_injective

variable [DecidableEq ι]

/-- **Root-split inclusion** inside `S`: if `o` is joined to the points of `{i₀} ∪ J` inside `S`
(`J ≠ ∅`, `i₀ ∉ J`), then for some `z ∈ S` and `T ⊊ J`,
`{o ↔ z} □ ({z ↔ x_i, i ∈ {i₀} ∪ T} □ {z ↔ x_i, i ∈ J \ T})`, all inside `S`. -/
theorem tcm_rootSplit_subset (S : Set (Site d)) (o : Site d) (x : ι → Site d) (i₀ : ι)
    {J : Finset ι} (hJ : J.Nonempty) (hi₀ : i₀ ∉ J) :
    tcm_groupWithin d S o x (insert i₀ J) ⊆
      ⋃ z ∈ S, ⋃ T ∈ J.powerset.filter (· ≠ J),
        disjointOccurrence (withinConnEvent d S o z)
          (disjointOccurrence (tcm_groupWithin d S z x (insert i₀ T))
            (tcm_groupWithin d S z x (J \ T))) := by
  classical
  intro ω hω
  obtain ⟨ho, -, -⟩ := hω i₀ (Finset.mem_insert_self _ _)
  set xs : ι → S := fun i => if h : x i ∈ S then ⟨x i, h⟩ else ⟨o, ho⟩ with hxs
  have hxsv : ∀ i ∈ insert i₀ J, ((xs i : S) : Site d) = x i := fun i hi => by
    obtain ⟨-, hxi, -⟩ := hω i hi
    simp [hxs, hxi]
  have hreach : ∀ i ∈ insert i₀ J,
      (openSubgraphInduce d ω S).Reachable ⟨o, ho⟩ (xs i) := fun i hi => by
    obtain ⟨_, hxi, hc⟩ := hω i hi
    have : xs i = ⟨x i, hxi⟩ := by simp [hxs, hxi]
    rw [this]; exact hc
  obtain ⟨z, T, hTJ, hTne, p, -, K₁, K₂, hK₁, hK₂, hp₁, hp₂, h₁₂, -, -, hx₁, hx₂⟩ :=
    tcm_split_exists (G := openSubgraphInduce d ω S) hJ hi₀ hreach
  simp only [Set.mem_iUnion]
  refine ⟨z, z.2, T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTJ, hTne⟩, ?_⟩
  have hinj := tcm_map_val_injective S
  set L₁ := Sym2.map Subtype.val '' K₁
  set L₂ := Sym2.map Subtype.val '' K₂
  have hoccA : ∀ (K : Set (Sym2 S)) (A : Finset ι), K ⊆ (openSubgraphInduce d ω S).edgeSet →
      A ⊆ insert i₀ J → (∀ i ∈ A, tcm_Reach K z (xs i)) →
      OccursOn (tcm_groupWithin d S z x A) (Sym2.map Subtype.val '' K) ω :=
    fun K A hK hA h ω' hag i hi => by
      have := tcm_occursOn_reach hK (h i hi) ω' hag
      rwa [hxsv i (hA hi)] at this
  refine ⟨anT_walkEdges p, L₁ ∪ L₂, ?_, anT_occursOn_walk p, ?_⟩
  · rw [tcm_walkEdges_eq, Set.disjoint_union_right, Set.disjoint_image_iff hinj,
      Set.disjoint_image_iff hinj]
    exact ⟨hp₁, hp₂⟩
  · intro ω' hag
    refine ⟨L₁, L₂, (Set.disjoint_image_iff hinj).mpr h₁₂,
      tcm_occursOn_transfer (hoccA K₁ _ hK₁ (Finset.insert_subset_insert _ hTJ) hx₁)
        Set.subset_union_left hag,
      tcm_occursOn_transfer (hoccA K₂ _ hK₂
        ((Finset.sdiff_subset).trans (Finset.subset_insert _ _)) hx₂)
        Set.subset_union_right hag⟩

/-- **Root-split bound in a finite set**, by the three-event BK inequality. -/
theorem tcm_rootSplit_finset (t : ℝ≥0) (ht : t ≤ 1) (S : Finset (Site d)) (o : Site d)
    (x : ι → Site d) (i₀ : ι) {J : Finset ι} (hJ : J.Nonempty) (hi₀ : i₀ ∉ J) :
    (bernoulliProductMeasure (E := Sym2 (Site d)) t ht).real
        (tcm_groupWithin d (S : Set (Site d)) o x (insert i₀ J)) ≤
      ∑ zT ∈ S ×ˢ J.powerset.filter (· ≠ J),
        (bernoulliProductMeasure (E := Sym2 (Site d)) t ht).real
          (withinConnEvent d (S : Set (Site d)) o zT.1) *
        (bernoulliProductMeasure (E := Sym2 (Site d)) t ht).real
          (tcm_groupWithin d (S : Set (Site d)) zT.1 x (insert i₀ zT.2)) *
        (bernoulliProductMeasure (E := Sym2 (Site d)) t ht).real
          (tcm_groupWithin d (S : Set (Site d)) zT.1 x (J \ zT.2)) := by
  classical
  refine ibk_criterion_of_finite_dependsOn (I := Site d × Finset ι) ht
    (S ×ˢ J.powerset.filter (· ≠ J)) (fun zT => withinConnEvent d (S : Set (Site d)) o zT.1)
    (fun zT => tcm_groupWithin d (S : Set (Site d)) zT.1 x (insert i₀ zT.2))
    (fun zT => tcm_groupWithin d (S : Set (Site d)) zT.1 x (J \ zT.2)) (edgesWithinFinset S)
    (fun zT _ => withinConnEvent_dependsOn S o zT.1)
    (fun zT _ => tcm_groupWithin_dependsOn S zT.1 x _)
    (fun zT _ => tcm_groupWithin_dependsOn S zT.1 x _)
    (fun zT _ => isIncreasing_withinConnEvent _ o zT.1)
    (fun zT _ => tcm_groupWithin_isIncreasing _ zT.1 x _)
    (fun zT _ => tcm_groupWithin_isIncreasing _ zT.1 x _) ?_
  refine (tcm_rootSplit_subset (S : Set (Site d)) o x i₀ hJ hi₀).trans ?_
  intro ω hω
  simp only [Set.mem_iUnion] at hω ⊢
  obtain ⟨z, hz, T, hT, h⟩ := hω
  exact ⟨(z, T), Finset.mem_product.mpr ⟨Finset.mem_coe.mp hz, hT⟩, h⟩

end Events

/-! ## D. Infinite volume -/

section Infinite

variable {d : ℕ} {ι : Type*}

/-- Finitely many connections all lie in one box. -/
theorem tcm_exists_box_group {ω : ConfigSpace (Sym2 (Site d))} {z : Site d} {x : ι → Site d}
    {A : Finset ι} (h : ω ∈ tcm_groupConn d z x A) :
    ∃ n, ω ∈ tcm_groupWithin d (box d n) z x A := by
  classical
  have : ∀ i ∈ A, ∃ n, ω ∈ withinConnEvent d (box d n) z (x i) := fun i hi =>
    tbr_exists_box (h i hi)
  choose! n hn using this
  exact ⟨A.sup n, fun i hi =>
    tbr_withinConnEvent_mono (box_mono d (Finset.le_sup hi)) _ _ (hn i hi)⟩

variable [DecidableEq ι]

/-- **The root-split bound.** For `J ≠ ∅` and `i₀ ∉ J`,
`ℙ(o ↔ x_i ∀ i ∈ {i₀} ∪ J) ≤ ∑_z ∑_{T ⊊ J} τ(o, z) ℙ(z ↔ x_i ∀ i ∈ {i₀} ∪ T)
  ℙ(z ↔ x_i ∀ i ∈ J \ T)`. -/
theorem tcm_rootSplit_bound (t : ℝ≥0) (ht : t ≤ 1) (o : Site d) (x : ι → Site d) (i₀ : ι)
    {J : Finset ι} (hJ : J.Nonempty) (hi₀ : i₀ ∉ J) :
    bernoulliProductMeasure (E := Sym2 (Site d)) t ht (tcm_groupConn d o x (insert i₀ J)) ≤
      ∑' z : Site d, ∑ T ∈ J.powerset.filter (· ≠ J),
        bernoulliProductMeasure (E := Sym2 (Site d)) t ht {ω | Connected d ω o z} *
        bernoulliProductMeasure (E := Sym2 (Site d)) t ht (tcm_groupConn d z x (insert i₀ T)) *
        bernoulliProductMeasure (E := Sym2 (Site d)) t ht (tcm_groupConn d z x (J \ T)) := by
  classical
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) t ht
  set A : ℕ → Set (ConfigSpace (Sym2 (Site d))) := fun n =>
    tcm_groupWithin d (boxFinset d n : Set (Site d)) o x (insert i₀ J)
  have hmono : Monotone A := fun m n hmn ω h i hi => by
    have hbox : (boxFinset d m : Set (Site d)) ⊆ (boxFinset d n : Set (Site d)) := by
      simp only [tbr_coe_boxFinset]; exact box_mono d hmn
    exact tbr_withinConnEvent_mono hbox _ _ (h i hi)
  have hU : (⋃ n, A n) = tcm_groupConn d o x (insert i₀ J) := by
    ext ω
    simp only [Set.mem_iUnion, A, tbr_coe_boxFinset]
    exact ⟨fun ⟨n, h⟩ => tcm_groupWithin_subset _ o x _ h, tcm_exists_box_group⟩
  have hR : ∀ X, ENNReal.ofReal (μ.real X) = μ X := fun X => ofReal_measureReal (measure_ne_top _ _)
  rw [← hU, hmono.measure_iUnion]
  refine iSup_le fun n => ?_
  have h0 : ∀ X, 0 ≤ μ.real X := fun _ => measureReal_nonneg
  calc μ (A n) = ENNReal.ofReal (μ.real (A n)) := (hR _).symm
    _ ≤ ENNReal.ofReal (∑ zT ∈ boxFinset d n ×ˢ J.powerset.filter (· ≠ J),
          μ.real (withinConnEvent d (boxFinset d n : Set (Site d)) o zT.1) *
          μ.real (tcm_groupWithin d (boxFinset d n : Set (Site d)) zT.1 x (insert i₀ zT.2)) *
          μ.real (tcm_groupWithin d (boxFinset d n : Set (Site d)) zT.1 x (J \ zT.2))) :=
        ENNReal.ofReal_le_ofReal (tcm_rootSplit_finset t ht _ o x i₀ hJ hi₀)
    _ = ∑ zT ∈ boxFinset d n ×ˢ J.powerset.filter (· ≠ J),
          μ (withinConnEvent d (boxFinset d n : Set (Site d)) o zT.1) *
          μ (tcm_groupWithin d (boxFinset d n : Set (Site d)) zT.1 x (insert i₀ zT.2)) *
          μ (tcm_groupWithin d (boxFinset d n : Set (Site d)) zT.1 x (J \ zT.2)) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_nonneg (mul_nonneg (h0 _) (h0 _)) (h0 _)]
        refine Finset.sum_congr rfl fun zT _ => ?_
        rw [ENNReal.ofReal_mul (mul_nonneg (h0 _) (h0 _)), ENNReal.ofReal_mul (h0 _), hR, hR, hR]
    _ ≤ ∑ zT ∈ boxFinset d n ×ˢ J.powerset.filter (· ≠ J),
          μ {ω | Connected d ω o zT.1} * μ (tcm_groupConn d zT.1 x (insert i₀ zT.2)) *
          μ (tcm_groupConn d zT.1 x (J \ zT.2)) := by
        refine Finset.sum_le_sum fun zT _ => mul_le_mul' (mul_le_mul' ?_ ?_) ?_
        · exact measure_mono fun ω ⟨_, _, hc⟩ => ConnectedWithin.connected hc
        · exact measure_mono (tcm_groupWithin_subset _ _ _ _)
        · exact measure_mono (tcm_groupWithin_subset _ _ _ _)
    _ = ∑ z ∈ boxFinset d n, ∑ T ∈ J.powerset.filter (· ≠ J),
          μ {ω | Connected d ω o z} * μ (tcm_groupConn d z x (insert i₀ T)) *
          μ (tcm_groupConn d z x (J \ T)) := Finset.sum_product _ _ _
    _ ≤ _ := sum_le_tsum _

end Infinite

/-! ## E. Moments -/

section Moments

variable {d : ℕ}

/-- Bond percolation on `ℤ^d` at real density `p`, read at `p.toNNReal` (the zero measure when
`p > 1`, matching `tri_conn`). -/
noncomputable def tcm_mu (d : ℕ) (p : ℝ) : Measure (ConfigSpace (Sym2 (Site d))) :=
  if hp : p.toNNReal ≤ 1 then bernoulliProductMeasure (E := Sym2 (Site d)) p.toNNReal hp else 0

/-- **The `k`-th cluster moment** `E_p[|C(0)|^k] = ∑_{x ∈ (ℤ^d)^k} ℙ_p(0 ↔ x_1, …, 0 ↔ x_k)`,
as an extended nonnegative real (see `tcm_moment_eq_lintegral` for the expectation form). -/
noncomputable def tcm_moment (d : ℕ) (p : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ∑' x : Fin k → Site d, tcm_mu d p (tcm_groupConn d (origin d) x Finset.univ)

/-- The susceptibility `χ(p) = ∑_x τ_p(0, x)` as an extended nonnegative real. -/
noncomputable def tcm_chiE (d : ℕ) (p : ℝ) : ℝ≥0∞ :=
  ∑' y : Site d, ENNReal.ofReal (tri_conn d p (origin d) y)

theorem tcm_mu_le_one (p : ℝ) (s : Set (ConfigSpace (Sym2 (Site d)))) : tcm_mu d p s ≤ 1 := by
  unfold tcm_mu
  split_ifs
  · exact prob_le_one
  · simp

theorem tcm_mu_conn (p : ℝ) (z y : Site d) :
    tcm_mu d p {ω | Connected d ω z y} = ENNReal.ofReal (tri_conn d p z y) := by
  unfold tcm_mu tri_conn
  split_ifs
  · exact (ofReal_measureReal (measure_ne_top _ _)).symm
  · simp

/-- `∑_y τ(z, y) = χ` for every `z`, by translation invariance. -/
theorem tcm_tsum_conn (p : ℝ) (z : Site d) :
    ∑' y, tcm_mu d p {ω | Connected d ω z y} = tcm_chiE d p := by
  simp_rw [tcm_mu_conn]
  have h : ∀ y, tri_conn d p z y = tri_conn d p (origin d) (y - z) := fun y => by
    rw [← anT_conn_add_add p (origin d) (y - z) z, sub_add_cancel]
    congr 1
    ext i; simp [origin]
  simp_rw [h]
  exact (Equiv.subRight z).tsum_eq fun y => ENNReal.ofReal (tri_conn d p (origin d) y)

/-- **Factorisation over a split of the indices.** -/
theorem tcm_tsum_factor {ι : Type*} [DecidableEq ι] [Fintype ι]
    (μ : Measure (ConfigSpace (Sym2 (Site d))))
    (w : Site d) (A : Finset ι) :
    ∑' x : ι → Site d, μ (tcm_groupConn d w x A) * μ (tcm_groupConn d w x (Finset.univ \ A)) =
      (∑' a : {i // i ∈ A} → Site d, μ (tcm_groupConn d w a Finset.univ)) *
        ∑' b : {i // i ∉ A} → Site d, μ (tcm_groupConn d w b Finset.univ) := by
  rw [← (Equiv.piEquivPiSubtypeProd (· ∈ A) fun _ => Site d).symm.tsum_eq, tsum_prod',
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun a => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun b => ?_
  congr 2
  · ext ω
    simp only [tcm_groupConn, Set.mem_ofPred_eq, Finset.mem_univ, forall_const,
      Equiv.piEquivPiSubtypeProd_symm_apply]
    constructor
    · intro h i
      simpa [i.2] using h i i.2
    · intro h i hi
      simpa [hi] using h ⟨i, hi⟩
  · ext ω
    simp only [tcm_groupConn, Set.mem_ofPred_eq, Finset.mem_univ, forall_const,
      Equiv.piEquivPiSubtypeProd_symm_apply, Finset.mem_sdiff, true_and]
    constructor
    · intro h i
      simpa [i.2] using h i i.2
    · intro h i hi
      simpa [hi] using h ⟨i, hi⟩

end Moments

/-! ## F. The tree-graph moment bound -/

section TreeGraph

variable {d : ℕ}

/-- The root-split recursion of the coefficients `(2n - 3)‼`: splitting `J ∪ {i₀}`, `|J| = m ≥ 1`,
into `{i₀} ∪ T` and `J \ T`, `T ⊊ J`. -/
theorem tcm_sum_split_card {ι : Type*} [DecidableEq ι] (J : Finset ι) (hJ : J.Nonempty) :
    ∑ T ∈ J.powerset.filter (· ≠ J),
        (2 * (T.card + 1) - 3)‼ * (2 * (J.card + 1 - (T.card + 1)) - 3)‼ =
      (2 * (J.card + 1) - 3)‼ := by
  classical
  set m := J.card with hm
  have hm1 : 1 ≤ m := Finset.card_pos.mpr hJ
  set f : ℕ → ℕ := fun t => (2 * (t + 1) - 3)‼ * (2 * (m + 1 - (t + 1)) - 3)‼ with hf
  have hall := Finset.sum_powerset_apply_card f (x := J)
  rw [← Finset.sum_filter_add_sum_filter_not J.powerset (· ≠ J)] at hall
  have hJJ : J.powerset.filter (fun T => ¬ T ≠ J) = {J} := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, not_not, Finset.mem_singleton]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ subset_rfl, h⟩⟩
  rw [hJJ, Finset.sum_singleton, ← hm, Finset.sum_range_succ, Nat.choose_self, one_smul] at hall
  have hlt := add_right_cancel hall
  change ∑ T ∈ J.powerset.filter (· ≠ J), f T.card = _
  rw [hlt]
  have h2 : (2 * (m + 1) - 3) = 2 * m - 1 := by omega
  rw [h2, ← tcm_doubleFactorial_split m hm1]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' : t < m := Finset.mem_range.mp ht
  rw [smul_eq_mul]
  change m.choose t * ((2 * (t + 1) - 3)‼ * (2 * (m + 1 - (t + 1)) - 3)‼) = _
  rw [show 2 * (t + 1) - 3 = 2 * t - 1 by omega,
    show 2 * (m + 1 - (t + 1)) - 3 = 2 * (m - t) - 3 by omega]

/-- **The tree-graph moment bound**, for every finite index type: for every `z`,
`∑_{x : ι → ℤ^d} ℙ(z ↔ x_i ∀ i) ≤ (2n - 3)‼ χ^{2n - 1}`, `n = |ι|`, by strong induction on `n`
through the root-split bound. -/
theorem tcm_tsum_groupConn_le (p : ℝ) : ∀ (n : ℕ) (ι : Type) [Fintype ι],
    Fintype.card ι = n → ∀ z : Site d,
      ∑' x : ι → Site d, tcm_mu d p (tcm_groupConn d z x Finset.univ) ≤
        ((2 * n - 3)‼ : ℝ≥0∞) * tcm_chiE d p ^ (2 * n - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ι _ hcard z
  classical
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
      rw [tsum_eq_single (fun i => isEmptyElim i) fun x hx =>
        absurd (Subsingleton.elim x _) hx]
      simpa using tcm_mu_le_one p _
    · obtain ⟨u⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp hcard
      let e := Equiv.funUnique ι (Site d)
      rw [← e.symm.tsum_eq]
      have : ∀ y, tcm_groupConn d z (e.symm y) Finset.univ = {ω | Connected d ω z y} := by
        intro y; ext ω
        simp [tcm_groupConn, e]
      simp_rw [this, tcm_tsum_conn]
      simp
  · -- the root split
    have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨i₀⟩ := hne
    set J := Finset.univ.erase i₀ with hJdef
    have hi₀ : i₀ ∉ J := Finset.notMem_erase _ _
    have hJcard : J.card = n - 1 := by
      rw [hJdef, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
    have hJ : J.Nonempty := Finset.card_pos.mp (by omega)
    have hunivJ : insert i₀ J = Finset.univ := Finset.insert_erase (Finset.mem_univ _)
    by_cases hp : p.toNNReal ≤ 1
    swap
    · simp [tcm_mu, hp]
    have hμ : tcm_mu d p = bernoulliProductMeasure (E := Sym2 (Site d)) p.toNNReal hp := by
      simp [tcm_mu, hp]
    -- complement of a part
    have hcomp : ∀ T ∈ J.powerset.filter (· ≠ J), J \ T = Finset.univ \ insert i₀ T := by
      intro T _
      ext i
      simp only [hJdef, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_insert, not_or, true_and]
    set χ := tcm_chiE d p
    set c : ℕ → ℝ≥0∞ := fun k => ((2 * k - 3)‼ : ℝ≥0∞) * χ ^ (2 * k - 1) with hc
    -- each part is smaller
    have hpart : ∀ T ∈ J.powerset.filter (· ≠ J), ∀ w : Site d,
        ∑' x : ι → Site d, tcm_mu d p (tcm_groupConn d w x (insert i₀ T)) *
            tcm_mu d p (tcm_groupConn d w x (J \ T)) ≤
          c (T.card + 1) * c (n - (T.card + 1)) := by
      intro T hT w
      have hTJ : T ⊆ J := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
      have hTne : T ≠ J := (Finset.mem_filter.mp hT).2
      have hTlt : T.card < J.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hTJ, hTne⟩)
      have hi₀T : i₀ ∉ T := fun h => hi₀ (hTJ h)
      have hA : (insert i₀ T).card = T.card + 1 := Finset.card_insert_of_notMem hi₀T
      rw [hcomp T hT, tcm_tsum_factor]
      refine mul_le_mul' ?_ ?_
      · refine ih (T.card + 1) (by omega) _ ?_ w
        rw [Fintype.card_coe, hA]
      · refine ih (n - (T.card + 1)) (by omega) _ ?_ w
        rw [Fintype.card_subtype_compl, Fintype.card_coe, hA, hcard]
    calc ∑' x : ι → Site d, tcm_mu d p (tcm_groupConn d z x Finset.univ)
        ≤ ∑' x : ι → Site d, ∑' w : Site d, ∑ T ∈ J.powerset.filter (· ≠ J),
            tcm_mu d p {ω | Connected d ω z w} *
              (tcm_mu d p (tcm_groupConn d w x (insert i₀ T)) *
                tcm_mu d p (tcm_groupConn d w x (J \ T))) := by
          refine tsum_le_tsum fun x => ?_
          rw [← hunivJ]
          have := tcm_rootSplit_bound (d := d) p.toNNReal hp z x i₀ hJ hi₀
          rw [← hμ] at this
          simpa only [mul_assoc] using this
      _ = ∑' w : Site d, ∑ T ∈ J.powerset.filter (· ≠ J),
            tcm_mu d p {ω | Connected d ω z w} *
              ∑' x : ι → Site d, tcm_mu d p (tcm_groupConn d w x (insert i₀ T)) *
                tcm_mu d p (tcm_groupConn d w x (J \ T)) := by
          rw [tsum_comm]
          refine tsum_congr fun w => ?_
          rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [ENNReal.tsum_mul_left]
      _ ≤ ∑' w : Site d, ∑ T ∈ J.powerset.filter (· ≠ J),
            tcm_mu d p {ω | Connected d ω z w} * (c (T.card + 1) * c (n - (T.card + 1))) :=
          tsum_le_tsum fun w => Finset.sum_le_sum fun T hT =>
            mul_le_mul_right (hpart T hT w) _
      _ = χ * ∑ T ∈ J.powerset.filter (· ≠ J), c (T.card + 1) * c (n - (T.card + 1)) := by
          simp_rw [← Finset.mul_sum]
          rw [ENNReal.tsum_mul_right, tcm_tsum_conn]
      _ = ((2 * n - 3)‼ : ℝ≥0∞) * χ ^ (2 * n - 1) := by
          have hterm : ∀ T ∈ J.powerset.filter (· ≠ J),
              χ * (c (T.card + 1) * c (n - (T.card + 1))) =
                (((2 * (T.card + 1) - 3)‼ * (2 * (J.card + 1 - (T.card + 1)) - 3)‼ : ℕ) :
                  ℝ≥0∞) * χ ^ (2 * n - 1) := by
            intro T hT
            have hTJ : T ⊆ J := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
            have hTne : T ≠ J := (Finset.mem_filter.mp hT).2
            have hTlt : T.card < J.card :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hTJ, hTne⟩)
            have hJn : J.card + 1 = n := by omega
            rw [hJn]
            simp only [hc]
            push_cast
            have hexp : 2 * n - 1 = 1 + (2 * (T.card + 1) - 1) + (2 * (n - (T.card + 1)) - 1) := by
              omega
            rw [hexp, pow_add, pow_add, pow_one]
            ring
          rw [Finset.mul_sum, Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Nat.cast_sum,
            tcm_sum_split_card J hJ, hJcard, show n - 1 + 1 = n by omega]

end TreeGraph

/-! ## G. Moments: the expectation form and the bounds -/

section MomentBounds

variable {d : ℕ}

/-- **The cluster size** `|C(0)| = ∑_y 1{0 ↔ y}` of the origin, in `[0, ∞]`. -/
noncomputable def tcm_clusterSize (d : ℕ) (ω : ConfigSpace (Sym2 (Site d))) : ℝ≥0∞ :=
  ∑' y : Site d, ({ω' | Connected d ω' (origin d) y}).indicator (fun _ => (1 : ℝ≥0∞)) ω

theorem tcm_tsum_pow {V : Type*} (f : V → ℝ≥0∞) :
    ∀ k : ℕ, (∑' y, f y) ^ k = ∑' x : Fin k → V, ∏ i, f (x i)
  | 0 => by
    rw [pow_zero, tsum_eq_single (fun i => Fin.elim0 i) fun x hx =>
      absurd (Subsingleton.elim x _) hx]
    simp
  | k + 1 => by
    rw [pow_succ, tcm_tsum_pow f k, ← (Fin.consEquiv fun _ => V).tsum_eq, tsum_prod',
      mul_comm, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun a => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun x => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

theorem tcm_measurableSet_groupConn {ι : Type*} [Countable ι] (z : Site d) (x : ι → Site d)
    (A : Finset ι) : MeasurableSet (tcm_groupConn d z x A) := by
  have : tcm_groupConn d z x A = ⋂ i ∈ A, {ω | Connected d ω z (x i)} := by
    ext ω; simp [tcm_groupConn]
  rw [this]
  exact MeasurableSet.biInter (Set.to_countable _) fun i _ => measurableSet_connected z (x i)

/-- **`tcm_moment` is the moment** `E_p[|C(0)|^k]`. -/
theorem tcm_moment_eq_lintegral (p : ℝ) (k : ℕ) :
    tcm_moment d p k = ∫⁻ ω, tcm_clusterSize d ω ^ k ∂(tcm_mu d p) := by
  classical
  simp_rw [tcm_clusterSize, tcm_tsum_pow]
  rw [lintegral_tsum fun x => ?_]
  · refine tsum_congr fun x => ?_
    have hprod : ∀ ω, ∏ i, ({ω' | Connected d ω' (origin d) (x i)}).indicator
        (fun _ => (1 : ℝ≥0∞)) ω =
        (tcm_groupConn d (origin d) x Finset.univ).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
      intro ω
      by_cases h : ω ∈ tcm_groupConn d (origin d) x Finset.univ
      · rw [Set.indicator_of_mem h]
        exact Finset.prod_eq_one fun i _ => Set.indicator_of_mem
          (show ω ∈ {ω' : ConfigSpace (Sym2 (Site d)) | Connected d ω' (origin d) (x i)} from
            h i (Finset.mem_univ i)) _
      · rw [Set.indicator_of_notMem h]
        simp only [tcm_groupConn, Set.mem_ofPred_eq, Finset.mem_univ, forall_const,
          not_forall] at h
        obtain ⟨i, hi⟩ := h
        exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem
          (show ω ∉ {ω' : ConfigSpace (Sym2 (Site d)) | Connected d ω' (origin d) (x i)} from hi) _)
    simp_rw [hprod]
    exact (lintegral_indicator_one (tcm_measurableSet_groupConn _ _ _)).symm
  · exact (Finset.measurable_prod _ fun i _ =>
      (measurable_const.indicator (measurableSet_connected _ _))).aemeasurable

theorem tcm_moment_one (p : ℝ) : tcm_moment d p 1 = tcm_chiE d p := by
  rw [tcm_moment, ← (Equiv.funUnique (Fin 1) (Site d)).symm.tsum_eq, ← tcm_tsum_conn p (origin d)]
  refine tsum_congr fun y => ?_
  congr 1
  ext ω
  simp [tcm_groupConn]

/-- **The tree-graph moment bound** (Aizenman–Newman 1984), with no hypothesis at all:
`E_p[|C|^k] ≤ (2k - 3)‼ χ(p)^{2k - 1}` for every `k`, every `d` and every `p`, in `[0, ∞]`. -/
theorem tcm_moment_le (p : ℝ) (k : ℕ) :
    tcm_moment d p k ≤ ((2 * k - 3)‼ : ℝ≥0∞) * tcm_chiE d p ^ (2 * k - 1) :=
  tcm_tsum_groupConn_le p k (Fin k) (Fintype.card_fin k) (origin d)

/-- Below `p_c`, `tcm_chiE` is the real susceptibility `tri_chi`. -/
theorem tcm_chiE_eq (hd : 0 < d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d) :
    tcm_chiE d p = ENNReal.ofReal (tri_chi d p) :=
  (ENNReal.ofReal_tsum_of_nonneg (fun x => tri_conn_nonneg d p _ x)
    (tri_summable_conn hd hp0 hp)).symm

/-- **Rung 1.** For `d ≥ 1` and `0 ≤ p < p_c`, `E_p[|C|^k] ≤ (2k - 3)‼ χ(p)^{2k - 1}`; in
particular every moment is finite. -/
theorem tcm_moment_le_chi (hd : 0 < d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d) (k : ℕ) :
    tcm_moment d p k ≤ ((2 * k - 3)‼ : ℝ≥0∞) * ENNReal.ofReal (tri_chi d p) ^ (2 * k - 1) := by
  rw [← tcm_chiE_eq hd hp0 hp]; exact tcm_moment_le p k

theorem tcm_moment_lt_top (hd : 0 < d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d) (k : ℕ) :
    tcm_moment d p k < ⊤ :=
  (tcm_moment_le_chi hd hp0 hp k).trans_lt (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
    (ENNReal.pow_lt_top ENNReal.ofReal_lt_top))

/-- **Rung 2: critical upper bounds.** Under the triangle condition `∇(p_c) < ∞` (`d ≥ 1`), there
are `c > 0` and `p₀ ∈ [0, p_c)` with `E_p[|C|^k] ≤ (2k - 3)‼ (c (p_c - p))^{-(2k - 1)}` for every
`k` and `p ∈ [p₀, p_c)`. Uses the Aizenman–Newman theorem proved in `AizenmanNewmanTriangle`. -/
theorem tcm_moment_le_of_triangle (hd : 0 < d) (hT : tri_TriangleCondition d) :
    ∃ c > 0, ∃ p₀ : ℝ, 0 ≤ p₀ ∧ p₀ < pc d ∧ ∀ (k : ℕ) (p : ℝ), p₀ ≤ p → p < pc d →
      tcm_moment d p k ≤
        ((2 * k - 3)‼ : ℝ≥0∞) * ENNReal.ofReal ((c * ((pc d : ℝ) - p))⁻¹) ^ (2 * k - 1) := by
  obtain ⟨c, hc, p₀, hp₀, hp₀c, hχ⟩ :=
    tri_chi_le_of_triangle hd (anT_aizenmanNewmanTheorem_uncond hd) hT
  refine ⟨c, hc, p₀, hp₀, hp₀c, fun k p hp hpc => (tcm_moment_le_chi hd (hp₀.trans hp) hpc k).trans
    (mul_le_mul_right (pow_le_pow_left₀ bot_le (ENNReal.ofReal_le_ofReal (hχ p hp hpc)) _) _)⟩

end MomentBounds

/-! ## H. Lower bounds and the gap exponent -/

section Gap

variable {d : ℕ}

theorem tcm_measurable_clusterSize : Measurable (tcm_clusterSize d) :=
  Measurable.tsum fun y => measurable_const.indicator (measurableSet_connected _ y)

/-- **Log-convexity of the moments** (Cauchy–Schwarz), with no hypothesis:
`E[|C|^{k+1}]² ≤ E[|C|^k] E[|C|^{k+2}]`. -/
theorem tcm_moment_sq_le (p : ℝ) (k : ℕ) :
    tcm_moment d p (k + 1) ^ 2 ≤ tcm_moment d p k * tcm_moment d p (k + 2) := by
  simp_rw [tcm_moment_eq_lintegral]
  set S := tcm_clusterSize d
  have hS : Measurable S := tcm_measurable_clusterSize
  have hfg : ∀ ω, S ω ^ ((k : ℝ) / 2) * S ω ^ (((k + 2 : ℕ) : ℝ) / 2) = S ω ^ (k + 1) := by
    intro ω
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity), ← ENNReal.rpow_natCast]
    congr 1; push_cast; ring
  have hsq : ∀ (ω) (m : ℕ), (S ω ^ ((m : ℝ) / 2)) ^ (2 : ℝ) = S ω ^ m := by
    intro ω m
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_natCast]
    congr 1; ring
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (tcm_mu d p) Real.HolderConjugate.two_two
    ((hS.pow_const ((k : ℝ) / 2)).aemeasurable)
    ((hS.pow_const (((k + 2 : ℕ) : ℝ) / 2)).aemeasurable)
  simp only [Pi.mul_apply, hfg, hsq] at hH
  have hhalf : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
    intro x; rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  calc (∫⁻ ω, S ω ^ (k + 1) ∂tcm_mu d p) ^ 2
      ≤ ((∫⁻ ω, S ω ^ k ∂tcm_mu d p) ^ (1 / 2 : ℝ) *
          (∫⁻ ω, S ω ^ (k + 2) ∂tcm_mu d p) ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ bot_le hH 2
    _ = _ := by rw [mul_pow, hhalf, hhalf]

theorem tcm_one_le_moment {p : ℝ} (hp : p.toNNReal ≤ 1) (k : ℕ) : 1 ≤ tcm_moment d p k := by
  have h : tcm_groupConn d (origin d) (fun _ : Fin k => origin d) Finset.univ = Set.univ := by
    ext ω; simp [tcm_groupConn, connected_refl]
  calc (1 : ℝ≥0∞) = tcm_mu d p (tcm_groupConn d (origin d) (fun _ : Fin k => origin d)
        Finset.univ) := by rw [h]; simp [tcm_mu, hp]
    _ ≤ tcm_moment d p k := le_tsum (fun x : Fin k → Site d =>
        tcm_mu d p (tcm_groupConn d (origin d) x Finset.univ)) _

/-- **From the second moment to all moments.** If all moments are finite and
`a E[|C|] ≤ E[|C|²]`, then `a E[|C|^{k+1}] ≤ E[|C|^{k+2}]` for every `k`, by log-convexity. -/
theorem tcm_moment_ratio_ge {p : ℝ} (hp : p.toNNReal ≤ 1) (hfin : ∀ k, tcm_moment d p k < ⊤)
    {a : ℝ≥0∞} (h2 : a * tcm_moment d p 1 ≤ tcm_moment d p 2) :
    ∀ k, a * tcm_moment d p (k + 1) ≤ tcm_moment d p (k + 2) := by
  intro k
  induction k with
  | zero => simpa using h2
  | succ k ih =>
    have h0 : tcm_moment d p (k + 1) ≠ 0 :=
      (lt_of_lt_of_le one_pos (tcm_one_le_moment hp _)).ne'
    have hsq := tcm_moment_sq_le (d := d) p (k + 1)
    rw [← ENNReal.mul_le_mul_iff_right h0 (hfin _).ne]
    calc tcm_moment d p (k + 1) * (a * tcm_moment d p (k + 1 + 1))
        = (a * tcm_moment d p (k + 1)) * tcm_moment d p (k + 2) := by ring
      _ ≤ tcm_moment d p (k + 2) * tcm_moment d p (k + 2) := mul_le_mul_left ih _
      _ = tcm_moment d p (k + 1 + 1) ^ 2 := by ring
      _ ≤ tcm_moment d p (k + 1) * tcm_moment d p (k + 1 + 2) := hsq

theorem tcm_moment_ge_pow {p : ℝ} (hp : p.toNNReal ≤ 1) (hfin : ∀ k, tcm_moment d p k < ⊤)
    {a : ℝ≥0∞} (h2 : a * tcm_moment d p 1 ≤ tcm_moment d p 2) :
    ∀ k, a ^ k * tcm_moment d p 1 ≤ tcm_moment d p (k + 1) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    calc a ^ (k + 1) * tcm_moment d p 1 = a * (a ^ k * tcm_moment d p 1) := by ring
      _ ≤ a * tcm_moment d p (k + 1) := mul_le_mul_right ih _
      _ ≤ tcm_moment d p (k + 2) := tcm_moment_ratio_ge hp hfin h2 k

/-- **The second-moment lower bound** `E_p[|C|²] ≥ c χ(p)³` near `p_c` under the triangle
condition: the lower half of the gap exponent `Δ = 2` (Aizenman–Newman 1984; B. G. Nguyen,
*Gap exponents for percolation processes with triangle condition*, J. Stat. Phys. 49 (1987)
235–243). A theorem in the literature, **not proved here**. -/
def tcm_SecondMomentLowerBound (d : ℕ) : Prop :=
  tri_TriangleCondition d → ∃ c > 0, ∃ p₀ : ℝ, 0 ≤ p₀ ∧ p₀ < pc d ∧ ∀ p : ℝ, p₀ ≤ p → p < pc d →
    ENNReal.ofReal (c * tri_chi d p ^ 3) ≤ tcm_moment d p 2

/-- **Rung 3, lower side.** From the second-moment lower bound: `E_p[|C|^{k+1}] ≥ c^k χ^{2k+1}` for
every `k`, near `p_c` (`d ≥ 1`). -/
theorem tcm_moment_ge_of_secondMoment (hd : 0 < d) (hS : tcm_SecondMomentLowerBound d)
    (hT : tri_TriangleCondition d) :
    ∃ c > 0, ∃ p₀ : ℝ, 0 ≤ p₀ ∧ p₀ < pc d ∧ ∀ (k : ℕ) (p : ℝ), p₀ ≤ p → p < pc d →
      ENNReal.ofReal (c ^ k * tri_chi d p ^ (2 * k + 1)) ≤ tcm_moment d p (k + 1) := by
  obtain ⟨c, hc, p₀, hp₀, hp₀c, h2⟩ := hS hT
  refine ⟨c, hc, p₀, hp₀, hp₀c, fun k p hp hpc => ?_⟩
  have hp0 : 0 ≤ p := hp₀.trans hp
  have hp1 : p.toNNReal ≤ 1 := by
    rw [Real.toNNReal_le_one]; exact hpc.le.trans (tri_pc_le_one d)
  have hχ0 : 0 ≤ tri_chi d p := (tri_chi_pos hd hp0 hpc).le
  have hm1 : tcm_moment d p 1 = ENNReal.ofReal (tri_chi d p) := by
    rw [tcm_moment_one, tcm_chiE_eq hd hp0 hpc]
  have ha : ENNReal.ofReal (c * tri_chi d p ^ 2) * tcm_moment d p 1 ≤ tcm_moment d p 2 := by
    rw [hm1, ← ENNReal.ofReal_mul (by positivity)]
    convert h2 p hp hpc using 2; ring
  have := tcm_moment_ge_pow hp1 (tcm_moment_lt_top hd hp0 hpc) ha k
  rw [hm1, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)] at this
  convert this using 2; ring

/-- **Rung 3: `Δ = 2`.** Under the triangle condition and the second-moment lower bound
(`d ≥ 2`), there is `p₀ < p_c` such that for every `k` there are `0 < c₁ ≤ c₂` with
`c₁ (p_c - p)^{-2} E[|C|^{k+1}] ≤ E[|C|^{k+2}] ≤ c₂ (p_c - p)^{-2} E[|C|^{k+1}]` on `[p₀, p_c)`:
each moment ratio grows like `(p_c - p)^{-Δ}` with `Δ = 2`. The upper side uses only the
triangle condition (rung 2) and the lower one; the lower side also uses `χ ≥ (2d (p_c - p))⁻¹`. -/
theorem tcm_gap_eq_two (hd : 2 ≤ d) (hT : tri_TriangleCondition d)
    (hS : tcm_SecondMomentLowerBound d) :
    ∃ p₀ : ℝ, 0 ≤ p₀ ∧ p₀ < pc d ∧ ∀ k : ℕ, ∃ c₁ > 0, ∃ c₂ > 0, ∀ p : ℝ, p₀ ≤ p → p < pc d →
      ENNReal.ofReal (c₁ / ((pc d : ℝ) - p) ^ 2) * tcm_moment d p (k + 1) ≤
          tcm_moment d p (k + 2) ∧
        tcm_moment d p (k + 2) ≤
          ENNReal.ofReal (c₂ / ((pc d : ℝ) - p) ^ 2) * tcm_moment d p (k + 1) := by
  have hd0 : 0 < d := by omega
  obtain ⟨c, hc, p₁, hp₁, hp₁c, hlow⟩ := hS hT
  obtain ⟨b, hb, p₂, hp₂, hp₂c, hup⟩ :=
    tri_chi_le_of_triangle hd0 (anT_aizenmanNewmanTheorem_uncond hd0) hT
  refine ⟨max p₁ p₂, le_max_of_le_left hp₁, max_lt hp₁c hp₂c, fun k => ?_⟩
  have hdpos : (0 : ℝ) < 2 * d := by positivity
  refine ⟨c / (2 * d) ^ 2, by positivity, (2 * k + 1)‼ / (c ^ k * b ^ 2), by positivity,
    fun p hp hpc => ⟨?_, ?_⟩⟩
  all_goals
    have hp0 : 0 ≤ p := hp₁.trans ((le_max_left _ _).trans hp)
    have hp1 : p.toNNReal ≤ 1 := by
      rw [Real.toNNReal_le_one]; exact hpc.le.trans (tri_pc_le_one d)
    have hδ : 0 < (pc d : ℝ) - p := sub_pos.mpr hpc
    have hχpos := tri_chi_pos hd0 hp0 hpc
    have hm1 : tcm_moment d p 1 = ENNReal.ofReal (tri_chi d p) := by
      rw [tcm_moment_one, tcm_chiE_eq hd0 hp0 hpc]
    have ha : ENNReal.ofReal (c * tri_chi d p ^ 2) * tcm_moment d p 1 ≤ tcm_moment d p 2 := by
      rw [hm1, ← ENNReal.ofReal_mul (by positivity)]
      convert hlow p ((le_max_left _ _).trans hp) hpc using 2; ring
  · -- lower side: `a E[|C|^{k+1}] ≤ E[|C|^{k+2}]` with `a = c χ² ≥ c (2d (p_c - p))^{-2}`
    refine le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
      (tcm_moment_ratio_ge hp1 (tcm_moment_lt_top hd0 hp0 hpc) ha k)
    have hχ := tri_chi_ge_of_russoBK hd (tri_russoBKBound hd0) hp0 hpc
    have h1 : (2 * (d : ℝ) * ((pc d : ℝ) - p))⁻¹ ^ 2 ≤ tri_chi d p ^ 2 :=
      pow_le_pow_left₀ (by positivity) hχ 2
    calc c / (2 * d) ^ 2 / ((pc d : ℝ) - p) ^ 2
        = c * (2 * (d : ℝ) * ((pc d : ℝ) - p))⁻¹ ^ 2 := by field_simp
      _ ≤ c * tri_chi d p ^ 2 := mul_le_mul_of_nonneg_left h1 hc.le
  · -- upper side: `E[|C|^{k+2}] ≤ (2k+1)‼ χ^{2k+3}` and `E[|C|^{k+1}] ≥ c^k χ^{2k+1}`
    have hlowk := tcm_moment_ge_pow hp1 (tcm_moment_lt_top hd0 hp0 hpc) ha k
    rw [hm1, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)] at hlowk
    have hupk := tcm_moment_le_chi hd0 hp0 hpc (k + 2)
    have hχ : tri_chi d p ≤ (b * ((pc d : ℝ) - p))⁻¹ := hup p ((le_max_right _ _).trans hp) hpc
    have hexp : 2 * (k + 2) - 3 = 2 * k + 1 := by omega
    have hexp' : 2 * (k + 2) - 1 = 2 * k + 3 := by omega
    rw [hexp, hexp', ← ENNReal.ofReal_pow hχpos.le, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)] at hupk
    refine hupk.trans ?_
    refine le_trans ?_ (mul_le_mul_right hlowk _)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hχ2 : tri_chi d p ^ 2 ≤ ((b * ((pc d : ℝ) - p))⁻¹) ^ 2 :=
      pow_le_pow_left₀ hχpos.le hχ 2
    have hck : 0 < c ^ k := pow_pos hc k
    calc ((2 * k + 1)‼ : ℝ) * tri_chi d p ^ (2 * k + 3)
        = ((2 * k + 1)‼ / c ^ k) * tri_chi d p ^ 2 *
            ((c * tri_chi d p ^ 2) ^ k * tri_chi d p) := by
          field_simp
          ring
      _ ≤ ((2 * k + 1)‼ / c ^ k) * ((b * ((pc d : ℝ) - p))⁻¹) ^ 2 *
            ((c * tri_chi d p ^ 2) ^ k * tri_chi d p) := by gcongr
      _ = (2 * k + 1)‼ / (c ^ k * b ^ 2) / ((pc d : ℝ) - p) ^ 2 *
            ((c * tri_chi d p ^ 2) ^ k * tri_chi d p) := by
          field_simp

end Gap

end Percolation

end StatMech
