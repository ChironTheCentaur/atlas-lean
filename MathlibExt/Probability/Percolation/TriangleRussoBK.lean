/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.TriangleExponents
public import MathlibExt.Probability.Percolation.ConnectionsInsideSet
public import MathlibExt.Probability.CorrelationInequalities.Pivotal
public import MathlibExt.Probability.CorrelationInequalities.DisjointOccurrence
public import MathlibExt.Probability.CorrelationInequalities.InfiniteBK

/-!
# Pivotal edges of connection events split into two disjoint connections

The combinatorial input to the Russo–BK bound `χ' ≤ 2d χ²` for Bernoulli bond percolation on
`ℤ^d`: if an edge `e` is pivotal for the event `{o ↔ x inside S}`, then `e = {u, v}` for an
orientation `(u, v)` such that `{o ↔ u inside S}` and `{v ↔ x inside S}` occur disjointly.

## i. Overview

Let `ω⁺` and `ω⁻` be `ω` with `e` set open and closed. Pivotality means `o ↔ x` inside `S` in `ω⁺`
but not in `ω⁻` (the event is increasing). Following an open walk from `o` to `x` in `ω⁺`, the
first use of `e` that leaves the `ω⁻`-cluster of `o` gives an orientation `(u, v)` of `e` with
`o ↔ u` and `v ↔ x` in `ω⁻` (`trb_crossing`). The `ω⁻`-clusters `C(o)` and `C(v)` inside `S` are
disjoint, since otherwise `o ↔ x` in `ω⁻`. The edges with both endpoints in `C(o)` witness
`o ↔ u`, the edges with both endpoints in `C(v)` witness `v ↔ x` (`trb_reachable_of_agreeOn`),
and these two edge sets are disjoint.

## ii. Key results

- `trb_crossing` : an `ω⁺` walk either stays an `ω⁻` connection or crosses `e` once usefully
- `trb_reachable_of_agreeOn` : an `ω⁻` connection inside a cluster survives any change of `ω`
  off the cluster's edges
- `trb_pivotal_subset` : pivotal `e = {u, v}` gives `{o ↔ u inside S} □ {v ↔ x inside S}`
- `trb_pivotal_prob_le` : BK bound `ℙ(e pivotal) ≤ τ(o,u) τ(v,x) + τ(o,v) τ(u,x)` inside `S`

## iii. Table of contents

- A. Crossing the pivotal edge
- B. Cluster edge sets witness connections
- C. The pivotal inclusion
- D. The BK bound on pivotal probabilities

## iv. References

- M. Aizenman, C. M. Newman, *Tree graph inequalities and critical behavior in percolation models*,
  J. Stat. Phys. 36 (1984) 107–143, Lemma 3.1
- G. Grimmett, *Percolation*, 2nd ed., Springer (1999), Section 6.3
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace StatMech

namespace Percolation

open StatMech.Lattice

variable {d : ℕ}

/-! ## A. Crossing the pivotal edge -/

/-- In `ω` with `e` closed, an adjacency inside `S` is an `ω⁺` adjacency along an edge `≠ e`. -/
theorem trb_adj_setClosed_iff {S : Set (Site d)} {ω : ConfigSpace (Sym2 (Site d))}
    {e : Sym2 (Site d)} {a b : S} :
    (openSubgraphInduce d (setClosed e ω) S).Adj a b ↔
      (hypercubicLattice d).Adj a b ∧ s((a : Site d), b) ≠ e ∧ ω s((a : Site d), b) = true := by
  simp only [openSubgraphInduce_adj, openSubgraph_adj, setClosed]
  constructor
  · rintro ⟨hadj, h⟩
    by_cases he : s((a : Site d), b) = e
    · rw [he, Function.update_self] at h; exact absurd h (by simp)
    · rw [Function.update_of_ne he] at h; exact ⟨hadj, he, h⟩
  · rintro ⟨hadj, he, h⟩
    exact ⟨hadj, by rw [Function.update_of_ne he]; exact h⟩

/-- **Crossing lemma.** An open walk inside `S` from `a` to `x` in `ω` with `e` set open either
is an open connection with `e` closed, or there is an orientation `(u, v)` of `e` with `a ↔ u` and
`v ↔ x` inside `S`, both with `e` closed. -/
theorem trb_crossing {S : Set (Site d)} {ω : ConfigSpace (Sym2 (Site d))} {e : Sym2 (Site d)}
    {a x : S} (hw : (openSubgraphInduce d (setOpen e ω) S).Reachable a x) :
    (openSubgraphInduce d (setClosed e ω) S).Reachable a x ∨
      ∃ u v : S, e = s((u : Site d), v) ∧
        (openSubgraphInduce d (setClosed e ω) S).Reachable a u ∧
        (openSubgraphInduce d (setClosed e ω) S).Reachable v x := by
  obtain ⟨W⟩ := hw
  induction W with
  | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
  | @cons a b x hadj W ih =>
    have hadj' := hadj
    simp only [openSubgraphInduce_adj, openSubgraph_adj, setOpen] at hadj'
    by_cases hab : s((a : Site d), b) = e
    · rcases ih with h | ⟨u, v, he, h1, h2⟩
      · exact Or.inr ⟨a, b, hab.symm, SimpleGraph.Reachable.refl _, h⟩
      · rw [← hab, Sym2.eq_iff] at he
        rcases he with ⟨hau, hbv⟩ | ⟨hav, hbu⟩
        · have hu : a = u := Subtype.ext hau
          have hv : b = v := Subtype.ext hbv
          subst hu hv
          exact Or.inr ⟨a, b, hab.symm, SimpleGraph.Reachable.refl _, h2⟩
        · have hv : a = v := Subtype.ext hav
          subst hv
          exact Or.inl h2
    · have hc : (openSubgraphInduce d (setClosed e ω) S).Adj a b := by
        rw [trb_adj_setClosed_iff]
        refine ⟨hadj'.1, hab, ?_⟩
        have := hadj'.2
        rwa [Function.update_of_ne hab] at this
      rcases ih with h | ⟨u, v, he, h1, h2⟩
      · exact Or.inl (hc.reachable.trans h)
      · exact Or.inr ⟨u, v, he, hc.reachable.trans h1, h2⟩

/-! ## B. Cluster edge sets witness connections -/

/-- The edges with both endpoints in the cluster of `c` inside `S`, for `ω` with `e` closed. -/
def trb_clusterEdges (S : Set (Site d)) (ω : ConfigSpace (Sym2 (Site d))) (e : Sym2 (Site d))
    (c : S) : Set (Sym2 (Site d)) :=
  {f | ∀ z ∈ f, ∃ hz : z ∈ S,
    (openSubgraphInduce d (setClosed e ω) S).Reachable c ⟨z, hz⟩}

/-- **Cluster edges witness connections.** If `c ↔ a ↔ b` inside `S` with `e` closed, then
`a ↔ b` inside `S` in every `ω'` that agrees with `ω` on the cluster edges of `c`. -/
theorem trb_reachable_of_agreeOn {S : Set (Site d)} {ω ω' : ConfigSpace (Sym2 (Site d))}
    {e : Sym2 (Site d)} {c a b : S}
    (hca : (openSubgraphInduce d (setClosed e ω) S).Reachable c a)
    (hab : (openSubgraphInduce d (setClosed e ω) S).Reachable a b)
    (hagree : agreeOn (trb_clusterEdges S ω e c) ω ω') :
    (openSubgraphInduce d ω' S).Reachable a b := by
  obtain ⟨W⟩ := hab
  revert hca
  induction W with
  | nil => exact fun _ => SimpleGraph.Reachable.refl _
  | @cons a b x hadj W ih =>
    intro hca
    have hcb := hca.trans hadj.reachable
    rw [trb_adj_setClosed_iff] at hadj
    have hmem : s((a : Site d), b) ∈ trb_clusterEdges S ω e c := by
      intro z hz
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact ⟨a.2, hca⟩
      · exact ⟨b.2, hcb⟩
    have hopen : (openSubgraphInduce d ω' S).Adj a b := by
      rw [openSubgraphInduce_adj, openSubgraph_adj]
      exact ⟨hadj.1, by rw [hagree _ hmem]; exact hadj.2.2⟩
    exact hopen.reachable.trans (ih hcb)

/-- **Cluster edge sets of distinct clusters are disjoint.** -/
theorem trb_disjoint_clusterEdges {S : Set (Site d)} {ω : ConfigSpace (Sym2 (Site d))}
    {e : Sym2 (Site d)} {c c' : S}
    (hne : ¬ (openSubgraphInduce d (setClosed e ω) S).Reachable c c') :
    Disjoint (trb_clusterEdges S ω e c) (trb_clusterEdges S ω e c') := by
  rw [Set.disjoint_left]
  intro f hf hf'
  induction f using Sym2.ind with
  | _ z w =>
    obtain ⟨hz, h1⟩ := hf z (Sym2.mem_mk_left z w)
    obtain ⟨hz', h2⟩ := hf' z (Sym2.mem_mk_left z w)
    exact hne (h1.trans h2.symm)

/-! ## C. The pivotal inclusion -/

/-- **Pivotal inclusion.** If `e` is pivotal for `{o ↔ x inside S}` at `ω`, then `e = {u, v}` for
some `u, v` with `ω ∈ {o ↔ u inside S} □ {v ↔ x inside S}`. -/
theorem trb_pivotal_subset {S : Set (Site d)} {o x : Site d} {e : Sym2 (Site d)}
    {ω : ConfigSpace (Sym2 (Site d))} (hpiv : IsPivotal e (withinConnEvent d S o x) ω) :
    ∃ u v : Site d, e = s(u, v) ∧
      ω ∈ disjointOccurrence (withinConnEvent d S o u) (withinConnEvent d S v x) := by
  have hinc := isIncreasing_withinConnEvent (d := d) S o x
  have hle := setClosed_le_setOpen e ω
  have hopen : setOpen e ω ∈ withinConnEvent d S o x := by
    by_contra hno
    have hc' : setClosed e ω ∉ withinConnEvent d S o x := fun hc => hno (hinc hle hc)
    exact hpiv (propext ⟨fun h => absurd h hno, fun h => absurd h hc'⟩)
  have hclosed : setClosed e ω ∉ withinConnEvent d S o x := by
    intro hc
    exact hpiv (propext ⟨fun _ => hc, fun _ => hinc hle hc⟩)
  obtain ⟨ho, hx, hreach⟩ := hopen
  have hnot : ¬ (openSubgraphInduce d (setClosed e ω) S).Reachable ⟨o, ho⟩ ⟨x, hx⟩ :=
    fun h => hclosed ⟨ho, hx, h⟩
  rcases trb_crossing hreach with h | ⟨u, v, he, h1, h2⟩
  · exact absurd h hnot
  · have hov : ¬ (openSubgraphInduce d (setClosed e ω) S).Reachable ⟨o, ho⟩ v :=
      fun h => hnot (h.trans h2)
    refine ⟨u, v, he, trb_clusterEdges S ω e ⟨o, ho⟩, trb_clusterEdges S ω e v,
      trb_disjoint_clusterEdges hov, ?_, ?_⟩
    · intro ω' hagree
      exact ⟨ho, u.2, trb_reachable_of_agreeOn (SimpleGraph.Reachable.refl _) h1 hagree⟩
    · intro ω' hagree
      exact ⟨v.2, hx, trb_reachable_of_agreeOn (SimpleGraph.Reachable.refl _) h2 hagree⟩

/-! ## D. The BK bound on pivotal probabilities -/

/-- **BK bound for a pivotal edge.** For a finite `S`, an edge `{u, v}` and `p ∈ [0, 1]`,
`ℙ_p({u, v} pivotal for o ↔ x inside S) ≤ ℙ_p(o ↔ u) ℙ_p(v ↔ x) + ℙ_p(o ↔ v) ℙ_p(u ↔ x)`, all
connections inside `S`. -/
theorem trb_pivotal_prob_le (p : ℝ≥0) (hp : p ≤ 1) (S : Finset (Site d)) (o x u v : Site d) :
    (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        {ω | IsPivotal s(u, v) (withinConnEvent d (S : Set (Site d)) o x) ω} ≤
      (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (withinConnEvent d (S : Set (Site d)) o u) *
        (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (withinConnEvent d (S : Set (Site d)) v x) +
      (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (withinConnEvent d (S : Set (Site d)) o v) *
        (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (withinConnEvent d (S : Set (Site d)) u x) := by
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) p hp
  set W : Site d → Site d → Set (ConfigSpace (Sym2 (Site d))) :=
    fun a b => withinConnEvent d (S : Set (Site d)) a b
  have hsub : {ω | IsPivotal s(u, v) (W o x) ω} ⊆
      disjointOccurrence (W o u) (W v x) ∪ disjointOccurrence (W o v) (W u x) := by
    intro ω hω
    obtain ⟨u', v', he, hdo⟩ := trb_pivotal_subset hω
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hdo
    · exact Or.inr hdo
  have hbk : ∀ a b c e : Site d, μ.real (disjointOccurrence (W a b) (W c e)) ≤
      μ.real (W a b) * μ.real (W c e) := fun a b c e =>
    ibk_inequality_of_finite_dependsOn hp (edgesWithinFinset S)
      (withinConnEvent_dependsOn S a b) (withinConnEvent_dependsOn S c e)
      (isIncreasing_withinConnEvent _ a b) (isIncreasing_withinConnEvent _ c e)
  calc μ.real {ω | IsPivotal s(u, v) (W o x) ω}
      ≤ μ.real (disjointOccurrence (W o u) (W v x) ∪ disjointOccurrence (W o v) (W u x)) :=
        measureReal_mono hsub
    _ ≤ μ.real (disjointOccurrence (W o u) (W v x)) +
          μ.real (disjointOccurrence (W o v) (W u x)) := measureReal_union_le _ _
    _ ≤ _ := add_le_add (hbk o u v x) (hbk o v u x)


end Percolation

end StatMech
