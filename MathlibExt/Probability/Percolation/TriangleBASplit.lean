/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.AizenmanNewmanTriangle
public import MathlibExt.Probability.Percolation.TriangleBAGhost

/-!
# Barsky–Aizenman (1991), Lemma 3.4, in a box

The lower bound of Barsky–Aizenman (1991), Proposition 3.1, starts from the point-split event
`𝓔_s(x, y, z)` (BA91 (3.5)): `0 ↔ x`, the cluster of `0` holds no green site, and `y`, `z` are
joined by edge-disjoint open paths to two distinct green sites. Here `𝓔_s` (`tbs_Es`) is the
slightly smaller event in which the two green sites lie in different open clusters; it is what the
cluster split produces and it lies in the event of (3.5) (`tbs_Es_subset_EsBA`). Lemma 3.4 bounds
`∑_x ℙ(𝓔_s(x, T₁x, T₂x))` below by `M² ∂_h M` minus open-triangle corrections. This file proves
the finite-volume, per-site form of that bound, with no hypotheses, inside any finite `S ∋ 0`.

## i. Overview

The green field on `S` is the explicit ghost average `tbg_gAvg` (from `TriangleBAGhost`), so
every event below is a bond event for a fixed green set `G` and the green field is averaged at the
end. For a fixed `G`:

* `tbs_bk_reversal_toG` (BA91 (2.12)): `ℙ(z → G in S) ≤ ℙ(z → G in S \ K)
  + ∑_{u ∈ K} ℙ(z ↔ u) ℙ(u → G)`, by BK;
* `tbs_treeGraph_toG` (BA91 (2.13)): `ℙ(y ↔ u, y → G) ≤ ∑_v ℙ(y ↔ v) ℙ(v ↔ u) ℙ(v → G)`;
* `tbs_treeGraph_greenFree` (BA91 (2.14)): `ℙ(0 ↔ x, 0 ↔ u, 0 ↛ G)
  ≤ ∑_v ℙ(0 ↔ v, 0 ↛ G) ℙ(v ↔ x) ℙ(v ↔ u)`, by conditioning on the green cluster
  `𝒞_S(G) = W ∌ 0` (`tbs_greenEvent`), which is independent of the bonds inside `S \ W`;
* `tbs_Es_ge` (BA91 (3.15)): splitting by `C(0) = A` and `B = C_{S \ A}(y)`,
  `ℙ(𝓔_s) ≥ ∑_{A, B} ℙ(C(0) = A) ℙ(C_{S \ A}(y) = B) ℙ(z → G in (S \ A) \ B)` over
  `A ∋ x` green-free and `B` meeting `G`; the split configurations lie in `𝓔_s`
  (`tbs_mem_Es`) and the three factors live on disjoint edge sets.

Averaging over the green field (`tbs_gAvg_mul`: the field is independent on disjoint windows)
gives the joint forms with the joint magnetization `m_S(u) = ⟪ℙ(u → G in S)⟫_S` (`tbs_mJ`) and the
green-free pair connection `τ₂_S(x, u) = ⟪ℙ(0 ↔ x, 0 ↔ u, 0 ↛ G)⟫_S` (`tbs_tau2`), and finally

* `tbs_lemma34_box` (BA91 Lemma 3.4, (3.16) with the bounds on `II`, `IIIA`, `IIIB`): for
  `y ∈ S`, `γ ∈ [0, 1]`,
  `⟪ℙ(𝓔_s(x, y, z))⟫_S ≥ m(y) m(z) τ₂(x, x) - m(z) ∑_u τ(y, u) m(u) τ₂(x, u)
    - m(y) ∑_u τ(z, u) m(u) τ₂(x, u) - τ₂(x, x) ∑_{u, v} τ(z, u) m(u) τ(y, v) τ(v, u) m(v)`.

With `τ₂(x, u) ≤ ∑_v τ₂(v, v) τ(v, x) τ(v, u)` (`tbs_treeGraph_greenFree_avg`) and
`∑_x τ₂(x, x) = ∂_h M`, summing over `x` with `y = x + a`, `z = x + b` turns each correction into
`(μ M)² ∂_h M` times an open triangle at displacement `a`, `b` or `a - b` (BA91 (3.17)–(3.19)).
That summation and the box limit are the next step and are NOT done here.

## ii. Key results

- `tbs_bk_reversal_toG`, `tbs_treeGraph_toG`, `tbs_treeGraph_greenFree` : (2.12)–(2.14), fixed `G`
- `tbs_mJ_sdiff_ge`, `tbs_treeGraph_mJ`, `tbs_treeGraph_greenFree_avg` : the averaged forms
- `tbs_Es_ge`, `tbs_Es_avg_ge` : the cluster lower bound (3.15), fixed and averaged
- `tbs_gAvg_mul`, `tbs_gAvg_split` : independence of the green field on disjoint windows
- `tbs_lemma34_box` : Lemma 3.4 per site, in a box

## iii. Table of contents

- A. Connections to a green set
- B. BK reversal with a green target (BA91 (2.12))
- C. Tree-graph bound with a green target (BA91 (2.13))
- D. The green-free tree-graph bound (BA91 (2.14))
- E. The point-split event and its cluster lower bound (BA91 (3.5), (3.15))
- F. Algebra of ghost averages
- G. Green-averaged (joint) diagrammatic bounds
- H. The per-site lower bound of Lemma 3.4 (BA91 (3.15)–(3.16), in a box)

## iv. References

- D. J. Barsky, M. Aizenman, *Percolation critical exponents under the triangle condition*,
  Ann. Probab. 19 (1991) 1520–1536, Proposition 2.2, (3.5), Lemma 3.4
- M. Aizenman, C. M. Newman, *Tree graph inequalities and critical behavior in percolation
  models*, J. Stat. Phys. 36 (1984) 107–143
- J. van den Berg, H. Kesten, *Inequalities with applications to percolation and reliability*,
  J. Appl. Probab. 22 (1985) 556–569
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace StatMech

namespace Percolation

open StatMech.Lattice

variable {d : ℕ}

/-! ## A. Connections to a green set -/

/-- The event `{a → G inside S}`: `a` is joined inside `S` to some site of the finite set `G`. -/
def tbs_toG (S : Set (Site d)) (a : Site d) (G : Finset (Site d)) :
    Set (ConfigSpace (Sym2 (Site d))) :=
  ⋃ g ∈ G, withinConnEvent d S a g

theorem tbs_isIncreasing_toG (S : Set (Site d)) (a : Site d) (G : Finset (Site d)) :
    IsIncreasing (tbs_toG S a G) := by
  intro ω ω' hle hω
  simp only [tbs_toG, Set.mem_iUnion] at hω ⊢
  obtain ⟨g, hg, h⟩ := hω
  exact ⟨g, hg, isIncreasing_withinConnEvent S a g hle h⟩

theorem tbs_toG_dependsOn (S : Finset (Site d)) (a : Site d) (G : Finset (Site d)) :
    StatMech.DependsOn (tbs_toG (S : Set (Site d)) a G)
      (edgesWithinFinset S : Set (Sym2 (Site d))) := by
  intro ω ω' hag
  simp only [tbs_toG, Set.mem_iUnion]
  exact exists_congr fun g => exists_congr fun _ => withinConnEvent_dependsOn S a g ω ω' hag

theorem tbs_measurableSet_toG (S : Finset (Site d)) (a : Site d) (G : Finset (Site d)) :
    MeasurableSet (tbs_toG (S : Set (Site d)) a G) :=
  Finset.measurableSet_biUnion G fun g _ => anT_measurableSet_withinConn S a g

theorem tbs_toG_mono {S T : Set (Site d)} (h : S ⊆ T) (a : Site d) (G : Finset (Site d)) :
    tbs_toG S a G ⊆ tbs_toG T a G := by
  intro ω hω
  simp only [tbs_toG, Set.mem_iUnion] at hω ⊢
  obtain ⟨g, hg, hc⟩ := hω
  exact ⟨g, hg, tbr_withinConnEvent_mono h a g hc⟩

/-- Disjoint occurrence is monotone in both events. -/
theorem tbs_disjointOccurrence_mono {A A' B B' : Set (ConfigSpace (Sym2 (Site d)))}
    (hA : A ⊆ A') (hB : B ⊆ B') : disjointOccurrence A B ⊆ disjointOccurrence A' B' := by
  rintro ω ⟨K, L, hKL, hK, hL⟩
  exact ⟨K, L, hKL, hK.mono_event hA, hL.mono_event hB⟩

/-! ## B. BK reversal with a green target (BA91 (2.12)) -/

/-- **Avoiding a set or passing through it, green target.** -/
theorem tbs_toG_subset_avoid (S K G : Finset (Site d)) (z : Site d) :
    tbs_toG (S : Set (Site d)) z G ⊆
      tbs_toG ((S \ K : Finset (Site d)) : Set (Site d)) z G ∪
        ⋃ u ∈ K, disjointOccurrence (withinConnEvent d (S : Set (Site d)) z u)
          (tbs_toG (S : Set (Site d)) u G) := by
  intro ω hω
  simp only [tbs_toG, Set.mem_iUnion] at hω
  obtain ⟨g, hg, hc⟩ := hω
  rcases anT_within_subset_avoid S K z g hc with h | h
  · left
    simp only [tbs_toG, Set.mem_iUnion]
    exact ⟨g, hg, h⟩
  · right
    simp only [Set.mem_iUnion] at h ⊢
    obtain ⟨u, hu, h⟩ := h
    refine ⟨u, hu, tbs_disjointOccurrence_mono subset_rfl ?_ h⟩
    intro ω' h'
    simp only [tbs_toG, Set.mem_iUnion]
    exact ⟨g, hg, h'⟩

/-- **BK reversal, green target** (Barsky–Aizenman (1991), (2.12), for a fixed green set):
`ℙ(z → G in S) ≤ ℙ(z → G in S \ K)
  + ∑_{u ∈ K} ℙ(z ↔ u in S) ℙ(u → G in S)`. -/
theorem tbs_bk_reversal_toG (p : ℝ≥0) (hp : p ≤ 1) (S K G : Finset (Site d)) (z : Site d) :
    (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real (tbs_toG (S : Set (Site d)) z G) ≤
      (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (tbs_toG ((S \ K : Finset (Site d)) : Set (Site d)) z G) +
        ∑ u ∈ K, (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
            (withinConnEvent d (S : Set (Site d)) z u) *
          (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
            (tbs_toG (S : Set (Site d)) u G) := by
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) p hp
  calc μ.real (tbs_toG (S : Set (Site d)) z G)
      ≤ μ.real (tbs_toG ((S \ K : Finset (Site d)) : Set (Site d)) z G ∪
          ⋃ u ∈ K, disjointOccurrence (withinConnEvent d (S : Set (Site d)) z u)
            (tbs_toG (S : Set (Site d)) u G)) :=
        measureReal_mono (tbs_toG_subset_avoid S K G z)
    _ ≤ μ.real (tbs_toG ((S \ K : Finset (Site d)) : Set (Site d)) z G) +
          μ.real (⋃ u ∈ K, disjointOccurrence (withinConnEvent d (S : Set (Site d)) z u)
            (tbs_toG (S : Set (Site d)) u G)) := measureReal_union_le _ _
    _ ≤ _ := by
        gcongr
        refine (measureReal_biUnion_finset_le K _).trans (Finset.sum_le_sum fun u _ => ?_)
        exact ibk_inequality_of_finite_dependsOn hp (edgesWithinFinset S)
          (withinConnEvent_dependsOn S z u) (tbs_toG_dependsOn S u G)
          (isIncreasing_withinConnEvent _ z u) (tbs_isIncreasing_toG _ u G)

/-! ## C. Tree-graph bound with a green target (BA91 (2.13)) -/

/-- **Tree-graph bound, green target** (Barsky–Aizenman (1991), (2.13), for a fixed green set):
`ℙ(y ↔ u, y → G in S) ≤ ∑_{v ∈ S} ℙ(y ↔ v) ℙ(v ↔ u) ℙ(v → G)`,
all inside `S`. -/
theorem tbs_treeGraph_toG (p : ℝ≥0) (hp : p ≤ 1) (S G : Finset (Site d)) (y u : Site d) :
    (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        (withinConnEvent d (S : Set (Site d)) y u ∩ tbs_toG (S : Set (Site d)) y G) ≤
      ∑ v ∈ S, (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (withinConnEvent d (S : Set (Site d)) y v) *
        (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (withinConnEvent d (S : Set (Site d)) v u) *
        (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (tbs_toG (S : Set (Site d)) v G) := by
  classical
  refine ibk_criterion_of_finite_dependsOn hp S (fun v => withinConnEvent d (S : Set (Site d)) y v)
    (fun v => withinConnEvent d (S : Set (Site d)) v u)
    (fun v => tbs_toG (S : Set (Site d)) v G) (edgesWithinFinset S)
    (fun v _ => withinConnEvent_dependsOn S y v) (fun v _ => withinConnEvent_dependsOn S v u)
    (fun v _ => tbs_toG_dependsOn S v G) (fun v _ => isIncreasing_withinConnEvent _ y v)
    (fun v _ => isIncreasing_withinConnEvent _ v u) (fun v _ => tbs_isIncreasing_toG _ v G) ?_
  rintro ω ⟨hu, hG⟩
  simp only [tbs_toG, Set.mem_iUnion] at hG
  obtain ⟨g, hg, hyg⟩ := hG
  have h := anT_treeGraph_subset (S : Set (Site d)) y u g ⟨hu, hyg⟩
  simp only [Set.mem_iUnion] at h ⊢
  obtain ⟨v, hv, h⟩ := h
  refine ⟨v, Finset.mem_coe.mp hv, tbs_disjointOccurrence_mono subset_rfl
    (tbs_disjointOccurrence_mono subset_rfl ?_) h⟩
  intro ω' h'
  simp only [tbs_toG, Set.mem_iUnion]
  exact ⟨g, hg, h'⟩

/-! ## D. The green-free tree-graph bound (BA91 (2.14)) -/

/-- A set event that depends only on `T` has an indicator depending only on `T`. -/
theorem tbs_indicator_dependsOn {A : Set (ConfigSpace (Sym2 (Site d)))} {T : Set (Sym2 (Site d))}
    (h : StatMech.DependsOn A T) : _root_.DependsOn (A.indicator (fun _ => (1 : ℝ))) T := by
  intro ω ω' hag
  have hiff := h ω ω' (fun e he => (hag e he).symm)
  by_cases hω : ω ∈ A
  · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (hiff.mp hω)]
  · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem (fun hc => hω (hiff.mpr hc))]

/-- Connections inside `S` are symmetric. -/
theorem tbs_withinConn_comm {S : Set (Site d)} {a b : Site d} {ω : ConfigSpace (Sym2 (Site d))} :
    ω ∈ withinConnEvent d S a b ↔ ω ∈ withinConnEvent d S b a :=
  ⟨fun ⟨ha, hb, h⟩ => ⟨hb, ha, h.symm⟩, fun ⟨hb, ha, h⟩ => ⟨ha, hb, h.symm⟩⟩

/-- Connections inside `S` are transitive. -/
theorem tbs_withinConn_trans {S : Set (Site d)} {a b c : Site d} {ω : ConfigSpace (Sym2 (Site d))}
    (h1 : ω ∈ withinConnEvent d S a b) (h2 : ω ∈ withinConnEvent d S b c) :
    ω ∈ withinConnEvent d S a c := by
  obtain ⟨ha, hb, h1⟩ := h1
  obtain ⟨hb', hc, h2⟩ := h2
  exact ⟨ha, hc, h1.trans h2⟩

/-- The **green cluster** `𝒞_S(G) = ⋃_{g ∈ G} C_S(g)`: the sites joined inside `S` to `G`. -/
def tbs_greenCl (ω : ConfigSpace (Sym2 (Site d))) (S : Set (Site d)) (G : Finset (Site d)) :
    Set (Site d) :=
  ⋃ g ∈ G, clusterWithin d ω S g

/-- The event `{𝒞_S(G) = W}`. -/
def tbs_greenEvent (S : Set (Site d)) (G : Finset (Site d)) (W : Set (Site d)) :
    Set (ConfigSpace (Sym2 (Site d))) :=
  {ω | tbs_greenCl ω S G = W}

/-- `a → G inside S` iff `a` lies in the green cluster. -/
theorem tbs_toG_iff_mem_greenCl {S : Set (Site d)} {a : Site d} {G : Finset (Site d)}
    {ω : ConfigSpace (Sym2 (Site d))} : ω ∈ tbs_toG S a G ↔ a ∈ tbs_greenCl ω S G := by
  simp only [tbs_toG, tbs_greenCl, Set.mem_iUnion]
  refine exists_congr fun g => exists_congr fun _ => ?_
  rw [tbs_withinConn_comm, anT_mem_within_iff_cluster]

theorem tbs_greenCl_subset (ω : ConfigSpace (Sym2 (Site d))) (S : Set (Site d))
    (G : Finset (Site d)) : tbs_greenCl ω S G ⊆ S := by
  intro y hy
  simp only [tbs_greenCl, Set.mem_iUnion] at hy
  obtain ⟨g, _, hy, _⟩ := hy
  exact hy

/-- `{𝒞_S(G) = W}` depends only on the edges between `W` and `S` (for `G ⊆ S`). -/
theorem tbs_greenEvent_congr {S : Set (Site d)} {G : Finset (Site d)} (hGS : ∀ g ∈ G, g ∈ S)
    {W : Set (Site d)} {ω ω' : ConfigSpace (Sym2 (Site d))}
    (hagree : ∀ e ∈ incidentWithin W S, ω e = ω' e) (hω : ω ∈ tbs_greenEvent S G W) :
    ω' ∈ tbs_greenEvent S G W := by
  have hW : tbs_greenCl ω S G = W := hω
  change tbs_greenCl ω' S G = W
  rw [← hW]
  unfold tbs_greenCl
  refine Set.iUnion₂_congr fun g hg => ?_
  refine clusterWithin_congr (hGS g hg) fun e he => hagree e ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := he
  refine ⟨a, ?_, b, hb, rfl⟩
  rw [← hW]
  simp only [tbs_greenCl, Set.mem_iUnion]
  exact ⟨g, hg, ha⟩

theorem tbs_greenEvent_dependsOn {S : Finset (Site d)} {G : Finset (Site d)} (hGS : G ⊆ S)
    (W : Finset (Site d)) :
    _root_.DependsOn ((tbs_greenEvent (S : Set (Site d)) G (W : Set (Site d))).indicator
      (fun _ => (1 : ℝ))) (incidentWithinFinset W S : Set (Sym2 (Site d))) := by
  refine tbs_indicator_dependsOn fun ω ω' hag => ?_
  rw [incidentWithinFinset_coe] at hag
  have hGS' : ∀ g ∈ G, g ∈ (S : Set (Site d)) := fun g hg => Finset.mem_coe.mpr (hGS hg)
  exact ⟨tbs_greenEvent_congr hGS' fun e he => (hag e he).symm,
    tbs_greenEvent_congr hGS' fun e he => hag e he⟩

theorem tbs_measurableSet_greenEvent {S : Finset (Site d)} {G : Finset (Site d)} (hGS : G ⊆ S)
    (W : Finset (Site d)) :
    MeasurableSet (tbs_greenEvent (S : Set (Site d)) G (W : Set (Site d))) := by
  rw [eq_cylinder_restrict_image _ _ (tbs_greenEvent_dependsOn hGS W)]
  exact MeasurableSet.cylinder _ (Set.toFinite _).measurableSet

/-- **Green-cluster decomposition.** Summing over the possible green clusters `W ⊆ S`. -/
theorem tbs_sum_greenEvent (p : ℝ≥0) (hp : p ≤ 1) (S G : Finset (Site d))
    (B : Set (ConfigSpace (Sym2 (Site d))))
    (hB : ∀ W ∈ S.powerset,
      MeasurableSet (tbs_greenEvent (S : Set (Site d)) G (W : Set (Site d)) ∩ B)) :
    (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real B =
      ∑ W ∈ S.powerset, (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        (tbs_greenEvent (S : Set (Site d)) G (W : Set (Site d)) ∩ B) := by
  classical
  have hcover : B = ⋃ W ∈ S.powerset,
      tbs_greenEvent (S : Set (Site d)) G (W : Set (Site d)) ∩ B := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, exists_and_right, exists_prop]
    refine ⟨fun hω => ⟨⟨S.filter (· ∈ tbs_greenCl ω (S : Set (Site d)) G),
      Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩, hω⟩, fun h => h.2⟩
    change tbs_greenCl ω (S : Set (Site d)) G = _
    ext y
    simp only [Finset.coe_filter, Set.mem_ofPred_eq]
    exact ⟨fun hy => ⟨Finset.mem_coe.mp (tbs_greenCl_subset ω _ G hy), hy⟩, fun hy => hy.2⟩
  have hdisj : (S.powerset : Set (Finset (Site d))).PairwiseDisjoint
      (fun W => tbs_greenEvent (S : Set (Site d)) G (W : Set (Site d)) ∩ B) := by
    intro W _ W' _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨hW, _⟩ ⟨hW', _⟩
    exact hne (Finset.coe_inj.mp ((hW : tbs_greenCl ω _ G = _).symm.trans hW'))
  conv_lhs => rw [hcover]
  exact measureReal_biUnion_finset hdisj hB

/-- Off the green cluster, connections inside `S` stay inside `S \ 𝒞_S(G)`. -/
theorem tbs_withinConn_off_greenCl {S W : Finset (Site d)} {G : Finset (Site d)}
    {ω : ConfigSpace (Sym2 (Site d))}
    (hω : ω ∈ tbs_greenEvent (S : Set (Site d)) G (W : Set (Site d))) {o x : Site d}
    (hoW : o ∉ W) :
    ω ∈ withinConnEvent d (S : Set (Site d)) o x ↔
      ω ∈ withinConnEvent d ((S \ W : Finset (Site d)) : Set (Site d)) o x := by
  have hW : tbs_greenCl ω (S : Set (Site d)) G = W := hω
  constructor
  · rintro ⟨ho, hx, ⟨w⟩⟩
    have hs : ∀ z ∈ w.support, (z : Site d) ∈ ((S \ W : Finset (Site d)) : Set (Site d)) := by
      intro z hz
      simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe]
      refine ⟨Finset.mem_coe.mp z.2, fun hzW => hoW ?_⟩
      have hoz : ω ∈ withinConnEvent d (S : Set (Site d)) o z :=
        ⟨ho, z.2, ((w.takeUntil z hz).reachable)⟩
      rw [← Finset.mem_coe, ← hW] at hzW ⊢
      simp only [tbs_greenCl, Set.mem_iUnion] at hzW ⊢
      obtain ⟨g, hg, hgz⟩ := hzW
      refine ⟨g, hg, ?_⟩
      rw [← anT_mem_within_iff_cluster] at hgz ⊢
      exact tbs_withinConn_trans hgz (tbs_withinConn_comm.mp hoz)
    exact ⟨hs _ w.start_mem_support, hs _ w.end_mem_support, anT_reachable_restrict w hs⟩
  · refine fun h => tbr_withinConnEvent_mono ?_ o x h
    simp only [Finset.coe_sdiff]
    exact Set.sdiff_subset

/-- **Green-free splitting.** If, on `{𝒞_S(G) = W}` with `o ∉ W`, an event `B` agrees with an
event `B' W` depending only on the edges inside `S \ W`, then
`ℙ(B, o ↛ G) = ∑_{W ⊆ S, o ∉ W} ℙ(𝒞_S(G) = W) ℙ(B' W)`. -/
theorem tbs_prob_greenFree (p : ℝ≥0) (hp : p ≤ 1) {S G : Finset (Site d)} (hGS : G ⊆ S)
    (o : Site d) (B : Set (ConfigSpace (Sym2 (Site d))))
    (B' : Finset (Site d) → Set (ConfigSpace (Sym2 (Site d))))
    (hBB' : ∀ W ∈ S.powerset, o ∉ W →
      tbs_greenEvent (S : Set (Site d)) G (W : Set (Site d)) ∩ B =
        tbs_greenEvent (S : Set (Site d)) G (W : Set (Site d)) ∩ B' W)
    (hdep : ∀ W ∈ S.powerset, StatMech.DependsOn (B' W)
      (edgesWithinFinset (S \ W) : Set (Sym2 (Site d))))
    (hmeas : ∀ W ∈ S.powerset, MeasurableSet (B' W)) :
    (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        (B ∩ (tbs_toG (S : Set (Site d)) o G)ᶜ) =
      ∑ W ∈ S.powerset.filter (fun W => o ∉ W),
        (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (tbs_greenEvent (S : Set (Site d)) G (W : Set (Site d))) *
        (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real (B' W) := by
  classical
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) p hp
  have hpiece : ∀ W ∈ S.powerset,
      tbs_greenEvent (S : Set (Site d)) G (W : Set (Site d)) ∩
          (B ∩ (tbs_toG (S : Set (Site d)) o G)ᶜ) =
        if o ∈ W then ∅ else
          tbs_greenEvent (S : Set (Site d)) G (W : Set (Site d)) ∩ B' W := by
    intro W hW
    have hcl : ∀ ω ∈ tbs_greenEvent (S : Set (Site d)) G (W : Set (Site d)),
        ω ∈ tbs_toG (S : Set (Site d)) o G ↔ o ∈ W := by
      intro ω hω
      rw [tbs_toG_iff_mem_greenCl, (hω : tbs_greenCl ω _ G = _), Finset.mem_coe]
    by_cases hoW : o ∈ W
    · simp only [hoW, ↓reduceIte]
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false,
        not_and, not_not]
      intro h _
      exact (hcl ω h).mpr hoW
    · simp only [hoW, ↓reduceIte]
      rw [← hBB' W hW hoW]
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_compl_iff]
      exact ⟨fun h => ⟨h.1, h.2.1⟩,
        fun h => ⟨h.1, h.2, fun h' => hoW ((hcl ω h.1).mp h')⟩⟩
  rw [tbs_sum_greenEvent p hp S G _ fun W hW => by
    rw [hpiece W hW]
    by_cases hoW : o ∈ W
    · simp only [hoW, ↓reduceIte]; exact MeasurableSet.empty
    · simp only [hoW, ↓reduceIte]; exact (tbs_measurableSet_greenEvent hGS W).inter (hmeas W hW)]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun W hW => ?_
  rw [hpiece W hW]
  by_cases hoW : o ∈ W
  · simp [hoW]
  · simp only [hoW, ↓reduceIte, not_false_eq_true]
    exact indep_cylinder_inf p hp _ _ (incidentWithinFinset W S) (edgesWithinFinset (S \ W))
      (anT_disjoint_incident_sdiff S W) (tbs_greenEvent_dependsOn hGS W)
      (tbs_indicator_dependsOn (hdep W hW))

/-- **Green-free tree-graph bound** (Barsky–Aizenman (1991), (2.14), for a fixed green set
`G ⊆ S`):
`ℙ(o ↔ x, o ↔ u, o ↛ G) ≤ ∑_{v ∈ S} ℙ(o ↔ v, o ↛ G) ℙ(v ↔ x) ℙ(v ↔ u)`,
all inside
`S`. Proof: condition on the green cluster `𝒞_S(G) = W ∌ o`; the remaining connections live in
`S \ W`, independent of `{𝒞_S(G) = W}`, where the ordinary tree-graph bound applies. -/
theorem tbs_treeGraph_greenFree (p : ℝ≥0) (hp : p ≤ 1) {S G : Finset (Site d)} (hGS : G ⊆ S)
    (o x u : Site d) :
    (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        ((withinConnEvent d (S : Set (Site d)) o x ∩ withinConnEvent d (S : Set (Site d)) o u) ∩
          (tbs_toG (S : Set (Site d)) o G)ᶜ) ≤
      ∑ v ∈ S, (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (withinConnEvent d (S : Set (Site d)) o v ∩ (tbs_toG (S : Set (Site d)) o G)ᶜ) *
        (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (withinConnEvent d (S : Set (Site d)) v x) *
        (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (withinConnEvent d (S : Set (Site d)) v u) := by
  classical
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) p hp
  set τS : Site d → Site d → ℝ := fun a b =>
    μ.real (withinConnEvent d (S : Set (Site d)) a b)
  set τW : Finset (Site d) → Site d → Site d → ℝ := fun W a b =>
    μ.real (withinConnEvent d ((S \ W : Finset (Site d)) : Set (Site d)) a b)
  set gW : Finset (Site d) → ℝ := fun W =>
    μ.real (tbs_greenEvent (S : Set (Site d)) G (W : Set (Site d)))
  have hsplit2 := tbs_prob_greenFree p hp hGS o
    (withinConnEvent d (S : Set (Site d)) o x ∩ withinConnEvent d (S : Set (Site d)) o u)
    (fun W => withinConnEvent d ((S \ W : Finset (Site d)) : Set (Site d)) o x ∩
      withinConnEvent d ((S \ W : Finset (Site d)) : Set (Site d)) o u)
    (fun W _ hoW => by
      ext ω
      simp only [Set.mem_inter_iff]
      refine ⟨fun h => ⟨h.1, ?_, ?_⟩, fun h => ⟨h.1, ?_, ?_⟩⟩
      · exact (tbs_withinConn_off_greenCl h.1 hoW).mp h.2.1
      · exact (tbs_withinConn_off_greenCl h.1 hoW).mp h.2.2
      · exact (tbs_withinConn_off_greenCl h.1 hoW).mpr h.2.1
      · exact (tbs_withinConn_off_greenCl h.1 hoW).mpr h.2.2)
    (fun W _ ω ω' hag => by
      simp only [Set.mem_inter_iff]
      exact and_congr (withinConnEvent_dependsOn _ o x ω ω' hag)
        (withinConnEvent_dependsOn _ o u ω ω' hag))
    (fun W _ => (anT_measurableSet_withinConn _ o x).inter (anT_measurableSet_withinConn _ o u))
  have hsplit1 : ∀ v, μ.real (withinConnEvent d (S : Set (Site d)) o v ∩
      (tbs_toG (S : Set (Site d)) o G)ᶜ) =
      ∑ W ∈ S.powerset.filter (fun W => o ∉ W), gW W * τW W o v := fun v =>
    tbs_prob_greenFree p hp hGS o (withinConnEvent d (S : Set (Site d)) o v)
      (fun W => withinConnEvent d ((S \ W : Finset (Site d)) : Set (Site d)) o v)
      (fun W _ hoW => by
        ext ω
        simp only [Set.mem_inter_iff]
        exact and_congr_right fun h => tbs_withinConn_off_greenCl h hoW)
      (fun W _ => withinConnEvent_dependsOn _ o v)
      (fun W _ => anT_measurableSet_withinConn _ o v)
  have hsub : ∀ W : Finset (Site d), ((S \ W : Finset (Site d)) : Set (Site d)) ⊆ S :=
      fun W => by
    simp only [Finset.coe_sdiff]; exact Set.sdiff_subset
  have hτ : ∀ W ∈ S.powerset, ∀ a b, τW W a b ≤ τS a b := fun W _ a b =>
    measureReal_mono (tbr_withinConnEvent_mono (hsub W) a b)
  have hgW : ∀ W, 0 ≤ gW W := fun W => measureReal_nonneg
  rw [hsplit2]
  calc ∑ W ∈ S.powerset.filter (fun W => o ∉ W), gW W *
        μ.real (withinConnEvent d ((S \ W : Finset (Site d)) : Set (Site d)) o x ∩
          withinConnEvent d ((S \ W : Finset (Site d)) : Set (Site d)) o u)
      ≤ ∑ W ∈ S.powerset.filter (fun W => o ∉ W), gW W *
          ∑ v ∈ S, τW W o v * τS v x * τS v u := by
        refine Finset.sum_le_sum fun W hW => mul_le_mul_of_nonneg_left ?_ (hgW W)
        have hWS := (Finset.mem_filter.mp hW).1
        refine (anT_treeGraph_finset p hp (S \ W) o x u).trans ?_
        refine (Finset.sum_le_sum fun v _ => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun v _ _ => ?_)
        · exact mul_le_mul (mul_le_mul_of_nonneg_left (hτ W hWS v x) measureReal_nonneg)
            (hτ W hWS v u) measureReal_nonneg
            (mul_nonneg measureReal_nonneg measureReal_nonneg)
        · exact mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) measureReal_nonneg
    _ = ∑ v ∈ S, (∑ W ∈ S.powerset.filter (fun W => o ∉ W), gW W * τW W o v) *
          τS v x * τS v u := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun W _ => by ring
    _ = _ := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [hsplit1 v]

/-! ## E. The point-split event and its cluster lower bound (BA91 (3.5), (3.15)) -/

/-- The **point-split event** `𝓔_s(x, y, z)` inside `S` for a fixed green set `G`: `0 ↔ x`,
`0 ↛ G`, and `y`, `z` are joined to two green sites `g₁`, `g₂` that lie in **different** open
clusters inside `S`. This is a sub-event of the event of Barsky–Aizenman (1991), (3.5)
(`tbs_EsBA`, edge-disjoint connections to two distinct green sites; `tbs_Es_subset_EsBA`); it is
the event the cluster split (3.15) actually produces (`tbs_mem_Es`), and the separation of the two
green clusters is what the local surgery of Lemma 3.2 needs. -/
def tbs_Es (S : Set (Site d)) (G : Finset (Site d)) (x y z : Site d) :
    Set (ConfigSpace (Sym2 (Site d))) :=
  withinConnEvent d S (origin d) x ∩ (tbs_toG S (origin d) G)ᶜ ∩
    ⋃ g₁ ∈ G, ⋃ g₂ ∈ G,
      (withinConnEvent d S y g₁ ∩ withinConnEvent d S z g₂) ∩ (withinConnEvent d S g₁ g₂)ᶜ

/-- The point-split event exactly as in Barsky–Aizenman (1991), (3.5): `0 ↔ x`, `0 ↛ G`, and `y`,
`z` are joined by edge-disjoint open paths to two distinct green sites. -/
def tbs_EsBA (S : Set (Site d)) (G : Finset (Site d)) (x y z : Site d) :
    Set (ConfigSpace (Sym2 (Site d))) :=
  withinConnEvent d S (origin d) x ∩ (tbs_toG S (origin d) G)ᶜ ∩
    ⋃ g₁ ∈ G, ⋃ g₂ ∈ G, ⋃ (_ : g₁ ≠ g₂),
      disjointOccurrence (withinConnEvent d S y g₁) (withinConnEvent d S z g₂)

/-- An indicator that depends only on `T` gives a set event depending only on `T`. -/
theorem tbs_dependsOn_of_indicator {A : Set (ConfigSpace (Sym2 (Site d)))}
    {T : Set (Sym2 (Site d))} (h : _root_.DependsOn (A.indicator (fun _ => (1 : ℝ))) T) :
    StatMech.DependsOn A T := by
  intro ω ω' hag
  have heq := h (fun e he => (hag e he).symm)
  by_cases hω : ω ∈ A <;> by_cases hω' : ω' ∈ A
  · exact iff_of_true hω hω'
  · rw [Set.indicator_of_mem hω, Set.indicator_of_notMem hω'] at heq; norm_num at heq
  · rw [Set.indicator_of_notMem hω, Set.indicator_of_mem hω'] at heq; norm_num at heq
  · exact iff_of_false hω hω'

theorem tbs_measurableSet_clusterEvent {S : Finset (Site d)} {o : Site d}
    (hoS : o ∈ (S : Set (Site d))) (K : Finset (Site d)) :
    MeasurableSet (clusterEvent d (S : Set (Site d)) o (K : Set (Site d))) := by
  rw [eq_cylinder_restrict_image _ _ (clusterEvent_dependsOn (K := K) hoS)]
  exact MeasurableSet.cylinder _ (Set.toFinite _).measurableSet

theorem tbs_edgesWithin_mono {S T : Finset (Site d)} (h : S ⊆ T) :
    edgesWithinFinset S ⊆ edgesWithinFinset T := by
  intro e he
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_edgesWithinFinset.mp he
  exact mem_edgesWithinFinset.mpr ⟨a, h ha, b, h hb, rfl⟩

theorem tbs_incident_subset_edgesWithin {K S : Finset (Site d)} (h : K ⊆ S) :
    incidentWithinFinset K S ⊆ edgesWithinFinset S := by
  intro e he
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_incidentWithinFinset.mp he
  exact mem_edgesWithinFinset.mpr ⟨a, h ha, b, hb, rfl⟩

/-- Sites on an open walk from `y` inside `T` lie in the cluster `C_T(y)`. -/
theorem tbs_mem_cluster_of_mem_support {T : Set (Site d)} {ω : ConfigSpace (Sym2 (Site d))}
    {y b : T} (w : (openSubgraphInduce d ω T).Walk y b) {a : T} (ha : a ∈ w.support) :
    (a : Site d) ∈ clusterWithin d ω T y :=
  ⟨a.2, y.2, (w.takeUntil a ha).reachable⟩

/-- An edge used by a walk has both endpoints on the walk. -/
theorem tbs_mem_walkEdges {T : Set (Site d)} {ω : ConfigSpace (Sym2 (Site d))} {a b : T}
    (w : (openSubgraphInduce d ω T).Walk a b) {e : Sym2 (Site d)} (he : e ∈ anT_walkEdges w) :
    ∃ c ∈ w.support, ∃ c' ∈ w.support, e = s((c : Site d), (c' : Site d)) := by
  obtain ⟨f, hf, rfl⟩ := he
  induction f using Sym2.ind with
  | _ c c' =>
    exact ⟨c, w.fst_mem_support_of_mem_edges hf, c', w.snd_mem_support_of_mem_edges hf, rfl⟩

/-- **`𝓔_s` lies in the event of BA91 (3.5).** Open paths `y → g₁` and `z → g₂` inside `S` with
`g₁`, `g₂` in different clusters use disjoint edge sets. -/
theorem tbs_Es_subset_EsBA (S : Set (Site d)) (G : Finset (Site d)) (x y z : Site d) :
    tbs_Es S G x y z ⊆ tbs_EsBA S G x y z := by
  rintro ω ⟨h0, hU⟩
  refine ⟨h0, ?_⟩
  simp only [Set.mem_iUnion] at hU ⊢
  obtain ⟨g₁, hg₁, g₂, hg₂, ⟨hyg, hzg⟩, hsep⟩ := hU
  refine ⟨g₁, hg₁, g₂, hg₂, fun h => hsep ?_, ?_⟩
  · subst h
    exact ⟨hyg.2.1, hyg.2.1, connectedWithin_refl _ S ⟨g₁, hyg.2.1⟩⟩
  obtain ⟨hy, hg₁S, ⟨w₁⟩⟩ := hyg
  obtain ⟨hz, hg₂S, ⟨w₂⟩⟩ := hzg
  refine ⟨anT_walkEdges w₁, anT_walkEdges w₂, ?_, anT_occursOn_walk w₁, anT_occursOn_walk w₂⟩
  rw [Set.disjoint_left]
  intro e he₁ he₂
  obtain ⟨c, hc, c', hc', rfl⟩ := tbs_mem_walkEdges w₁ he₁
  obtain ⟨a, ha, a', ha', hea⟩ := tbs_mem_walkEdges w₂ he₂
  have hcy : ω ∈ withinConnEvent d S y c :=
    anT_mem_within_iff_cluster.mpr (tbs_mem_cluster_of_mem_support w₁ hc)
  have hcz : ω ∈ withinConnEvent d S z c := by
    rcases Sym2.eq_iff.mp hea with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; exact anT_mem_within_iff_cluster.mpr (tbs_mem_cluster_of_mem_support w₂ ha)
    · rw [h]; exact anT_mem_within_iff_cluster.mpr (tbs_mem_cluster_of_mem_support w₂ ha')
  have hg₁y : ω ∈ withinConnEvent d S g₁ y := ⟨hg₁S, hy, (w₁.reachable).symm⟩
  have hzg₂ : ω ∈ withinConnEvent d S z g₂ := ⟨hz, hg₂S, w₂.reachable⟩
  exact hsep (tbs_withinConn_trans (tbs_withinConn_trans hg₁y hcy)
    (tbs_withinConn_trans (tbs_withinConn_comm.mp hcz) hzg₂))

/-- A cluster `B` of `S \ A`, where `A` is a cluster of `S`, is closed under the open edges of
`S`. -/
theorem tbs_cluster_sdiff_closed {S : Set (Site d)} {o y : Site d} {ω : ConfigSpace (Sym2 (Site d))}
    {u v : Site d} (hu : u ∈ clusterWithin d ω (S \ clusterWithin d ω S o) y) (hv : v ∈ S)
    (huv : IsOpenEdge d ω u v) : v ∈ clusterWithin d ω (S \ clusterWithin d ω S o) y := by
  have huA : u ∉ clusterWithin d ω S o := hu.1.2
  have hvA : v ∉ clusterWithin d ω S o := fun hvA =>
    huA (clusterWithin_closed hvA hu.1.1 (isOpenEdge_symm huv))
  exact clusterWithin_closed hu ⟨hv, hvA⟩ huv

/-- **The split configurations lie in `𝓔_s`.** If `C_S(0) = A ∋ x` misses `G`, the cluster
`B = C_{S \ A}(y)` meets `G`, and `z → G` inside `(S \ A) \ B`, then `𝓔_s(x, y, z)` holds. -/
theorem tbs_mem_Es {S A B G : Finset (Site d)} {x y z : Site d} (hxA : x ∈ A)
    (hAG : Disjoint A G) (hBG : ¬ Disjoint B G) {ω : ConfigSpace (Sym2 (Site d))}
    (h1 : ω ∈ clusterEvent d (S : Set (Site d)) (origin d) (A : Set (Site d)))
    (h2 : ω ∈ clusterEvent d ((S \ A : Finset (Site d)) : Set (Site d)) y (B : Set (Site d)))
    (h3 : ω ∈ tbs_toG (((S \ A) \ B : Finset (Site d)) : Set (Site d)) z G) :
    ω ∈ tbs_Es (S : Set (Site d)) G x y z := by
  classical
  have hSA : ((S \ A : Finset (Site d)) : Set (Site d)) ⊆ S := by
    simp only [Finset.coe_sdiff]; exact Set.sdiff_subset
  have hSAB : (((S \ A) \ B : Finset (Site d)) : Set (Site d)) ⊆ S := by
    simp only [Finset.coe_sdiff]; exact Set.sdiff_subset.trans Set.sdiff_subset
  refine ⟨⟨(anT_within_iff_of_cluster h1).mpr hxA, fun hG => ?_⟩, ?_⟩
  · simp only [tbs_toG, Set.mem_iUnion] at hG
    obtain ⟨g, hg, h⟩ := hG
    exact Finset.disjoint_left.mp hAG ((anT_within_iff_of_cluster h1).mp h) hg
  obtain ⟨g₁, hg₁B, hg₁G⟩ := Finset.not_disjoint_iff.mp hBG
  have hA : clusterWithin d ω (S : Set (Site d)) (origin d) = A := h1
  have hB : clusterWithin d ω ((S \ A : Finset (Site d)) : Set (Site d)) y = B := h2
  have hyg : ω ∈ withinConnEvent d ((S \ A : Finset (Site d)) : Set (Site d)) y g₁ := by
    rw [anT_mem_within_iff_cluster, hB]; exact hg₁B
  simp only [tbs_toG, Set.mem_iUnion] at h3
  obtain ⟨g₂, hg₂G, hzg⟩ := h3
  have hg₂B : g₂ ∉ B := by
    obtain ⟨_, hg₂, _⟩ := hzg
    exact (Finset.mem_sdiff.mp (Finset.mem_coe.mp hg₂)).2
  simp only [Set.mem_iUnion]
  refine ⟨g₁, hg₁G, g₂, hg₂G, ⟨tbr_withinConnEvent_mono hSA _ _ hyg,
    tbr_withinConnEvent_mono hSAB _ _ hzg⟩, fun hsep => hg₂B ?_⟩
  -- `B` is closed under the open edges of `S`, so `C_S(g₁) ⊆ B`
  have hBc : ∀ u ∈ (B : Set (Site d)), ∀ v ∈ (S : Set (Site d)), IsOpenEdge d ω u v →
      v ∈ (B : Set (Site d)) := by
    intro u hu v hv huv
    have hSA' : ((S \ A : Finset (Site d)) : Set (Site d)) =
        (S : Set (Site d)) \ clusterWithin d ω (S : Set (Site d)) (origin d) := by
      rw [hA, Finset.coe_sdiff]
    have hu' : u ∈ clusterWithin d ω ((S : Set (Site d)) \
        clusterWithin d ω (S : Set (Site d)) (origin d)) y := by
      rw [← hSA', hB]; exact hu
    have := tbs_cluster_sdiff_closed hu' hv huv
    rwa [← hSA', hB] at this
  have hsub := tmb_clusterWithin_subset_of_closed (S := (S : Set (Site d)))
    (Finset.mem_coe.mpr hg₁B) hBc
  exact Finset.mem_coe.mp (hsub (anT_mem_within_iff_cluster.mp hsep))

/-- **Cluster lower bound for `𝓔_s`** (Barsky–Aizenman (1991), (3.15), for a fixed green set):
`ℙ(𝓔_s(x, y, z)) ≥ ∑_{A ∋ x, A ∌ y, A ∩ G = ∅} ℙ(C(0) = A)
∑_{B ⊆ S \ A, B ∩ G ≠ ∅}
ℙ(C_{S \ A}(y) = B) ℙ(z → G in (S \ A) \ B)`. -/
theorem tbs_Es_ge (p : ℝ≥0) (hp : p ≤ 1) {S G : Finset (Site d)}
    (hoS : origin d ∈ (S : Set (Site d))) {y : Site d} (hyS : y ∈ S) (x z : Site d) :
    ∑ A ∈ S.powerset.filter (fun A => x ∈ A ∧ y ∉ A ∧ Disjoint A G),
        (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (clusterEvent d (S : Set (Site d)) (origin d) (A : Set (Site d))) *
        ∑ B ∈ (S \ A).powerset.filter (fun B => ¬ Disjoint B G),
          (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
            (clusterEvent d ((S \ A : Finset (Site d)) : Set (Site d)) y (B : Set (Site d))) *
          (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
            (tbs_toG (((S \ A) \ B : Finset (Site d)) : Set (Site d)) z G) ≤
      (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        (tbs_Es (S : Set (Site d)) G x y z) := by
  classical
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) p hp
  set IA := S.powerset.filter (fun A => x ∈ A ∧ y ∉ A ∧ Disjoint A G)
  set IB : Finset (Site d) → Finset (Finset (Site d)) := fun A =>
    (S \ A).powerset.filter (fun B => ¬ Disjoint B G)
  set CA : Finset (Site d) → Set (ConfigSpace (Sym2 (Site d))) := fun A =>
    clusterEvent d (S : Set (Site d)) (origin d) (A : Set (Site d))
  set F : Finset (Site d) → Finset (Site d) → Set (ConfigSpace (Sym2 (Site d))) := fun A B =>
    clusterEvent d ((S \ A : Finset (Site d)) : Set (Site d)) y (B : Set (Site d)) ∩
      tbs_toG (((S \ A) \ B : Finset (Site d)) : Set (Site d)) z G
  have hyA : ∀ A ∈ IA, y ∈ ((S \ A : Finset (Site d)) : Set (Site d)) := fun A hA =>
    Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hyS, (Finset.mem_filter.mp hA).2.2.1⟩)
  have hFmeas : ∀ A ∈ IA, ∀ B, MeasurableSet (F A B) := fun A hA B =>
    (tbs_measurableSet_clusterEvent (hyA A hA) B).inter (tbs_measurableSet_toG _ z G)
  have hFdep : ∀ A ∈ IA, ∀ B ∈ IB A, StatMech.DependsOn (F A B)
      (edgesWithinFinset (S \ A) : Set (Sym2 (Site d))) := by
    intro A hA B hB
    have hBS : B ⊆ S \ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1
    have h1 := (tbs_dependsOn_of_indicator (clusterEvent_dependsOn (K := B) (hyA A hA))).mono
      (Finset.coe_subset.mpr (tbs_incident_subset_edgesWithin hBS))
    have h2 := (tbs_toG_dependsOn ((S \ A) \ B) z G).mono
      (Finset.coe_subset.mpr (tbs_edgesWithin_mono Finset.sdiff_subset))
    intro ω ω' hag
    simp only [F, Set.mem_inter_iff]
    exact and_congr (h1 ω ω' hag) (h2 ω ω' hag)
  -- the product formula for each piece
  have hprod : ∀ A ∈ IA, ∀ B ∈ IB A, μ.real (CA A ∩ F A B) =
      μ.real (CA A) * (μ.real (clusterEvent d ((S \ A : Finset (Site d)) : Set (Site d)) y
        (B : Set (Site d))) *
        μ.real (tbs_toG (((S \ A) \ B : Finset (Site d)) : Set (Site d)) z G)) := by
    intro A hA B hB
    have hBS : B ⊆ S \ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1
    rw [indep_cylinder_inf p hp _ _ (incidentWithinFinset A S) (edgesWithinFinset (S \ A))
      (anT_disjoint_incident_sdiff S A) (clusterEvent_dependsOn hoS)
      (tbs_indicator_dependsOn (hFdep A hA B hB))]
    congr 1
    exact indep_cylinder_inf p hp _ _ (incidentWithinFinset B (S \ A))
      (edgesWithinFinset ((S \ A) \ B)) (anT_disjoint_incident_sdiff (S \ A) B)
      (clusterEvent_dependsOn (hyA A hA)) (tbs_indicator_dependsOn (tbs_toG_dependsOn _ z G))
  -- disjointness
  have hdisjA : (IA : Set (Finset (Site d))).PairwiseDisjoint
      (fun A => ⋃ B ∈ IB A, CA A ∩ F A B) := by
    intro A _ A' _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω hω hω'
    simp only [Set.mem_iUnion] at hω hω'
    obtain ⟨_, _, hω, _⟩ := hω
    obtain ⟨_, _, hω', _⟩ := hω'
    exact hne (Finset.coe_inj.mp ((hω : clusterWithin d ω _ _ = _).symm.trans hω'))
  have hdisjB : ∀ A, (IB A : Set (Finset (Site d))).PairwiseDisjoint
      (fun B => CA A ∩ F A B) := by
    intro A B _ B' _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨_, hω, _⟩ ⟨_, hω', _⟩
    exact hne (Finset.coe_inj.mp ((hω : clusterWithin d ω _ _ = _).symm.trans hω'))
  have hmeasAB : ∀ A ∈ IA, ∀ B, MeasurableSet (CA A ∩ F A B) := fun A _ B =>
    (anT_measurableSet_clusterEvent hoS A).inter (hFmeas A ‹_› B)
  have hsub : (⋃ A ∈ IA, ⋃ B ∈ IB A, CA A ∩ F A B) ⊆
      tbs_Es (S : Set (Site d)) G x y z := by
    intro ω hω
    simp only [Set.mem_iUnion] at hω
    obtain ⟨A, hA, B, hB, h1, h2, h3⟩ := hω
    have hA' := (Finset.mem_filter.mp hA).2
    exact tbs_mem_Es hA'.1 hA'.2.2 (Finset.mem_filter.mp hB).2 h1 h2 h3
  calc _ = ∑ A ∈ IA, ∑ B ∈ IB A, μ.real (CA A ∩ F A B) := by
        refine Finset.sum_congr rfl fun A hA => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun B hB => (hprod A hA B hB).symm
    _ = μ.real (⋃ A ∈ IA, ⋃ B ∈ IB A, CA A ∩ F A B) := by
        rw [measureReal_biUnion_finset hdisjA (fun A hA =>
          Finset.measurableSet_biUnion _ fun B _ => hmeasAB A hA B) fun _ _ => measure_ne_top _ _]
        exact Finset.sum_congr rfl fun A hA =>
          (measureReal_biUnion_finset (hdisjB A) (fun B _ => hmeasAB A hA B)
            fun _ _ => measure_ne_top _ _).symm
    _ ≤ _ := measureReal_mono hsub

/-! ## F. Algebra of ghost averages -/

section GhostAlgebra

variable {α : Type*} [DecidableEq α]

/-- Adding one site to the ghost window: it is green with probability `γ`. -/
theorem tbs_gAvg_insert {T : Finset α} {b : α} (hb : b ∉ T) (γ : ℝ) (g : Finset α → ℝ) :
    tbg_gAvg (insert b T) γ g =
      (1 - γ) * tbg_gAvg T γ g + γ * tbg_gAvg T γ (fun H => g (insert b H)) := by
  unfold tbg_gAvg
  rw [Finset.sum_powerset_insert hb, Finset.card_insert_of_notMem hb, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun G hG => ?_
  have hGs : G ⊆ T := Finset.mem_powerset.mp hG
  have hbG : b ∉ G := fun h => hb (hGs h)
  have hcard : G.card ≤ T.card := Finset.card_le_card hGs
  rw [Finset.card_insert_of_notMem hbG]
  have e : T.card + 1 - G.card = T.card - G.card + 1 := by omega
  have e2 : T.card + 1 - (G.card + 1) = T.card - G.card := by omega
  rw [e, e2, pow_succ, pow_succ]
  ring

/-- **Independence of the green field on disjoint windows**: the ghost average of a product of a
function of `G ∩ A` and a function of `G ∩ B` over `A ∪ B`, `A ∩ B = ∅`, is the product of
the
averages. -/
theorem tbs_gAvg_mul {A B : Finset α} (hAB : Disjoint A B) (γ : ℝ) (f g : Finset α → ℝ) :
    tbg_gAvg (A ∪ B) γ (fun G => f (G ∩ A) * g (G ∩ B)) =
      tbg_gAvg A γ f * tbg_gAvg B γ g := by
  induction B using Finset.induction_on generalizing g with
  | empty =>
    rw [Finset.union_empty]
    have h0 : tbg_gAvg (∅ : Finset α) γ g = g ∅ := by simp [tbg_gAvg]
    rw [h0]
    unfold tbg_gAvg
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun G hG => ?_
    dsimp only
    rw [Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hG), Finset.inter_empty]
    ring
  | insert b B hbB ih =>
    have hbA : b ∉ A := fun hb => Finset.disjoint_left.mp hAB hb (Finset.mem_insert_self b B)
    have hAB' : Disjoint A B := Finset.disjoint_of_subset_right (Finset.subset_insert b B) hAB
    have hbAB : b ∉ A ∪ B := by simp [hbA, hbB]
    rw [Finset.union_insert, tbs_gAvg_insert hbAB, tbs_gAvg_insert hbB]
    have h1 : tbg_gAvg (A ∪ B) γ (fun G => f (G ∩ A) * g (G ∩ insert b B)) =
        tbg_gAvg (A ∪ B) γ (fun G => f (G ∩ A) * g (G ∩ B)) := by
      unfold tbg_gAvg
      refine Finset.sum_congr rfl fun G hG => ?_
      have hbG : b ∉ G := fun h => hbAB (Finset.mem_powerset.mp hG h)
      dsimp only
      rw [Finset.inter_insert_of_notMem hbG]
    have h2 : tbg_gAvg (A ∪ B) γ
        (fun G => f (insert b G ∩ A) * g (insert b G ∩ insert b B)) =
        tbg_gAvg (A ∪ B) γ (fun G => f (G ∩ A) * (fun H => g (insert b H)) (G ∩ B)) := by
      unfold tbg_gAvg
      refine Finset.sum_congr rfl fun G _ => ?_
      dsimp only
      rw [Finset.insert_inter_of_notMem hbA, ← Finset.insert_inter_distrib]
    rw [h1, h2, ih hAB' g, ih hAB' (fun H => g (insert b H))]
    ring

omit [DecidableEq α] in
theorem tbs_gAvg_sum {ι : Type*} (S : Finset α) (γ : ℝ) (s : Finset ι)
    (F : ι → Finset α → ℝ) :
    tbg_gAvg S γ (fun G => ∑ i ∈ s, F i G) = ∑ i ∈ s, tbg_gAvg S γ (F i) := by
  unfold tbg_gAvg
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

omit [DecidableEq α] in
theorem tbs_gAvg_const_mul (S : Finset α) (γ c : ℝ) (F : Finset α → ℝ) :
    tbg_gAvg S γ (fun G => c * F G) = c * tbg_gAvg S γ F := by
  unfold tbg_gAvg
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun G _ => by ring

omit [DecidableEq α] in
theorem tbs_gAvg_sub (S : Finset α) (γ : ℝ) (F F' : Finset α → ℝ) :
    tbg_gAvg S γ (fun G => F G - F' G) = tbg_gAvg S γ F - tbg_gAvg S γ F' := by
  unfold tbg_gAvg
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun G _ => by ring

omit [DecidableEq α] in
theorem tbs_gAvg_nonneg (S : Finset α) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {F : Finset α → ℝ} (hF : ∀ G, 0 ≤ F G) : 0 ≤ tbg_gAvg S γ F := by
  have := tbg_gAvg_mono S hγ0 hγ1 (f := fun _ => (0 : ℝ)) (g := F) hF
  rwa [tbg_gAvg_const] at this

/-- `ℙ(no green site in A) = (1 - γ)^{|A|}`. -/
theorem tbs_gAvg_empty (A : Finset α) (γ : ℝ) :
    tbg_gAvg A γ (fun H => if H = ∅ then 1 else 0) = (1 - γ) ^ A.card := by
  unfold tbg_gAvg
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' A.powerset ∅]
  simp

/-- `ℙ(some green site in B) = 1 - (1 - γ)^{|B|}`. -/
theorem tbs_gAvg_nonempty (B : Finset α) (γ : ℝ) :
    tbg_gAvg B γ (fun H => if H = ∅ then 0 else 1) = 1 - (1 - γ) ^ B.card := by
  have h : (fun H : Finset α => if H = ∅ then (0 : ℝ) else 1) =
      fun H => (fun _ => (1 : ℝ)) H -
        (fun H : Finset α => if H = ∅ then (1 : ℝ) else 0) H := by
    funext H; by_cases hH : H = ∅ <;> simp [hH]
  rw [h, tbs_gAvg_sub, tbg_gAvg_const, tbs_gAvg_empty]

end GhostAlgebra

/-! ## G. Green-averaged (joint) diagrammatic bounds -/

/-- The **joint magnetization at `u` inside `S`**, `m_S(u) = ⟪ℙ(u → G in S)⟫_S`: the
probability,
under bonds and the green field on `S` of density `γ`, that `u` is joined inside `S` to a green
site. -/
noncomputable def tbs_mJ (p : ℝ≥0) (hp : p ≤ 1) (S : Finset (Site d)) (γ : ℝ)
    (u : Site d) : ℝ :=
  tbg_gAvg S γ fun G =>
    (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real (tbs_toG (S : Set (Site d)) u G)

/-- Only the green sites inside `T` matter for `{z → G in T}`. -/
theorem tbs_toG_inter (T : Finset (Site d)) (z : Site d) (G : Finset (Site d)) :
    tbs_toG (T : Set (Site d)) z G = tbs_toG (T : Set (Site d)) z (G ∩ T) := by
  ext ω
  simp only [tbs_toG, Set.mem_iUnion, Finset.mem_inter]
  constructor
  · rintro ⟨g, hg, h⟩
    exact ⟨g, ⟨hg, Finset.mem_coe.mp h.2.1⟩, h⟩
  · rintro ⟨g, hg, h⟩
    exact ⟨g, hg.1, h⟩

/-- A ghost average is monotone in the integrand on subsets of the window. -/
theorem tbs_gAvg_mono_of_subset {α : Type*} (S : Finset α) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {f g : Finset α → ℝ} (hfg : ∀ G ⊆ S, f G ≤ g G) :
    tbg_gAvg S γ f ≤ tbg_gAvg S γ g := by
  unfold tbg_gAvg
  refine Finset.sum_le_sum fun G hG => mul_le_mul_of_nonneg_left (hfg G
    (Finset.mem_powerset.mp hG)) ?_
  have : 0 ≤ 1 - γ := by linarith
  positivity

/-- A ghost average over `T ⊆ S` of a connection event inside `T`, as an average over `S`. -/
theorem tbs_gAvg_toG_window (p : ℝ≥0) (hp : p ≤ 1) {T S : Finset (Site d)} (hTS : T ⊆ S)
    (γ : ℝ) (F : Finset (Site d) → Set (ConfigSpace (Sym2 (Site d))))
    (hF : ∀ G, F G = F (G ∩ T)) :
    tbg_gAvg T γ (fun G => (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real (F G)) =
      tbg_gAvg S γ (fun G => (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real (F G)) := by
  classical
  rw [← tbg_gAvg_inter hTS γ (fun G => (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
    (F G))]
  unfold tbg_gAvg
  exact Finset.sum_congr rfl fun G _ => by dsimp only; rw [← hF G]

/-- `m_{S \ K}(z) ≤ m_S(z)`. -/
theorem tbs_mJ_sdiff_le (p : ℝ≥0) (hp : p ≤ 1) (S K : Finset (Site d)) {γ : ℝ}
    (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (z : Site d) : tbs_mJ p hp (S \ K) γ z ≤ tbs_mJ p hp S γ z := by
  classical
  unfold tbs_mJ
  rw [tbs_gAvg_toG_window p hp Finset.sdiff_subset γ _ (tbs_toG_inter (S \ K) z)]
  refine tbg_gAvg_mono S hγ0 hγ1 fun G => measureReal_mono (tbs_toG_mono ?_ z G)
  simp only [Finset.coe_sdiff]; exact Set.sdiff_subset

/-- **Joint BK reversal** (Barsky–Aizenman (1991), (2.12), green field averaged):
`m_{S \ K}(z) ≥ m_S(z) - ∑_{u ∈ K} ℙ(z ↔ u in S) m_S(u)`. -/
theorem tbs_mJ_sdiff_ge (p : ℝ≥0) (hp : p ≤ 1) (S K : Finset (Site d)) {γ : ℝ}
    (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (z : Site d) :
    tbs_mJ p hp S γ z - ∑ u ∈ K, (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        (withinConnEvent d (S : Set (Site d)) z u) * tbs_mJ p hp S γ u ≤
      tbs_mJ p hp (S \ K) γ z := by
  classical
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) p hp
  unfold tbs_mJ
  rw [tbs_gAvg_toG_window p hp Finset.sdiff_subset γ _ (tbs_toG_inter (S \ K) z)]
  simp only [← tbs_gAvg_const_mul, ← tbs_gAvg_sum, ← tbs_gAvg_sub]
  refine tbg_gAvg_mono S hγ0 hγ1 fun G => ?_
  have := tbs_bk_reversal_toG p hp S K G z
  linarith

/-- **Joint tree-graph bound** (Barsky–Aizenman (1991), (2.13), green field averaged):
`⟪ℙ(y ↔ u, y → G)⟫_S ≤ ∑_{v ∈ S} ℙ(y ↔ v) ℙ(v ↔ u) m_S(v)`. -/
theorem tbs_treeGraph_mJ (p : ℝ≥0) (hp : p ≤ 1) (S : Finset (Site d)) {γ : ℝ}
    (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (y u : Site d) :
    tbg_gAvg S γ (fun G => (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        (withinConnEvent d (S : Set (Site d)) y u ∩ tbs_toG (S : Set (Site d)) y G)) ≤
      ∑ v ∈ S, (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (withinConnEvent d (S : Set (Site d)) y v) *
        (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (withinConnEvent d (S : Set (Site d)) v u) * tbs_mJ p hp S γ v := by
  unfold tbs_mJ
  simp only [← tbs_gAvg_const_mul, ← tbs_gAvg_sum]
  exact tbg_gAvg_mono S hγ0 hγ1 fun G => tbs_treeGraph_toG p hp S G y u

/-- **Joint green-free tree-graph bound** (Barsky–Aizenman (1991), (2.14), green field
averaged):
`⟪ℙ(o ↔ x, o ↔ u, o ↛ G)⟫_S
  ≤ ∑_{v ∈ S} ⟪ℙ(o ↔ v, o ↛ G)⟫_S ℙ(v ↔ x) ℙ(v ↔ u)`. -/
theorem tbs_treeGraph_greenFree_avg (p : ℝ≥0) (hp : p ≤ 1) (S : Finset (Site d)) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (o x u : Site d) :
    tbg_gAvg S γ (fun G => (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        ((withinConnEvent d (S : Set (Site d)) o x ∩ withinConnEvent d (S : Set (Site d)) o u) ∩
          (tbs_toG (S : Set (Site d)) o G)ᶜ)) ≤
      ∑ v ∈ S, tbg_gAvg S γ (fun G => (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (withinConnEvent d (S : Set (Site d)) o v ∩ (tbs_toG (S : Set (Site d)) o G)ᶜ)) *
        (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (withinConnEvent d (S : Set (Site d)) v x) *
        (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (withinConnEvent d (S : Set (Site d)) v u) := by
  have hcomm : ∀ v,
      tbg_gAvg S γ (fun G => (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (withinConnEvent d (S : Set (Site d)) o v ∩ (tbs_toG (S : Set (Site d)) o G)ᶜ)) *
        (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (withinConnEvent d (S : Set (Site d)) v x) *
        (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (withinConnEvent d (S : Set (Site d)) v u) =
      tbg_gAvg S γ (fun G => ((bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (withinConnEvent d (S : Set (Site d)) v x) *
        (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (withinConnEvent d (S : Set (Site d)) v u)) *
        (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (withinConnEvent d (S : Set (Site d)) o v ∩ (tbs_toG (S : Set (Site d)) o G)ᶜ)) := by
    intro v
    rw [tbs_gAvg_const_mul]; ring
  simp only [hcomm, ← tbs_gAvg_sum]
  refine tbs_gAvg_mono_of_subset S hγ0 hγ1 fun G hG => ?_
  refine (tbs_treeGraph_greenFree p hp hG o x u).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun v _ => by ring

/-- **Cluster sums.** If on each `{C_T(o) = B}` an event `E` holds exactly when `P B`, then
`ℙ(E) = ∑_{B ⊆ T, P B} ℙ(C_T(o) = B)`. -/
theorem tbs_prob_eq_sum_cluster (p : ℝ≥0) (hp : p ≤ 1) {T : Finset (Site d)} {o : Site d}
    (hoT : o ∈ (T : Set (Site d))) (E : Set (ConfigSpace (Sym2 (Site d))))
    (P : Finset (Site d) → Prop) [DecidablePred P]
    (hE : ∀ B ∈ T.powerset, ∀ ω ∈ clusterEvent d (T : Set (Site d)) o (B : Set (Site d)),
      (ω ∈ E ↔ P B)) :
    (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real E =
      ∑ B ∈ T.powerset.filter P, (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        (clusterEvent d (T : Set (Site d)) o (B : Set (Site d))) := by
  classical
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) p hp
  have hpiece : ∀ B ∈ T.powerset,
      clusterEvent d (T : Set (Site d)) o (B : Set (Site d)) ∩ E =
        if P B then clusterEvent d (T : Set (Site d)) o (B : Set (Site d)) else ∅ := by
    intro B hB
    ext ω
    by_cases hP : P B
    · simp only [hP, ↓reduceIte, Set.mem_inter_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, (hE B hB ω h).mpr hP⟩⟩
    · simp only [hP, ↓reduceIte, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun h h' => hP ((hE B hB ω h).mp h')
  have hcover : E =
      ⋃ B ∈ T.powerset, clusterEvent d (T : Set (Site d)) o (B : Set (Site d)) ∩ E := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, exists_and_right, exists_prop]
    refine ⟨fun hω => ⟨⟨T.filter (· ∈ clusterWithin d ω (T : Set (Site d)) o),
      Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩, hω⟩, fun h => h.2⟩
    change clusterWithin d ω (T : Set (Site d)) o = _
    ext y
    simp only [Finset.coe_filter, Set.mem_ofPred_eq]
    exact ⟨fun hy => ⟨Finset.mem_coe.mp hy.1, hy⟩, fun hy => hy.2⟩
  have hdisj : (T.powerset : Set (Finset (Site d))).PairwiseDisjoint
      (fun B => clusterEvent d (T : Set (Site d)) o (B : Set (Site d)) ∩ E) := by
    intro B _ B' _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨hB, _⟩ ⟨hB', _⟩
    exact hne (Finset.coe_inj.mp ((hB : clusterWithin d ω _ _ = _).symm.trans hB'))
  conv_lhs => rw [hcover]
  rw [measureReal_biUnion_finset hdisj (fun B hB => by
    rw [hpiece B hB]; split_ifs
    · exact tbs_measurableSet_clusterEvent hoT B
    · exact MeasurableSet.empty) fun _ _ => measure_ne_top _ _, Finset.sum_filter]
  refine Finset.sum_congr rfl fun B hB => ?_
  rw [hpiece B hB]
  split_ifs <;> simp

/-- On `{C_T(o) = B}`, `o → G` inside `T` iff `B` meets `G`. -/
theorem tbs_toG_iff_of_cluster {T : Set (Site d)} {o : Site d} {B G : Finset (Site d)}
    {ω : ConfigSpace (Sym2 (Site d))} (hω : ω ∈ clusterEvent d T o (B : Set (Site d))) :
    ω ∈ tbs_toG T o G ↔ ¬ Disjoint B G := by
  have hB : clusterWithin d ω T o = B := hω
  simp only [tbs_toG, Set.mem_iUnion, Finset.not_disjoint_iff]
  refine exists_congr fun g => ?_
  rw [anT_mem_within_iff_cluster, hB, Finset.mem_coe]
  exact ⟨fun ⟨hg, h⟩ => ⟨h, hg⟩, fun ⟨h, hg⟩ => ⟨hg, h⟩⟩

/-- **Joint cluster form of `⟪ℙ(y ↔ u, y → G)⟫`**: for `y ∈ T`,
`⟪ℙ(y ↔ u, y → G in T)⟫_T = ∑_{B ∋ y, u} ℙ(C_T(y) = B) (1 - (1 - γ)^{|B|})`. -/
theorem tbs_gAvg_conn_toG_eq (p : ℝ≥0) (hp : p ≤ 1) {T : Finset (Site d)} {y : Site d}
    (hyT : y ∈ (T : Set (Site d))) (γ : ℝ) (u : Site d) :
    tbg_gAvg T γ (fun G => (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        (withinConnEvent d (T : Set (Site d)) y u ∩ tbs_toG (T : Set (Site d)) y G)) =
      ∑ B ∈ T.powerset.filter (fun B => y ∈ B ∧ u ∈ B),
        (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (clusterEvent d (T : Set (Site d)) y (B : Set (Site d))) *
        (1 - (1 - γ) ^ B.card) := by
  classical
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) p hp
  have hyB : ∀ B ∈ T.powerset,
      ∀ ω ∈ clusterEvent d (T : Set (Site d)) y (B : Set (Site d)),
      y ∈ B := by
    intro B _ ω hω
    rw [← Finset.mem_coe, ← (hω : clusterWithin d ω _ y = _)]
    exact ⟨hyT, hyT, connectedWithin_refl ω _ ⟨y, hyT⟩⟩
  have hG : ∀ G, μ.real (withinConnEvent d (T : Set (Site d)) y u ∩
      tbs_toG (T : Set (Site d)) y G)
      = ∑ B ∈ T.powerset.filter (fun B => y ∈ B ∧ u ∈ B),
        μ.real (clusterEvent d (T : Set (Site d)) y (B : Set (Site d))) *
          (fun H => if H = ∅ then (0 : ℝ) else 1) (G ∩ B) := by
    intro G
    rw [tbs_prob_eq_sum_cluster p hp hyT _ (fun B => (y ∈ B ∧ u ∈ B) ∧ ¬ Disjoint B G)
      (fun B hB ω hω => by
        rw [Set.mem_inter_iff, anT_mem_within_iff_cluster, (hω : clusterWithin d ω _ y = _),
          Finset.mem_coe, tbs_toG_iff_of_cluster hω]
        exact ⟨fun h => ⟨⟨hyB B hB ω hω, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩),
      ← Finset.filter_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun B _ => ?_
    have : (G ∩ B = ∅) ↔ Disjoint B G := by
      rw [Finset.disjoint_iff_inter_eq_empty, Finset.inter_comm]
    by_cases h : Disjoint B G
    · simp [h, this.mpr h]
    · have h' : ¬ G ∩ B = ∅ := fun h' => h (this.mp h')
      simp only [h, h', not_false_eq_true, ↓reduceIte, mul_one]
      rfl
  simp only [hG]
  rw [tbs_gAvg_sum]
  refine Finset.sum_congr rfl fun B hB => ?_
  have hBT : B ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1
  rw [tbs_gAvg_const_mul, tbg_gAvg_inter hBT γ (fun H => if H = ∅ then (0 : ℝ) else 1),
    tbs_gAvg_nonempty]

/-- **Joint cluster form of the green-free two-point function**: for `0 ∈ S`,
`⟪ℙ(0 ↔ x, 0 ↔ u, 0 ↛ G)⟫_S = ∑_{A ∋ x, u} ℙ(C_S(0) = A) (1 - γ)^{|A|}`. -/
theorem tbs_gAvg_greenFree_eq (p : ℝ≥0) (hp : p ≤ 1) {S : Finset (Site d)}
    (hoS : origin d ∈ (S : Set (Site d))) (γ : ℝ) (x u : Site d) :
    tbg_gAvg S γ (fun G => (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        ((withinConnEvent d (S : Set (Site d)) (origin d) x ∩
          withinConnEvent d (S : Set (Site d)) (origin d) u) ∩
          (tbs_toG (S : Set (Site d)) (origin d) G)ᶜ)) =
      ∑ A ∈ S.powerset.filter (fun A => x ∈ A ∧ u ∈ A),
        (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (clusterEvent d (S : Set (Site d)) (origin d) (A : Set (Site d))) *
          (1 - γ) ^ A.card := by
  classical
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) p hp
  have hG : ∀ G, μ.real ((withinConnEvent d (S : Set (Site d)) (origin d) x ∩
          withinConnEvent d (S : Set (Site d)) (origin d) u) ∩
          (tbs_toG (S : Set (Site d)) (origin d) G)ᶜ)
      = ∑ A ∈ S.powerset.filter (fun A => x ∈ A ∧ u ∈ A),
        μ.real (clusterEvent d (S : Set (Site d)) (origin d) (A : Set (Site d))) *
          (fun H => if H = ∅ then (1 : ℝ) else 0) (G ∩ A) := by
    intro G
    rw [tbs_prob_eq_sum_cluster p hp hoS _ (fun A => (x ∈ A ∧ u ∈ A) ∧ Disjoint A G)
      (fun A _ ω hω => by
        rw [Set.mem_inter_iff, Set.mem_inter_iff, Set.mem_compl_iff,
          anT_within_iff_of_cluster hω, anT_within_iff_of_cluster hω,
          tbs_toG_iff_of_cluster hω, not_not]),
      ← Finset.filter_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun A _ => ?_
    have : (G ∩ A = ∅) ↔ Disjoint A G := by
      rw [Finset.disjoint_iff_inter_eq_empty, Finset.inter_comm]
    by_cases h : Disjoint A G
    · simp only [h, this.mpr h, ↓reduceIte, mul_one]
      rfl
    · have h' : ¬ G ∩ A = ∅ := fun h' => h (this.mp h')
      simp [h, h']
  simp only [hG]
  rw [tbs_gAvg_sum]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hAS : A ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
  rw [tbs_gAvg_const_mul, tbg_gAvg_inter hAS γ (fun H => if H = ∅ then (1 : ℝ) else 0),
    tbs_gAvg_empty]

/-! ## H. The per-site lower bound of Lemma 3.4 (BA91 (3.15)–(3.16), in a box) -/

/-- **Factorisation of the green weights.** For `A ⊆ S`, `B ⊆ S \ A` and `R = (S \ A) \ B`,
`⟪[G ∩ A = ∅] [G ∩ B ≠ ∅] h(G ∩ R)⟫_S
  = (1 - γ)^{|A|} (1 - (1 - γ)^{|B|}) ⟪h⟫_R`. -/
theorem tbs_gAvg_split {S A B : Finset (Site d)} (hAS : A ⊆ S) (hBS : B ⊆ S \ A) (γ : ℝ)
    (h : Finset (Site d) → ℝ) :
    tbg_gAvg S γ (fun G => (if G ∩ A = ∅ then (1 : ℝ) else 0) *
        ((if G ∩ B = ∅ then (0 : ℝ) else 1) * h (G ∩ ((S \ A) \ B)))) =
      (1 - γ) ^ A.card * ((1 - (1 - γ) ^ B.card) * tbg_gAvg ((S \ A) \ B) γ h) := by
  set R := (S \ A) \ B
  have hBR : Disjoint B R := Finset.disjoint_sdiff
  have hA_BR : Disjoint A (B ∪ R) := by
    rw [Finset.disjoint_union_right]
    exact ⟨Finset.disjoint_of_subset_right hBS Finset.disjoint_sdiff,
      Finset.disjoint_of_subset_right Finset.sdiff_subset Finset.disjoint_sdiff⟩
  have hS : S = A ∪ (B ∪ R) := by
    rw [Finset.union_sdiff_of_subset hBS, Finset.union_sdiff_of_subset hAS]
  have hfun : (fun G => (if G ∩ A = ∅ then (1 : ℝ) else 0) *
      ((if G ∩ B = ∅ then (0 : ℝ) else 1) * h (G ∩ R))) =
      fun G => (fun H => if H = ∅ then (1 : ℝ) else 0) (G ∩ A) *
        (fun H => (fun H => if H = ∅ then (0 : ℝ) else 1) (H ∩ B) * h (H ∩ R))
          (G ∩ (B ∪ R)) := by
    funext G
    simp only
    rw [Finset.inter_assoc, Finset.inter_assoc,
      Finset.inter_eq_right.mpr Finset.subset_union_left,
      Finset.inter_eq_right.mpr Finset.subset_union_right]
  rw [hfun, hS]
  have e1 := tbs_gAvg_mul hA_BR γ (fun H => if H = ∅ then (1 : ℝ) else 0)
    (fun H => (fun H => if H = ∅ then (0 : ℝ) else 1) (H ∩ B) * h (H ∩ R))
  have e2 := tbs_gAvg_mul hBR γ (fun H => if H = ∅ then (0 : ℝ) else 1) h
  convert e1 using 1
  rw [e2, tbs_gAvg_empty, tbs_gAvg_nonempty]

/-- **Averaged cluster lower bound** (Barsky–Aizenman (1991), (3.15), green field averaged):
`⟪ℙ(𝓔_s(x, y, z))⟫_S ≥ ∑_{A ∋ x, A ∌ y} ℙ(C(0) = A) (1 - γ)^{|A|}
∑_{B ⊆ S \ A, B ∋ y} ℙ(C_{S \ A}(y) = B) (1 - (1 - γ)^{|B|}) m_{(S \ A) \ B}(z)`. -/
theorem tbs_Es_avg_ge (p : ℝ≥0) (hp : p ≤ 1) {S : Finset (Site d)}
    (hoS : origin d ∈ (S : Set (Site d))) {y : Site d} (hyS : y ∈ S) (x z : Site d) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ∑ A ∈ S.powerset.filter (fun A => x ∈ A ∧ y ∉ A),
        (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (clusterEvent d (S : Set (Site d)) (origin d) (A : Set (Site d))) *
        ((1 - γ) ^ A.card *
          ∑ B ∈ (S \ A).powerset.filter (fun B => y ∈ B),
            (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
              (clusterEvent d ((S \ A : Finset (Site d)) : Set (Site d)) y (B : Set (Site d))) *
            ((1 - (1 - γ) ^ B.card) * tbs_mJ p hp ((S \ A) \ B) γ z)) ≤
      tbg_gAvg S γ (fun G => (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        (tbs_Es (S : Set (Site d)) G x y z)) := by
  classical
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) p hp
  set IA := S.powerset.filter (fun A => x ∈ A ∧ y ∉ A)
  set IB : Finset (Site d) → Finset (Finset (Site d)) := fun A =>
    (S \ A).powerset.filter (fun B => y ∈ B)
  set φ : Finset (Site d) → Finset (Site d) → Finset (Site d) → ℝ := fun A B G =>
    (if G ∩ A = ∅ then (1 : ℝ) else 0) * ((if G ∩ B = ∅ then (0 : ℝ) else 1) *
      μ.real (tbs_toG (((S \ A) \ B : Finset (Site d)) : Set (Site d)) z (G ∩ ((S \ A) \ B))))
  have hdisj : ∀ (A G : Finset (Site d)), (G ∩ A = ∅) ↔ Disjoint A G := fun A G => by
    rw [Finset.disjoint_iff_inter_eq_empty, Finset.inter_comm]
  -- per green set
  have hper : ∀ G, ∑ A ∈ IA, μ.real (clusterEvent d (S : Set (Site d)) (origin d)
      (A : Set (Site d))) * ∑ B ∈ IB A, μ.real (clusterEvent d ((S \ A : Finset (Site d)) :
        Set (Site d)) y (B : Set (Site d))) * φ A B G ≤
      μ.real (tbs_Es (S : Set (Site d)) G x y z) := by
    intro G
    refine le_trans ?_ (tbs_Es_ge p hp hoS hyS (G := G) x z)
    have hφ : ∀ A B, φ A B G = if Disjoint A G ∧ ¬ Disjoint B G then
        μ.real (tbs_toG (((S \ A) \ B : Finset (Site d)) : Set (Site d)) z G) else 0 := by
      intro A B
      simp only [φ, ← tbs_toG_inter, hdisj]
      by_cases h1 : Disjoint A G <;> by_cases h2 : Disjoint B G <;> simp [h1, h2]
    simp only [hφ]
    rw [show S.powerset.filter (fun A => x ∈ A ∧ y ∉ A ∧ Disjoint A G) =
      IA.filter (fun A => Disjoint A G) by
        rw [Finset.filter_filter]; congr 1; ext A; tauto,
      Finset.sum_filter (s := IA) (p := fun A => Disjoint A G)]
    refine Finset.sum_le_sum fun A _ => ?_
    by_cases hA : Disjoint A G
    · simp only [hA, true_and, ↓reduceIte]
      refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
      rw [← Finset.sum_filter_add_sum_filter_not (IB A) (fun B => ¬ Disjoint B G)]
      have h0 : ∑ B ∈ (IB A).filter (fun B => ¬ ¬ Disjoint B G), μ.real (clusterEvent d
          ((S \ A : Finset (Site d)) : Set (Site d)) y (B : Set (Site d))) *
          (if ¬ Disjoint B G then μ.real (tbs_toG (((S \ A) \ B : Finset (Site d)) :
            Set (Site d)) z G) else 0) = 0 :=
        Finset.sum_eq_zero fun B hB => by
          simp [not_not.mp (Finset.mem_filter.mp hB).2]
      rw [h0, add_zero]
      refine (Finset.sum_le_sum fun B hB => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (f := fun B : Finset (Site d) => μ.real
          (clusterEvent d ((S \ A : Finset (Site d)) : Set (Site d)) y (B : Set (Site d))) *
          μ.real (tbs_toG (((S \ A) \ B : Finset (Site d)) : Set (Site d)) z G)) ?_
          fun B _ _ => mul_nonneg measureReal_nonneg measureReal_nonneg)
      · simp [(Finset.mem_filter.mp hB).2]
      · intro B hB
        simp only [IB, Finset.mem_filter] at hB ⊢
        exact ⟨hB.1.1, hB.2⟩
    · simp [hA]
  -- average
  refine le_trans (le_of_eq ?_) (tbs_gAvg_mono_of_subset S hγ0 hγ1 fun G _ => hper G)
  rw [tbs_gAvg_sum]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hAS : A ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
  rw [tbs_gAvg_const_mul, tbs_gAvg_sum]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun B hB => ?_
  have hBS : B ⊆ S \ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1
  rw [tbs_gAvg_const_mul, tbs_gAvg_split hAS hBS γ
    (fun H => μ.real (tbs_toG (((S \ A) \ B : Finset (Site d)) : Set (Site d)) z H))]
  unfold tbs_mJ
  ring

/-- `ℙ(y ↔ y inside S) = 1` for `y ∈ S`. -/
theorem tbs_conn_self (p : ℝ≥0) (hp : p ≤ 1) {S : Finset (Site d)} {y : Site d}
    (hyS : y ∈ (S : Set (Site d))) :
    (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
      (withinConnEvent d (S : Set (Site d)) y y) = 1 := by
  have : withinConnEvent d (S : Set (Site d)) y y = Set.univ :=
    Set.eq_univ_of_forall fun ω => ⟨hyS, hyS, connectedWithin_refl ω _ ⟨y, hyS⟩⟩
  rw [this, probReal_univ]

/-- **The `B`-sum for a fixed cluster `A` of the origin** (Barsky–Aizenman (1991), (3.16) and the
bounds before it): for `y ∈ S \ A`,
`∑_{B ∋ y} ℙ(C_{S \ A}(y) = B) (1 - (1 - γ)^{|B|}) m_{(S \ A) \ B}(z)
  ≥ (m(y) - ∑_{u ∈ A} τ(y, u) m(u)) m(z) - m(y) ∑_{u ∈ A} τ(z, u) m(u)
    - ∑_{u ∈ S} τ(z, u) m(u) ∑_{v ∈ S} τ(y, v) τ(v, u) m(v)`,
with `m = m_S` and `τ` the connection probabilities inside `S`. -/
theorem tbs_Bsum_ge (p : ℝ≥0) (hp : p ≤ 1) {S A : Finset (Site d)} {y : Site d}
    (hyS : y ∈ S) (hyA : y ∉ A) (z : Site d) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (tbs_mJ p hp S γ y - ∑ u ∈ A, (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (withinConnEvent d (S : Set (Site d)) y u) * tbs_mJ p hp S γ u) * tbs_mJ p hp S γ z -
        tbs_mJ p hp S γ y * ∑ u ∈ A, (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (withinConnEvent d (S : Set (Site d)) z u) * tbs_mJ p hp S γ u -
        ∑ u ∈ S, (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
            (withinConnEvent d (S : Set (Site d)) z u) * tbs_mJ p hp S γ u *
          ∑ v ∈ S, (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
              (withinConnEvent d (S : Set (Site d)) y v) *
            (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
              (withinConnEvent d (S : Set (Site d)) v u) * tbs_mJ p hp S γ v ≤
      ∑ B ∈ (S \ A).powerset.filter (fun B => y ∈ B),
        (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (clusterEvent d ((S \ A : Finset (Site d)) : Set (Site d)) y (B : Set (Site d))) *
        ((1 - (1 - γ) ^ B.card) * tbs_mJ p hp ((S \ A) \ B) γ z) := by
  classical
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) p hp
  set T := S \ A
  set τ : Site d → Site d → ℝ := fun a b =>
    μ.real (withinConnEvent d (S : Set (Site d)) a b)
  set m : Site d → ℝ := fun u => tbs_mJ p hp S γ u
  set IB := T.powerset.filter (fun B => y ∈ B)
  set c : Finset (Site d) → ℝ := fun B =>
    μ.real (clusterEvent d (T : Set (Site d)) y (B : Set (Site d)))
  set e : Finset (Site d) → ℝ := fun B => 1 - (1 - γ) ^ B.card
  have hyT : y ∈ (T : Set (Site d)) := Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hyS, hyA⟩)
  have hm0 : ∀ u, 0 ≤ m u := fun u =>
    tbs_gAvg_nonneg S hγ0 hγ1 fun _ => measureReal_nonneg
  have hτ0 : ∀ a b, 0 ≤ τ a b := fun _ _ => measureReal_nonneg
  have he0 : ∀ B : Finset (Site d), 0 ≤ e B := fun B => by
    have h1 : 0 ≤ 1 - γ := by linarith
    have h2 : (1 - γ) ^ B.card ≤ 1 := pow_le_one₀ h1 (by linarith)
    simp only [e]; linarith
  have hce0 : ∀ B, 0 ≤ c B * e B := fun B => mul_nonneg measureReal_nonneg (he0 B)
  set sAy := ∑ u ∈ A, τ y u * m u
  set sAz := ∑ u ∈ A, τ z u * m u
  have hsAz : 0 ≤ sAz := Finset.sum_nonneg fun u _ => mul_nonneg (hτ0 _ _) (hm0 _)
  -- (2.12) for z off `A ∪ B`
  have hz : ∀ B ∈ IB, m z - sAz - ∑ u ∈ B, τ z u * m u ≤
      tbs_mJ p hp ((S \ A) \ B) γ z := by
    intro B hB
    have hBT : B ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1
    have hAB : Disjoint A B := Finset.disjoint_of_subset_right hBT Finset.disjoint_sdiff
    have := tbs_mJ_sdiff_ge p hp S (A ∪ B) hγ0 hγ1 z
    have e : S \ (A ∪ B) = (S \ A) \ B := by
      ext v; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
    rw [Finset.sum_union hAB, e] at this
    simp only [m, τ, sAz]
    linarith
  -- the mass and the `u`-weights of the `B`-sum
  have hmass : ∑ B ∈ IB, c B * e B = tbs_mJ p hp T γ y := by
    have h := tbs_gAvg_conn_toG_eq p hp hyT γ y
    have hW : ∀ G, withinConnEvent d (T : Set (Site d)) y y ∩ tbs_toG (T : Set (Site d)) y G =
        tbs_toG (T : Set (Site d)) y G := fun G =>
      Set.inter_eq_right.mpr fun ω _ => ⟨hyT, hyT, connectedWithin_refl ω _ ⟨y, hyT⟩⟩
    have hfilt : T.powerset.filter (fun B => y ∈ B ∧ y ∈ B) = IB :=
      Finset.filter_congr fun B _ => and_self_iff
    rw [hfilt] at h
    unfold tbs_mJ
    rw [← h]
    exact congrArg (tbg_gAvg T γ) (funext fun G => by rw [hW G])
  have hweight : ∀ u, ∑ B ∈ IB.filter (fun B => u ∈ B), c B * e B ≤
      ∑ v ∈ S, τ y v * τ v u * m v := by
    intro u
    have h := tbs_gAvg_conn_toG_eq p hp hyT γ u
    rw [← Finset.filter_filter] at h
    rw [← h, tbs_gAvg_toG_window p hp (Finset.sdiff_subset : T ⊆ S) γ
      (fun G => withinConnEvent d (T : Set (Site d)) y u ∩ tbs_toG (T : Set (Site d)) y G)
      (fun G => by rw [← tbs_toG_inter])]
    have hTS : (T : Set (Site d)) ⊆ S := by
      simp only [T, Finset.coe_sdiff]; exact Set.sdiff_subset
    refine (tbg_gAvg_mono S hγ0 hγ1 fun G => measureReal_mono
      (Set.inter_subset_inter (tbr_withinConnEvent_mono hTS y u)
        (tbs_toG_mono hTS y G))).trans ?_
    exact tbs_treeGraph_mJ p hp S hγ0 hγ1 y u
  -- the `IIIB` sum
  have hIIIB : ∑ B ∈ IB, c B * e B * ∑ u ∈ B, τ z u * m u ≤
      ∑ u ∈ S, τ z u * m u * ∑ v ∈ S, τ y v * τ v u * m v := by
    calc ∑ B ∈ IB, c B * e B * ∑ u ∈ B, τ z u * m u
        = ∑ B ∈ IB, ∑ u ∈ T, (if u ∈ B then c B * e B * (τ z u * m u) else 0) := by
          refine Finset.sum_congr rfl fun B hB => ?_
          have hBT : B ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hBT,
            Finset.mul_sum]
      _ = ∑ u ∈ T, τ z u * m u * ∑ B ∈ IB.filter (fun B => u ∈ B), c B * e B := by
          refine Finset.sum_comm.trans (Finset.sum_congr rfl fun u _ => ?_)
          rw [Finset.sum_filter (s := IB) (p := fun B => u ∈ B), Finset.mul_sum]
          refine Finset.sum_congr rfl fun B _ => ?_
          split_ifs <;> ring
      _ ≤ ∑ u ∈ T, τ z u * m u * ∑ v ∈ S, τ y v * τ v u * m v :=
          Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hweight u)
            (mul_nonneg (hτ0 _ _) (hm0 _))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun u _ _ =>
          mul_nonneg (mul_nonneg (hτ0 _ _) (hm0 _)) (Finset.sum_nonneg fun v _ =>
            mul_nonneg (mul_nonneg (hτ0 _ _) (hτ0 _ _)) (hm0 _))
  -- `m_T(y)` lies in `[m(y) - sAy, m(y)]`
  have hmT1 : m y - sAy ≤ tbs_mJ p hp T γ y := tbs_mJ_sdiff_ge p hp S A hγ0 hγ1 y
  have hmT2 : tbs_mJ p hp T γ y ≤ m y := tbs_mJ_sdiff_le p hp S A hγ0 hγ1 y
  have hmT0 : 0 ≤ tbs_mJ p hp T γ y := tbs_gAvg_nonneg T hγ0 hγ1 fun _ => measureReal_nonneg
  calc (m y - sAy) * m z - m y * sAz -
        ∑ u ∈ S, τ z u * m u * ∑ v ∈ S, τ y v * τ v u * m v
      ≤ tbs_mJ p hp T γ y * (m z - sAz) -
          ∑ B ∈ IB, c B * e B * ∑ u ∈ B, τ z u * m u := by
        have h1 : (m y - sAy) * m z ≤ tbs_mJ p hp T γ y * m z :=
          mul_le_mul_of_nonneg_right hmT1 (hm0 z)
        have h2 : tbs_mJ p hp T γ y * sAz ≤ m y * sAz := mul_le_mul_of_nonneg_right hmT2 hsAz
        nlinarith [hIIIB]
    _ = ∑ B ∈ IB, c B * e B * (m z - sAz - ∑ u ∈ B, τ z u * m u) := by
        rw [← hmass, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun B _ => by ring
    _ ≤ ∑ B ∈ IB, c B * (e B * tbs_mJ p hp ((S \ A) \ B) γ z) :=
        Finset.sum_le_sum fun B hB => by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left (hz B hB) (hce0 B)

/-- The **green-free pair connection** `τ₂_S(x, u) = ⟪ℙ(0 ↔ x, 0 ↔ u, 0 ↛ G)⟫_S`; on
the
diagonal, `τ₂_S(x, x)` is the green-free two-point function, whose sum over `x` is `∂_h M`. -/
noncomputable def tbs_tau2 (p : ℝ≥0) (hp : p ≤ 1) (S : Finset (Site d)) (γ : ℝ)
    (x u : Site d) :
    ℝ :=
  tbg_gAvg S γ fun G => (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
    ((withinConnEvent d (S : Set (Site d)) (origin d) x ∩
      withinConnEvent d (S : Set (Site d)) (origin d) u) ∩
      (tbs_toG (S : Set (Site d)) (origin d) G)ᶜ)

/-- The probability of the point-split event under bonds and green field,
`P_S(x, y, z) = ⟪ℙ(𝓔_s(x, y, z))⟫_S`. -/
noncomputable def tbs_PEs (p : ℝ≥0) (hp : p ≤ 1) (S : Finset (Site d)) (γ : ℝ)
    (x y z : Site d) :
    ℝ :=
  tbg_gAvg S γ fun G => (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
    (tbs_Es (S : Set (Site d)) G x y z)

/-- `∑_{A ∋ x} w(A) ∑_{u ∈ A} g(u) = ∑_{u ∈ S} g(u) τ₂(x, u)`, with
`w(A) = ℙ(C_S(0) = A) (1 - γ)^{|A|}`. -/
theorem tbs_sum_cluster_weight (p : ℝ≥0) (hp : p ≤ 1) {S : Finset (Site d)}
    (hoS : origin d ∈ (S : Set (Site d))) (γ : ℝ) (x : Site d) (g : Site d → ℝ) :
    ∑ A ∈ S.powerset.filter (fun A => x ∈ A),
        (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (clusterEvent d (S : Set (Site d)) (origin d) (A : Set (Site d))) * (1 - γ) ^ A.card *
        ∑ u ∈ A, g u =
      ∑ u ∈ S, g u * tbs_tau2 p hp S γ x u := by
  classical
  set w : Finset (Site d) → ℝ := fun A =>
    (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
      (clusterEvent d (S : Set (Site d)) (origin d) (A : Set (Site d))) * (1 - γ) ^ A.card
  calc ∑ A ∈ S.powerset.filter (fun A => x ∈ A), w A * ∑ u ∈ A, g u
      = ∑ A ∈ S.powerset.filter (fun A => x ∈ A), ∑ u ∈ S,
          (if u ∈ A then w A * g u else 0) := by
        refine Finset.sum_congr rfl fun A hA => ?_
        have hAS : A ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hAS,
          Finset.mul_sum]
    _ = ∑ u ∈ S, g u * ∑ A ∈ S.powerset.filter (fun A => x ∈ A ∧ u ∈ A), w A := by
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun u _ => ?_)
        rw [← Finset.filter_filter, Finset.sum_filter (s := S.powerset.filter (fun A => x ∈ A))
          (p := fun A => u ∈ A), Finset.mul_sum]
        refine Finset.sum_congr rfl fun A _ => ?_
        split_ifs <;> ring
    _ = _ := by
        refine Finset.sum_congr rfl fun u _ => ?_
        unfold tbs_tau2
        rw [tbs_gAvg_greenFree_eq p hp hoS γ x u]

/-- **Barsky–Aizenman (1991), Lemma 3.4, per site, in a box.** For a finite `S ∋ 0`, `y ∈ S`,
any `x, z` and green density `γ ∈ [0, 1]`, with `m = m_S` the joint magnetization,
`τ` the connection probabilities inside `S` and `τ₂` the green-free pair connection,
`P_S(𝓔_s(x, y, z)) ≥ m(y) m(z) τ₂(x, x) - m(z) ∑_u τ(y, u) m(u) τ₂(x, u)
  - m(y) ∑_u τ(z, u) m(u) τ₂(x, u)
  - τ₂(x, x) ∑_{u, v} τ(z, u) m(u) τ(y, v) τ(v, u) m(v)`.
The four terms are `I`, `II`, `IIIA` and `IIIB` of BA91 (3.16), with the cluster sums of `II`,
`IIIA` already in `τ₂` and `IIIB` already bounded by the tree graph (2.13). -/
theorem tbs_lemma34_box (p : ℝ≥0) (hp : p ≤ 1) {S : Finset (Site d)}
    (hoS : origin d ∈ (S : Set (Site d))) {y : Site d} (hyS : y ∈ S) (x z : Site d) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    tbs_mJ p hp S γ y * tbs_mJ p hp S γ z * tbs_tau2 p hp S γ x x -
        tbs_mJ p hp S γ z * ∑ u ∈ S, (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (withinConnEvent d (S : Set (Site d)) y u) * tbs_mJ p hp S γ u * tbs_tau2 p hp S γ x u -
        tbs_mJ p hp S γ y * ∑ u ∈ S, (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (withinConnEvent d (S : Set (Site d)) z u) * tbs_mJ p hp S γ u * tbs_tau2 p hp S γ x u -
        tbs_tau2 p hp S γ x x *
          ∑ u ∈ S, (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
            (withinConnEvent d (S : Set (Site d)) z u) * tbs_mJ p hp S γ u *
          ∑ v ∈ S, (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
              (withinConnEvent d (S : Set (Site d)) y v) *
            (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
              (withinConnEvent d (S : Set (Site d)) v u) * tbs_mJ p hp S γ v ≤
      tbs_PEs p hp S γ x y z := by
  classical
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) p hp
  set τ : Site d → Site d → ℝ := fun a b =>
    μ.real (withinConnEvent d (S : Set (Site d)) a b)
  set m : Site d → ℝ := fun u => tbs_mJ p hp S γ u
  set w : Finset (Site d) → ℝ := fun A =>
    μ.real (clusterEvent d (S : Set (Site d)) (origin d) (A : Set (Site d))) * (1 - γ) ^ A.card
  set IA0 := S.powerset.filter (fun A => x ∈ A)
  set K := ∑ u ∈ S, τ z u * m u * ∑ v ∈ S, τ y v * τ v u * m v
  set β : Finset (Site d) → ℝ := fun A =>
    (m y - ∑ u ∈ A, τ y u * m u) * m z - m y * ∑ u ∈ A, τ z u * m u - K
  have hm0 : ∀ u, 0 ≤ m u := fun u => tbs_gAvg_nonneg S hγ0 hγ1 fun _ => measureReal_nonneg
  have hτ0 : ∀ a b, 0 ≤ τ a b := fun _ _ => measureReal_nonneg
  have hK : 0 ≤ K := Finset.sum_nonneg fun u _ => mul_nonneg (mul_nonneg (hτ0 _ _) (hm0 _))
    (Finset.sum_nonneg fun v _ => mul_nonneg (mul_nonneg (hτ0 _ _) (hτ0 _ _)) (hm0 _))
  have hw0 : ∀ A, 0 ≤ w A := fun A => mul_nonneg measureReal_nonneg
    (pow_nonneg (by linarith) _)
  have hmass : ∑ A ∈ IA0, w A = tbs_tau2 p hp S γ x x := by
    unfold tbs_tau2
    rw [tbs_gAvg_greenFree_eq p hp hoS γ x x]
    exact Finset.sum_congr (Finset.filter_congr fun A _ => and_self_iff.symm) fun _ _ => rfl
  have hsum := tbs_sum_cluster_weight p hp hoS γ x
  -- the left side is `∑_{A ∋ x} w(A) β(A)`
  have hlhs : ∑ A ∈ IA0, w A * β A =
      m y * m z * tbs_tau2 p hp S γ x x -
        m z * ∑ u ∈ S, τ y u * m u * tbs_tau2 p hp S γ x u -
        m y * ∑ u ∈ S, τ z u * m u * tbs_tau2 p hp S γ x u - tbs_tau2 p hp S γ x x * K := by
    have e1 : ∑ A ∈ IA0, w A * ∑ u ∈ A, τ y u * m u =
        ∑ u ∈ S, τ y u * m u * tbs_tau2 p hp S γ x u := hsum (fun u => τ y u * m u)
    have e2 : ∑ A ∈ IA0, w A * ∑ u ∈ A, τ z u * m u =
        ∑ u ∈ S, τ z u * m u * tbs_tau2 p hp S γ x u := hsum (fun u => τ z u * m u)
    have hβ : ∀ A, w A * β A = m y * m z * w A - m z * (w A * ∑ u ∈ A, τ y u * m u) -
        m y * (w A * ∑ u ∈ A, τ z u * m u) - K * w A := fun A => by simp only [β]; ring
    rw [Finset.sum_congr rfl fun A _ => hβ A, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, hmass, e1, e2]
    ring
  -- drop the clusters containing `y`
  have hdrop : ∑ A ∈ IA0, w A * β A ≤
      ∑ A ∈ IA0.filter (fun A => y ∉ A), w A * β A := by
    rw [← Finset.sum_filter_add_sum_filter_not IA0 (fun A => y ∉ A)]
    refine add_le_of_nonpos_right (Finset.sum_nonpos fun A hA => ?_)
    have hyA : y ∈ A := not_not.mp (Finset.mem_filter.mp hA).2
    refine mul_nonpos_of_nonneg_of_nonpos (hw0 A) ?_
    have hself : τ y y * m y ≤ ∑ u ∈ A, τ y u * m u :=
      Finset.single_le_sum (f := fun u => τ y u * m u)
        (fun u _ => mul_nonneg (hτ0 _ _) (hm0 _)) hyA
    have hyy : τ y y = 1 := tbs_conn_self p hp (Finset.mem_coe.mpr hyS)
    rw [hyy, one_mul] at hself
    have h2 : 0 ≤ m y * ∑ u ∈ A, τ z u * m u :=
      mul_nonneg (hm0 _) (Finset.sum_nonneg fun u _ => mul_nonneg (hτ0 _ _) (hm0 _))
    have h3 : (m y - ∑ u ∈ A, τ y u * m u) * m z ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (hm0 z)
    simp only [β]
    linarith
  -- the `B`-sums
  have hB : ∑ A ∈ IA0.filter (fun A => y ∉ A), w A * β A ≤
      ∑ A ∈ S.powerset.filter (fun A => x ∈ A ∧ y ∉ A),
        μ.real (clusterEvent d (S : Set (Site d)) (origin d) (A : Set (Site d))) *
        ((1 - γ) ^ A.card *
          ∑ B ∈ (S \ A).powerset.filter (fun B => y ∈ B),
            μ.real (clusterEvent d ((S \ A : Finset (Site d)) : Set (Site d)) y
              (B : Set (Site d))) *
              ((1 - (1 - γ) ^ B.card) * tbs_mJ p hp ((S \ A) \ B) γ z)) := by
    rw [Finset.filter_filter]
    refine Finset.sum_le_sum fun A hA => ?_
    have hyA : y ∉ A := (Finset.mem_filter.mp hA).2.2
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (tbs_Bsum_ge p hp hyS hyA z hγ0 hγ1) (hw0 A)
  rw [← hlhs]
  exact hdrop.trans (hB.trans (tbs_Es_avg_ge p hp hoS hyS x z hγ0 hγ1))

end Percolation

end StatMech
