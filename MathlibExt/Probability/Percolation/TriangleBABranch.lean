/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.TriangleBASplit

/-!
# Branch points of the green cluster and finite energy for patterns

Barsky–Aizenman (1991), Lemma 3.2, compares the point-split events `𝓔_s(x, T₁x, T₂x)` with the
**branch-point events** `𝓔(x')` of Aizenman–Barsky (1987), Lemma 3.5: `0 ↔ x'`, every open path
from `0` to the green set `G` passes through `x'`, and `x'` is joined to two green sites by open
paths that meet only at `x'`. Inside a finite set `S` and for a fixed green set `G`, this file
proves, with no hypotheses:

* the branch-point events at different sites are **disjoint** (`tbb_branch_disjoint`), and each
  lies in `{C_S(0) holds two green sites}` (`tbb_branch_subset_twoGreen`), so
  `∑_c ℙ(𝓔(c)) ≤ ℙ(|C_S(0) ∩ G| ≥ 2)` (`tbb_sum_branch_le`);
* **finite energy for patterns**: if every configuration of `A` can be sent into `A'` by
  resetting the edges of a finite set `D`, then `min(p, 1 - p)^|D| ℙ(A) ≤ 2^|D| ℙ(A')`
  (`tbb_finiteEnergy_le`).

These are the two counting devices of the surgery in Lemma 3.2: the surgery changes the
configuration only near `x` and produces a branch point near `x`.

## i. Overview

Write `u ↔_T v` for `u ↔ v` by an open path inside `T`. The graph fact behind uniqueness is
`tbb_conn_split`: if `u ↔_T v` but not `u ↔_{T \ {w}} v`, then `u ↔_{T \ {v}} w` (`w` sits on every
path, so the part of a path before `w` avoids `v`). It is proved with closed sets of sites
(`tmb_clusterWithin_subset_of_closed`), without walks. For `c ≠ c'` both branch points:
if `0 ↔_{S \ {c'}} c`, then one of the two disjoint green arms of `c` avoids `c'` and joins `0`
to `G` off `c'`; symmetrically for `c'`; otherwise `tbb_conn_split` gives a contradiction.

## ii. Key results

- `tbb_conn_split` : the cut-vertex splitting of a connection
- `tbb_branch`, `tbb_twoGreen` : the branch-point event and `{|C_S(0) ∩ G| ≥ 2}`
- `tbb_branch_disjoint`, `tbb_sum_branch_le` : uniqueness of the branch point and its sum
- `tbb_force`, `tbb_finiteEnergy_le` : finite energy for resetting a finite edge set

## iii. Table of contents

- A. Connections inside nested sets
- B. The branch-point event
- C. Finite energy for patterns

## iv. References

- M. Aizenman, D. J. Barsky, *Sharpness of the phase transition in percolation models*,
  Comm. Math. Phys. 108 (1987) 489–526, Lemma 3.5
- D. J. Barsky, M. Aizenman, *Percolation critical exponents under the triangle condition*,
  Ann. Probab. 19 (1991) 1520–1536, Lemma 3.2, (3.7)–(3.8)
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace StatMech

namespace Percolation

open StatMech.Lattice

variable {d : ℕ}

/-! ## A. Connections inside nested sets -/

/-- A single open edge between two sites of `T` connects them inside `T`. -/
theorem tbb_conn_of_edge {T : Set (Site d)} {a b : Site d} {ω : ConfigSpace (Sym2 (Site d))}
    (ha : a ∈ T) (hb : b ∈ T) (hab : IsOpenEdge d ω a b) : ω ∈ withinConnEvent d T a b :=
  ⟨ha, hb, SimpleGraph.Adj.reachable (show IsOpenEdge d ω a b from hab)⟩

/-- A site of `T` is connected to itself inside `T`. -/
theorem tbb_conn_refl {T : Set (Site d)} {a : Site d} (ω : ConfigSpace (Sym2 (Site d)))
    (ha : a ∈ T) : ω ∈ withinConnEvent d T a a :=
  ⟨ha, ha, connectedWithin_refl _ T ⟨a, ha⟩⟩

/-- The cluster inside `T` grows with `T`. -/
theorem tbb_cluster_mono {ω : ConfigSpace (Sym2 (Site d))} {T T' : Set (Site d)} (h : T' ⊆ T)
    (u : Site d) : clusterWithin d ω T' u ⊆ clusterWithin d ω T u := fun _ hb =>
  anT_mem_within_iff_cluster.mp (tbr_withinConnEvent_mono h _ _ (anT_mem_within_iff_cluster.mpr hb))

/-- If the cluster of `u` inside `T` lies in `T' ⊆ T`, it is the cluster of `u` inside `T'`. -/
theorem tbb_cluster_subset_restrict {ω : ConfigSpace (Sym2 (Site d))} {T T' : Set (Site d)}
    {u : Site d} (hT' : T' ⊆ T) (hsub : clusterWithin d ω T u ⊆ T') (hu : u ∈ T') :
    clusterWithin d ω T u ⊆ clusterWithin d ω T' u := by
  refine tmb_clusterWithin_subset_of_closed ⟨hu, hu, connectedWithin_refl _ T' ⟨u, hu⟩⟩ ?_
  intro a ha b hb hab
  have hbT : b ∈ clusterWithin d ω T u := clusterWithin_closed (tbb_cluster_mono hT' u ha) hb hab
  exact clusterWithin_closed ha (hsub hbT) hab

/-- A connection inside `T` whose cluster lies in `T' ⊆ T` is a connection inside `T'`. -/
theorem tbb_conn_restrict {ω : ConfigSpace (Sym2 (Site d))} {T T' : Set (Site d)} {u v : Site d}
    (hT' : T' ⊆ T) (hsub : clusterWithin d ω T u ⊆ T') (h : ω ∈ withinConnEvent d T u v) :
    ω ∈ withinConnEvent d T' u v := by
  have huT : u ∈ clusterWithin d ω T u := ⟨h.1, h.1, connectedWithin_refl _ T ⟨u, h.1⟩⟩
  exact anT_mem_within_iff_cluster.mpr
    (tbb_cluster_subset_restrict hT' hsub (hsub huT) (anT_mem_within_iff_cluster.mp h))

/-- **Splitting a connection at a cut vertex.** If `u ↔_T v` but not `u ↔_{T \ {w}} v`, with
`w ≠ u, v`, then `u ↔_{T \ {v}} w`. -/
theorem tbb_conn_split {T : Set (Site d)} {u v w : Site d} {ω : ConfigSpace (Sym2 (Site d))}
    (h : ω ∈ withinConnEvent d T u v) (hnot : ω ∉ withinConnEvent d (T \ {w}) u v)
    (hwu : w ≠ u) (hwv : w ≠ v) : ω ∈ withinConnEvent d (T \ {v}) u w := by
  by_contra hK
  have huT : u ∈ T := h.1
  have huv : u ≠ v := by
    rintro rfl
    exact hnot (tbb_conn_refl ω ⟨huT, fun h' => hwu (Set.mem_singleton_iff.mp h').symm⟩)
  have huTv : u ∈ T \ {v} := ⟨huT, fun h' => huv (Set.mem_singleton_iff.mp h')⟩
  set K := clusterWithin d ω (T \ {v}) u with hKdef
  have huK : u ∈ K := ⟨huTv, huTv, connectedWithin_refl _ _ ⟨u, huTv⟩⟩
  have hwK : w ∉ K := fun hw => hK (anT_mem_within_iff_cluster.mpr hw)
  have hKw : K ⊆ (T \ {v}) \ {w} := fun a ha =>
    ⟨ha.1, fun haw => hwK (by rw [Set.mem_singleton_iff.mp haw] at ha; exact ha)⟩
  have hclosed : ∀ a ∈ K, ∀ b ∈ T, IsOpenEdge d ω a b → b ∈ K := by
    intro a ha b hb hab
    by_cases hbv : b = v
    · exfalso
      subst hbv
      apply hnot
      have hua : ω ∈ withinConnEvent d (T \ {w}) u a := by
        have h1 : ω ∈ withinConnEvent d ((T \ {b}) \ {w}) u a :=
          tbb_conn_restrict Set.sdiff_subset hKw (anT_mem_within_iff_cluster.mpr ha)
        exact tbr_withinConnEvent_mono
          (show (T \ {b}) \ {w} ⊆ T \ {w} from fun t ht => ⟨ht.1.1, ht.2⟩) _ _ h1
      have haTw : a ∈ T \ {w} := ⟨ha.1.1, fun h' => hwK (Set.mem_singleton_iff.mp h' ▸ ha)⟩
      have hbTw : b ∈ T \ {w} := ⟨hb, fun h' => hwv (Set.mem_singleton_iff.mp h').symm⟩
      exact tbs_withinConn_trans hua (tbb_conn_of_edge haTw hbTw hab)
    · exact clusterWithin_closed ha ⟨hb, fun h' => hbv (Set.mem_singleton_iff.mp h')⟩ hab
  have hvK : v ∈ K :=
    tmb_clusterWithin_subset_of_closed huK hclosed (anT_mem_within_iff_cluster.mp h)
  exact hvK.1.2 (Set.mem_singleton v)

/-! ## B. The branch-point event -/

/-- The **branch-point event** `𝓔(c)` of Aizenman–Barsky (1987), Lemma 3.5, inside the finite set
`S` for the green set `G`: `0 ↔ c`, `0` is not joined to `G` inside `S \ {c}`, and there are
disjoint sets `W₁, W₂ ⊆ S` avoiding `c` and green sites `g₁ ∈ W₁`, `g₂ ∈ W₂` with
`c ↔ gᵢ` inside `{c} ∪ Wᵢ` (two open paths from `c` to `G` meeting only at `c`). -/
def tbb_branch (S : Finset (Site d)) (G : Finset (Site d)) (c : Site d) :
    Set (ConfigSpace (Sym2 (Site d))) :=
  withinConnEvent d (S : Set (Site d)) (origin d) c ∩
    (tbs_toG ((S.erase c : Finset (Site d)) : Set (Site d)) (origin d) G)ᶜ ∩
    {ω | ∃ g₁ ∈ G, ∃ g₂ ∈ G, ∃ W₁ W₂ : Finset (Site d), W₁ ⊆ S ∧ W₂ ⊆ S ∧ Disjoint W₁ W₂ ∧
      c ∉ W₁ ∧ c ∉ W₂ ∧ g₁ ∈ W₁ ∧ g₂ ∈ W₂ ∧
      ω ∈ withinConnEvent d ((insert c W₁ : Finset (Site d)) : Set (Site d)) c g₁ ∧
      ω ∈ withinConnEvent d ((insert c W₂ : Finset (Site d)) : Set (Site d)) c g₂}

/-- The event `{|C_S(0) ∩ G| ≥ 2}`: the origin is joined inside `S` to two distinct green sites. -/
def tbb_twoGreen (S : Finset (Site d)) (G : Finset (Site d)) :
    Set (ConfigSpace (Sym2 (Site d))) :=
  ⋃ g₁ ∈ G, ⋃ g₂ ∈ G, ⋃ (_ : g₁ ≠ g₂),
    withinConnEvent d (S : Set (Site d)) (origin d) g₁ ∩
      withinConnEvent d (S : Set (Site d)) (origin d) g₂

theorem tbb_coe_erase (S : Finset (Site d)) (c : Site d) :
    ((S.erase c : Finset (Site d)) : Set (Site d)) = (S : Set (Site d)) \ {c} := by
  ext a; simp [and_comm]

/-- An arm `{c} ∪ W` with `c ∈ S`, `W ⊆ S`, `c' ∉ W`, `c' ≠ c` lies in `S \ {c'}`. -/
theorem tbb_insert_subset_erase {S W : Finset (Site d)} {c c' : Site d}
    (hc : c ∈ S) (hW : W ⊆ S) (hc'W : c' ∉ W) (hne : c ≠ c') :
    ((insert c W : Finset (Site d)) : Set (Site d)) ⊆ ((S.erase c' : Finset (Site d)) :
      Set (Site d)) := by
  intro a ha
  simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha
  simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff]
  rcases ha with rfl | ha
  · exact ⟨hc, hne⟩
  · exact ⟨hW ha, fun h => hc'W (h ▸ ha)⟩

/-- The key step of uniqueness: if `c` is a branch point, `c' ≠ c` cuts `0` from `G` inside `S`,
and `0 ↔ c` off `c'`, we have a contradiction. -/
theorem tbb_branch_not_cut {S G : Finset (Site d)} {c c' : Site d}
    {ω : ConfigSpace (Sym2 (Site d))} (hne : c ≠ c') (hc : ω ∈ tbb_branch S G c)
    (hcut' : ω ∉ tbs_toG ((S.erase c' : Finset (Site d)) : Set (Site d)) (origin d) G)
    (h0 : ω ∈ withinConnEvent d ((S.erase c' : Finset (Site d)) : Set (Site d)) (origin d) c) :
    False := by
  obtain ⟨⟨hconn, _⟩, g₁, hg₁, g₂, hg₂, W₁, W₂, hW₁, hW₂, hdisj, hcW₁, hcW₂, hgW₁, hgW₂,
    h₁, h₂⟩ := hc
  have hcS : c ∈ S := Finset.mem_coe.mp hconn.2.1
  apply hcut'
  simp only [tbs_toG, Set.mem_iUnion]
  by_cases hc'₁ : c' ∈ W₁
  · have hc'₂ : c' ∉ W₂ := Finset.disjoint_left.mp hdisj hc'₁
    exact ⟨g₂, hg₂, tbs_withinConn_trans h0
      (tbr_withinConnEvent_mono (tbb_insert_subset_erase hcS hW₂ hc'₂ hne) _ _ h₂)⟩
  · exact ⟨g₁, hg₁, tbs_withinConn_trans h0
      (tbr_withinConnEvent_mono (tbb_insert_subset_erase hcS hW₁ hc'₁ hne) _ _ h₁)⟩

/-- **Uniqueness of the branch point** (Aizenman–Barsky (1987), Lemma 3.5): the branch-point
events at two different sites are disjoint. -/
theorem tbb_branch_disjoint (S G : Finset (Site d)) {c c' : Site d} (hne : c ≠ c') :
    Disjoint (tbb_branch S G c) (tbb_branch S G c') := by
  rw [Set.disjoint_left]
  intro ω hc hc'
  have hcut : ω ∉ tbs_toG ((S.erase c : Finset (Site d)) : Set (Site d)) (origin d) G := hc.1.2
  have hcut' : ω ∉ tbs_toG ((S.erase c' : Finset (Site d)) : Set (Site d)) (origin d) G :=
    hc'.1.2
  by_cases hA : ω ∈ withinConnEvent d ((S.erase c' : Finset (Site d)) : Set (Site d)) (origin d) c
  · exact tbb_branch_not_cut hne hc hcut' hA
  by_cases hA' : ω ∈ withinConnEvent d ((S.erase c : Finset (Site d)) : Set (Site d)) (origin d) c'
  · exact tbb_branch_not_cut (Ne.symm hne) hc' hcut hA'
  have h0S : origin d ∈ (S : Set (Site d)) := hc.1.1.1
  by_cases h0 : c' = origin d
  · apply hA'
    subst h0
    refine tbb_conn_refl ω ?_
    rw [tbb_coe_erase]
    exact ⟨h0S, fun h => hne (Set.mem_singleton_iff.mp h).symm⟩
  · apply hA'
    rw [tbb_coe_erase] at hA ⊢
    exact tbb_conn_split hc.1.1 hA h0 (Ne.symm hne)

/-- A branch point gives two green sites in the cluster of the origin. -/
theorem tbb_branch_subset_twoGreen (S G : Finset (Site d)) (c : Site d) :
    tbb_branch S G c ⊆ tbb_twoGreen S G := by
  rintro ω ⟨⟨hconn, _⟩, g₁, hg₁, g₂, hg₂, W₁, W₂, hW₁, hW₂, hdisj, _, _, hgW₁, hgW₂, h₁, h₂⟩
  have hcS : c ∈ S := Finset.mem_coe.mp hconn.2.1
  have hsub : ∀ W : Finset (Site d), W ⊆ S →
      ((insert c W : Finset (Site d)) : Set (Site d)) ⊆ (S : Set (Site d)) := by
    intro W hW a ha
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha
    rcases ha with rfl | ha
    · exact Finset.mem_coe.mpr hcS
    · exact Finset.mem_coe.mpr (hW ha)
  simp only [tbb_twoGreen, Set.mem_iUnion]
  refine ⟨g₁, hg₁, g₂, hg₂, fun h => Finset.disjoint_left.mp hdisj hgW₁ (h ▸ hgW₂), ?_, ?_⟩
  · exact tbs_withinConn_trans hconn (tbr_withinConnEvent_mono (hsub W₁ hW₁) _ _ h₁)
  · exact tbs_withinConn_trans hconn (tbr_withinConnEvent_mono (hsub W₂ hW₂) _ _ h₂)

/-- The branch-point event depends only on the edges inside `S`. -/
theorem tbb_branch_dependsOn (S G : Finset (Site d)) (c : Site d) :
    StatMech.DependsOn (tbb_branch S G c) (edgesWithinFinset S : Set (Sym2 (Site d))) := by
  classical
  intro ω ω' hag
  by_cases hcS : c ∈ S
  · have hW : ∀ W : Finset (Site d), W ⊆ S → ∀ g,
        (ω ∈ withinConnEvent d ((insert c W : Finset (Site d)) : Set (Site d)) c g ↔
          ω' ∈ withinConnEvent d ((insert c W : Finset (Site d)) : Set (Site d)) c g) := by
      intro W hWS g
      refine withinConnEvent_dependsOn (insert c W) c g ω ω' fun e he => hag e ?_
      exact Finset.mem_coe.mpr (tbs_edgesWithin_mono (Finset.insert_subset hcS hWS)
        (Finset.mem_coe.mp he))
    have h1 := withinConnEvent_dependsOn S (origin d) c ω ω' hag
    have h2 := tbs_toG_dependsOn (S.erase c) (origin d) G ω ω' fun e he => hag e
      (Finset.mem_coe.mpr (tbs_edgesWithin_mono (Finset.erase_subset c S) (Finset.mem_coe.mp he)))
    constructor
    · rintro ⟨⟨hc0, hcut⟩, g₁, hg₁, g₂, hg₂, W₁, W₂, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩
      exact ⟨⟨h1.mp hc0, fun h => hcut (h2.mpr h)⟩, g₁, hg₁, g₂, hg₂, W₁, W₂, h₁, h₂, h₃, h₄,
        h₅, h₆, h₇, (hW W₁ h₁ g₁).mp h₈, (hW W₂ h₂ g₂).mp h₉⟩
    · rintro ⟨⟨hc0, hcut⟩, g₁, hg₁, g₂, hg₂, W₁, W₂, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩
      exact ⟨⟨h1.mpr hc0, fun h => hcut (h2.mp h)⟩, g₁, hg₁, g₂, hg₂, W₁, W₂, h₁, h₂, h₃, h₄,
        h₅, h₆, h₇, (hW W₁ h₁ g₁).mpr h₈, (hW W₂ h₂ g₂).mpr h₉⟩
  · have hnot : ∀ η : ConfigSpace (Sym2 (Site d)), η ∉ tbb_branch S G c := fun η hη =>
      hcS (Finset.mem_coe.mp hη.1.1.2.1)
    exact iff_of_false (hnot ω) (hnot ω')

theorem tbb_measurableSet_branch (S G : Finset (Site d)) (c : Site d) :
    MeasurableSet (tbb_branch S G c) := by
  rw [eq_cylinder_restrict_image _ _ (tbs_indicator_dependsOn (tbb_branch_dependsOn S G c))]
  exact MeasurableSet.cylinder _ (Set.toFinite _).measurableSet

/-- **The branch points are counted at most once:**
`∑_{c ∈ C} ℙ(𝓔(c)) ≤ ℙ(|C_S(0) ∩ G| ≥ 2)`. -/
theorem tbb_sum_branch_le (p : ℝ≥0) (hp : p ≤ 1) (S G C : Finset (Site d)) :
    ∑ c ∈ C, (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real (tbb_branch S G c) ≤
      (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real (tbb_twoGreen S G) := by
  classical
  rw [← measureReal_biUnion_finset (fun c _ c' _ hne => tbb_branch_disjoint S G hne)
    (fun c _ => tbb_measurableSet_branch S G c) fun _ _ => measure_ne_top _ _]
  exact measureReal_mono (Set.iUnion₂_subset fun c _ => tbb_branch_subset_twoGreen S G c)

/-! ## C. Finite energy for patterns -/

open scoped Classical in
/-- The configuration `ω` with the edges of `D` reset to the pattern `η`. -/
noncomputable def tbb_force (D : Finset (Sym2 (Site d))) (η ω : ConfigSpace (Sym2 (Site d))) :
    ConfigSpace (Sym2 (Site d)) := fun e => if e ∈ D then η e else ω e

/-- The cylinder `{ω = η on D}` has probability at least `min(p, 1 - p)^|D|`. -/
theorem tbb_pattern_ge (p : ℝ≥0) (hp : p ≤ 1) (D : Finset (Sym2 (Site d)))
    (η : ConfigSpace (Sym2 (Site d))) :
    min (p : ℝ) (1 - p) ^ D.card ≤ (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
      ((D : Set (Sym2 (Site d))).pi (fun e => ({η e} : Set Bool))) := by
  have key := Measure.infinitePi_pi (μ := fun _ : Sym2 (Site d) => bernoulliMeasure p hp)
    (s := D) (t := fun e => ({η e} : Set Bool)) (fun i _ => measurableSet_singleton _)
  rw [measureReal_def, bernoulliProductMeasure, key, ENNReal.toReal_prod]
  rw [← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => le_min (by positivity) (by
    have : (p : ℝ) ≤ 1 := by exact_mod_cast hp
    linarith)) fun e _ => ?_
  cases η e with
  | true =>
    simp only [bernoulliMeasure_apply_true, ENNReal.coe_toReal]
    exact min_le_left _ _
  | false =>
    simp only [bernoulliMeasure_apply_false, ENNReal.coe_toReal, NNReal.coe_sub hp,
      NNReal.coe_one]
    exact min_le_right _ _

/-- **Finite energy for a pattern:** `ℙ(ω = η on D) ℙ(ω^{D ← η} ∈ A) ≤ ℙ(A)` for an event `A`
depending on finitely many edges. -/
theorem tbb_force_finiteEnergy (p : ℝ≥0) (hp : p ≤ 1) (D T : Finset (Sym2 (Site d)))
    (η : ConfigSpace (Sym2 (Site d))) (A : Set (ConfigSpace (Sym2 (Site d))))
    (hA : _root_.DependsOn (A.indicator (fun _ => (1 : ℝ))) (T : Set (Sym2 (Site d)))) :
    (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        ((D : Set (Sym2 (Site d))).pi (fun e => ({η e} : Set Bool))) *
      (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real {ω | tbb_force D η ω ∈ A} ≤
      (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real A := by
  classical
  set O : Set (ConfigSpace (Sym2 (Site d))) :=
    (D : Set (Sym2 (Site d))).pi (fun e => ({η e} : Set Bool))
  set B : Set (ConfigSpace (Sym2 (Site d))) := {ω | tbb_force D η ω ∈ A}
  have hO : _root_.DependsOn (O.indicator (fun _ => (1 : ℝ))) (D : Set (Sym2 (Site d))) := by
    intro ω ω' h
    have hiff : ω ∈ O ↔ ω' ∈ O := by
      simp only [O, Set.mem_pi, Finset.mem_coe, Set.mem_singleton_iff]
      exact ⟨fun h' e he => (h e he) ▸ h' e he, fun h' e he => (h e he).symm ▸ h' e he⟩
    by_cases hω : ω ∈ O
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (hiff.mp hω)]
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem (fun h' => hω (hiff.mpr h'))]
  have hB : _root_.DependsOn (B.indicator (fun _ => (1 : ℝ)))
      ((T \ D : Finset _) : Set (Sym2 (Site d))) := by
    intro ω ω' h
    have hag : ∀ e ∈ (T : Set (Sym2 (Site d))), tbb_force D η ω e = tbb_force D η ω' e := by
      intro e he
      unfold tbb_force
      by_cases heD : e ∈ D
      · simp [heD]
      · simp only [heD, ite_false]
        exact h e (by simp [heD, Finset.mem_coe.mp he])
    have := hA hag
    have hiff : ω ∈ B ↔ ω' ∈ B := by
      by_cases h1 : tbb_force D η ω ∈ A <;> by_cases h2 : tbb_force D η ω' ∈ A <;>
        simp_all [Set.indicator_of_mem, Set.indicator_of_notMem, B]
    by_cases hω : ω ∈ B
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (hiff.mp hω)]
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem (fun h' => hω (hiff.mpr h'))]
  have hind := indep_cylinder_inf p hp O B D (T \ D) Finset.disjoint_sdiff hO hB
  have hsub : O ∩ B ⊆ A := by
    rintro ω ⟨hωO, hωB⟩
    have heq : tbb_force D η ω = ω := by
      funext e
      unfold tbb_force
      split_ifs with he
      · exact (hωO e (Finset.mem_coe.mpr he)).symm
      · rfl
    simpa [B, heq] using hωB
  rw [← hind]
  exact measureReal_mono hsub

/-- Only the values of the pattern on `D` matter. -/
theorem tbb_force_eq_filter (D : Finset (Sym2 (Site d))) (η ω : ConfigSpace (Sym2 (Site d))) :
    tbb_force D η ω = tbb_force D (fun e => decide (e ∈ D.filter (fun f => η f = true))) ω := by
  classical
  funext e
  unfold tbb_force
  by_cases he : e ∈ D
  · simp only [he, ite_true, Finset.mem_filter, true_and]
    cases η e <;> simp
  · simp [he]

/-- **Finite energy for a local surgery.** If every configuration of `A` is sent into `A'` by
resetting the edges of the finite set `D` to some pattern, and `A'` depends on finitely many edges,
then `min(p, 1 - p)^|D| ℙ(A) ≤ 2^|D| ℙ(A')`. -/
theorem tbb_finiteEnergy_le (p : ℝ≥0) (hp : p ≤ 1) (D T : Finset (Sym2 (Site d)))
    {A A' : Set (ConfigSpace (Sym2 (Site d)))}
    (hA' : _root_.DependsOn (A'.indicator (fun _ => (1 : ℝ))) (T : Set (Sym2 (Site d))))
    (hmap : ∀ ω ∈ A, ∃ η : ConfigSpace (Sym2 (Site d)), tbb_force D η ω ∈ A') :
    min (p : ℝ) (1 - p) ^ D.card *
        (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real A ≤
      2 ^ D.card * (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real A' := by
  classical
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) p hp
  set pat : Finset (Sym2 (Site d)) → ConfigSpace (Sym2 (Site d)) := fun F e => decide (e ∈ F)
  have hcover : A ⊆ ⋃ F ∈ D.powerset, {ω | tbb_force D (pat F) ω ∈ A'} := by
    intro ω hω
    obtain ⟨η, hη⟩ := hmap ω hω
    simp only [Set.mem_iUnion, Finset.mem_powerset]
    exact ⟨D.filter (fun f => η f = true), Finset.filter_subset _ _, by
      rw [tbb_force_eq_filter] at hη; exact hη⟩
  set q := min (p : ℝ) (1 - p)
  have hq0 : 0 ≤ q := le_min (by positivity) (by
    have : (p : ℝ) ≤ 1 := by exact_mod_cast hp
    linarith)
  have hF : ∀ F ∈ D.powerset, q ^ D.card * μ.real {ω | tbb_force D (pat F) ω ∈ A'} ≤
      μ.real A' := fun F _ =>
    (mul_le_mul_of_nonneg_right (tbb_pattern_ge p hp D (pat F)) measureReal_nonneg).trans
      (tbb_force_finiteEnergy p hp D T (pat F) A' hA')
  calc q ^ D.card * μ.real A
      ≤ q ^ D.card * ∑ F ∈ D.powerset, μ.real {ω | tbb_force D (pat F) ω ∈ A'} :=
        mul_le_mul_of_nonneg_left ((measureReal_mono hcover (measure_ne_top _ _)).trans
          (measureReal_biUnion_finset_le _ _)) (pow_nonneg hq0 _)
    _ = ∑ F ∈ D.powerset, q ^ D.card * μ.real {ω | tbb_force D (pat F) ω ∈ A'} :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ _F ∈ D.powerset, μ.real A' := Finset.sum_le_sum hF
    _ = 2 ^ D.card * μ.real A' := by
        rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]; push_cast; ring

end Percolation

end StatMech
