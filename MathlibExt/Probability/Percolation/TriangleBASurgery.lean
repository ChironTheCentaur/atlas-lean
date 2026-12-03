/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.TriangleBABranch

/-!
# The local surgery of Barsky–Aizenman (1991), Lemma 3.2

On the point-split event `𝓔_s(x, y, z)` (`tbs_Es`: `0 ↔ x`, `0 ↛ G`, and `y`, `z` joined to green
sites `g₁`, `g₂` in different clusters), with `x, y, z` on a self-avoiding lattice path `P` that
holds no green site, this file changes the configuration only on the lattice edges at the sites of
`P` and produces a **branch point** (`tbb_branch`) on `P`. With the counting devices of
`TriangleBABranch` this is the `K = 0` part of Barsky–Aizenman (1991), (3.7)–(3.8).

## i. Overview

Let `σ` be the sites of `P = (P 0, …, P N)`. The three clusters `Y₀ ∋ 0`, `Y₁ ∋ g₁`, `Y₂ ∋ g₂`
of the configuration restricted to `S \ σ` are disjoint, and each touches `σ` by an open edge
(`tsg_exists_attach`): `u₀ ∈ Y₀` next to `P i₀`, `w₁ ∈ Y₁` next to `P i₁`, `w₂ ∈ Y₂` next to
`P i₂` (if `0 ∈ σ` take `P i₀ = 0`). The surgery (`tsg_pattern`) opens the edges of `P` and the
three attaching edges and closes every other lattice edge at `σ`. In the new configuration, at the
median `m` of `i₀, i₁, i₂` (`tsg_med`), the site `c = P m` is a branch point
(`tsg_surgery_branch`):

* `0 ↔ c` through `Y₀`, the attaching edge and `P`;
* the set `Z = Y₀ ∪ {P k : k strictly on the side of i₀}` is closed under the open edges of
  `S \ {c}` and holds no green site, so `0` is cut from `G` by `c` (`tsg_cut`);
* the two arms `Yᵢ ∪ {P k : k strictly between m and iᵢ, or = iᵢ}` are disjoint, because the median
  separates `i₁` from `i₂`.

## ii. Key results

- `tsg_edgesAt` : the lattice edges at a finite set, at most `2d` per site
- `tsg_exists_attach` : a cluster that reaches `σ` touches it by an open edge
- `tsg_surgery_branch` : the surgery produces a branch point at the median attachment
- `tsg_Es_surgery` : every configuration of `𝓔_s(x, y, z)` is sent into some `𝓔(c)`, `c ∈ σ`

## iii. Table of contents

- A. Lattice edges at a set of sites
- B. Paths and the surgery pattern
- C. The branch point at the median
- D. The surgery on the point-split event

## iv. References

- D. J. Barsky, M. Aizenman, *Percolation critical exponents under the triangle condition*,
  Ann. Probab. 19 (1991) 1520–1536, Lemma 3.2, (3.7)–(3.8)
- M. Aizenman, D. J. Barsky, *Sharpness of the phase transition in percolation models*,
  Comm. Math. Phys. 108 (1987) 489–526, Lemma 3.5
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace StatMech

namespace Percolation

open StatMech.Lattice

variable {d : ℕ}

/-! ## A. Lattice edges at a set of sites -/

/-- The lattice edges `{u, u ± e_i}` with an endpoint `u` in the finite set `σ`. -/
noncomputable def tsg_edgesAt (σ : Finset (Site d)) : Finset (Sym2 (Site d)) := by
  classical
  exact (σ ×ˢ (Finset.univ : Finset (Fin d × Bool))).image
    (fun q => s(q.1, coordShift q.1 q.2.1 (stepSign q.2.2)))

theorem tsg_card_edgesAt (σ : Finset (Site d)) : (tsg_edgesAt σ).card ≤ σ.card * (2 * d) := by
  classical
  unfold tsg_edgesAt
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  ring_nf; rfl

theorem tsg_mem_edgesAt {σ : Finset (Site d)} {u v : Site d} (hu : u ∈ σ)
    (h : (hypercubicLattice d).Adj u v) : s(u, v) ∈ tsg_edgesAt σ := by
  classical
  obtain ⟨i, b, rfl⟩ := adj_exists_dir h
  unfold tsg_edgesAt
  exact Finset.mem_image.mpr ⟨(u, (i, b)), by simp [hu], rfl⟩

theorem tsg_edgesAt_spec {σ : Finset (Site d)} {e : Sym2 (Site d)} (he : e ∈ tsg_edgesAt σ) :
    ∃ u ∈ σ, ∃ v, e = s(u, v) := by
  classical
  unfold tsg_edgesAt at he
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
  exact ⟨q.1, (Finset.mem_product.mp hq).1, _, rfl⟩

/-- An edge between two sites off `σ` is not reset. -/
theorem tsg_force_off {σ : Finset (Site d)} (η ω : ConfigSpace (Sym2 (Site d))) {a b : Site d}
    (ha : a ∉ σ) (hb : b ∉ σ) : tbb_force (tsg_edgesAt σ) η ω s(a, b) = ω s(a, b) := by
  classical
  have hnot : s(a, b) ∉ tsg_edgesAt σ := by
    intro he
    obtain ⟨u, hu, v, huv⟩ := tsg_edgesAt_spec he
    rcases Sym2.eq_iff.mp huv with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact ha (h1 ▸ hu)
    · exact hb (h2 ▸ hu)
  unfold tbb_force
  simp [hnot]

/-- A lattice edge at `σ` is reset to the pattern. -/
theorem tsg_force_on {σ : Finset (Site d)} (η ω : ConfigSpace (Sym2 (Site d))) {a b : Site d}
    (h : a ∈ σ ∨ b ∈ σ) (hab : (hypercubicLattice d).Adj a b) :
    tbb_force (tsg_edgesAt σ) η ω s(a, b) = η s(a, b) := by
  classical
  have hmem : s(a, b) ∈ tsg_edgesAt σ := by
    rcases h with ha | hb
    · exact tsg_mem_edgesAt ha hab
    · rw [Sym2.eq_swap]; exact tsg_mem_edgesAt hb hab.symm
  unfold tbb_force
  simp [hmem]

/-- A cluster inside `T` that reaches `σ` touches `σ` by an open edge from its part off `σ`. -/
theorem tsg_exists_attach {T : Set (Site d)} {σ : Set (Site d)} {ω : ConfigSpace (Sym2 (Site d))}
    {a b : Site d} (h : ω ∈ withinConnEvent d T a b) (ha : a ∉ σ) (hb : b ∈ σ) :
    ∃ u ∈ clusterWithin d ω (T \ σ) a, ∃ s ∈ σ, s ∈ T ∧ IsOpenEdge d ω u s := by
  by_contra hno
  push Not at hno
  have haT : a ∈ T \ σ := ⟨h.1, ha⟩
  have hsub : clusterWithin d ω T a ⊆ clusterWithin d ω (T \ σ) a := by
    refine tmb_clusterWithin_subset_of_closed ⟨haT, haT, connectedWithin_refl _ _ ⟨a, haT⟩⟩ ?_
    intro u hu v hv huv
    by_cases hvσ : v ∈ σ
    · exact absurd huv (hno u hu v hvσ hv)
    · exact clusterWithin_closed hu ⟨hv, hvσ⟩ huv
  exact (hsub (anT_mem_within_iff_cluster.mp h)).1.2 hb

/-! ## B. Paths and the surgery pattern -/

/-- The sites `P 0, …, P N` of a lattice path. -/
noncomputable def tsg_sites (P : ℕ → Site d) (N : ℕ) : Finset (Site d) := by
  classical
  exact (Finset.range (N + 1)).image P

theorem tsg_mem_sites {P : ℕ → Site d} {N : ℕ} {a : Site d} :
    a ∈ tsg_sites P N ↔ ∃ i ≤ N, P i = a := by
  classical
  unfold tsg_sites
  simp only [Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨i, hi, h⟩ => ⟨i, by omega, h⟩, fun ⟨i, hi, h⟩ => ⟨i, by omega, h⟩⟩

theorem tsg_mem_sites_of {P : ℕ → Site d} {N i : ℕ} (hi : i ≤ N) : P i ∈ tsg_sites P N :=
  tsg_mem_sites.mpr ⟨i, hi, rfl⟩

/-- The edges `{P i, P (i + 1)}`, `i < N`, of a lattice path. -/
noncomputable def tsg_pathEdges (P : ℕ → Site d) (N : ℕ) : Finset (Sym2 (Site d)) := by
  classical
  exact (Finset.range N).image (fun i => s(P i, P (i + 1)))

/-- The **surgery pattern**: the edges of `P` and the three attaching edges are open. -/
noncomputable def tsg_pattern (P : ℕ → Site d) (N : ℕ) (e₀ e₁ e₂ : Sym2 (Site d)) :
    ConfigSpace (Sym2 (Site d)) := by
  classical
  exact fun e => decide (e ∈ tsg_pathEdges P N ∨ e = e₀ ∨ e = e₁ ∨ e = e₂)

/-- The median of three indices. -/
def tsg_med (a b c : ℕ) : ℕ := max (min a b) (min (max a b) c)

/-- The arm from `m` to `i`: indices strictly beyond `m` up to `i`. -/
def tsg_arm (m i k : ℕ) : Prop := (m < k ∧ k ≤ i) ∨ (i ≤ k ∧ k < m)

/-- The sites `P k`, `k ≤ N`, with `k` in the arm from `m` to `i`. -/
noncomputable def tsg_armSites (P : ℕ → Site d) (N m i : ℕ) : Finset (Site d) := by
  classical
  exact ((Finset.range (N + 1)).filter (fun k => tsg_arm m i k)).image P

theorem tsg_mem_armSites {P : ℕ → Site d} {N m i : ℕ} {a : Site d} :
    a ∈ tsg_armSites P N m i ↔ ∃ k ≤ N, tsg_arm m i k ∧ P k = a := by
  classical
  unfold tsg_armSites
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨k, ⟨hk, ha⟩, h⟩ => ⟨k, by omega, ha, h⟩, fun ⟨k, hk, ha, h⟩ =>
    ⟨k, ⟨by omega, ha⟩, h⟩⟩

/-- Along the path, `P i ↔ P j` inside the segment `{P k : i ≤ k ≤ j}`, once its edges are open. -/
theorem tsg_path_conn {P : ℕ → Site d} {ω : ConfigSpace (Sym2 (Site d))} {i N : ℕ}
    (hopen : ∀ k < N, IsOpenEdge d ω (P k) (P (k + 1))) :
    ∀ j, i ≤ j → j ≤ N →
      ω ∈ withinConnEvent d {a | ∃ k, i ≤ k ∧ k ≤ j ∧ P k = a} (P i) (P j) := by
  intro j hij
  induction j, hij using Nat.le_induction with
  | base => exact fun _ => tbb_conn_refl ω ⟨i, le_rfl, le_rfl, rfl⟩
  | succ j hij ih =>
    intro hjN
    have hmono : {a | ∃ k, i ≤ k ∧ k ≤ j ∧ P k = a} ⊆
        {a | ∃ k, i ≤ k ∧ k ≤ j + 1 ∧ P k = a} := fun a ⟨k, h1, h2, h3⟩ =>
      ⟨k, h1, by omega, h3⟩
    refine tbs_withinConn_trans (tbr_withinConnEvent_mono hmono _ _ (ih (by omega))) ?_
    exact tbb_conn_of_edge ⟨j, hij, by omega, rfl⟩ ⟨j + 1, by omega, le_rfl, rfl⟩
      (hopen j (by omega))

/-- Along the path, in either order: `P i ↔ P j` inside `{P k : min i j ≤ k ≤ max i j}`. -/
theorem tsg_path_conn_any {P : ℕ → Site d} {ω : ConfigSpace (Sym2 (Site d))} {N : ℕ}
    (hopen : ∀ k < N, IsOpenEdge d ω (P k) (P (k + 1))) {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    ω ∈ withinConnEvent d {a | ∃ k, min i j ≤ k ∧ k ≤ max i j ∧ P k = a} (P i) (P j) := by
  rcases le_total i j with hij | hji
  · have h := tsg_path_conn (i := i) hopen j hij hj
    rwa [min_eq_left hij, max_eq_right hij]
  · have h := tsg_path_conn (i := j) hopen i hji hi
    rw [min_eq_right hji, max_eq_left hji]
    exact tbs_withinConn_comm.mp h

/-! ## C. The branch point at the median -/

/-- The pattern is open on the edges of the path, after the surgery. -/
theorem tsg_force_path_open {P : ℕ → Site d} {N : ℕ} (e₀ e₁ e₂ : Sym2 (Site d))
    (ω : ConfigSpace (Sym2 (Site d)))
    (hPadj : ∀ i < N, (hypercubicLattice d).Adj (P i) (P (i + 1))) {k : ℕ} (hk : k < N) :
    IsOpenEdge d (tbb_force (tsg_edgesAt (tsg_sites P N)) (tsg_pattern P N e₀ e₁ e₂) ω)
      (P k) (P (k + 1)) := by
  classical
  refine ⟨hPadj k hk, ?_⟩
  rw [tsg_force_on _ _ (Or.inl (tsg_mem_sites_of (by omega))) (hPadj k hk)]
  unfold tsg_pattern
  simp only [decide_eq_true_eq]
  left
  unfold tsg_pathEdges
  exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩

/-- An attaching edge `{w, P i}` that was a lattice edge is open after the surgery. -/
theorem tsg_force_attach_open {P : ℕ → Site d} {N : ℕ} {e₀ e₁ e₂ : Sym2 (Site d)}
    (ω : ConfigSpace (Sym2 (Site d))) {w : Site d} {i : ℕ} (hi : i ≤ N)
    (hadj : (hypercubicLattice d).Adj w (P i)) (he : s(w, P i) = e₀ ∨ s(w, P i) = e₁ ∨
      s(w, P i) = e₂) :
    IsOpenEdge d (tbb_force (tsg_edgesAt (tsg_sites P N)) (tsg_pattern P N e₀ e₁ e₂) ω)
      w (P i) := by
  classical
  refine ⟨hadj, ?_⟩
  rw [tsg_force_on _ _ (Or.inr (tsg_mem_sites_of hi)) hadj]
  unfold tsg_pattern
  simp only [decide_eq_true_eq]
  exact Or.inr he

/-- An open edge at `σ` after the surgery is a path edge or an attaching edge. -/
theorem tsg_force_open_spec {P : ℕ → Site d} {N : ℕ} {e₀ e₁ e₂ : Sym2 (Site d)}
    {ω : ConfigSpace (Sym2 (Site d))} {a b : Site d} (hσ : a ∈ tsg_sites P N ∨ b ∈ tsg_sites P N)
    (h : IsOpenEdge d (tbb_force (tsg_edgesAt (tsg_sites P N)) (tsg_pattern P N e₀ e₁ e₂) ω)
      a b) :
    (∃ k < N, s(a, b) = s(P k, P (k + 1))) ∨ s(a, b) = e₀ ∨ s(a, b) = e₁ ∨ s(a, b) = e₂ := by
  classical
  have h2 := h.2
  rw [tsg_force_on _ _ hσ h.1] at h2
  unfold tsg_pattern at h2
  simp only [decide_eq_true_eq] at h2
  rcases h2 with h2 | h2
  · left
    unfold tsg_pathEdges at h2
    obtain ⟨k, hk, hk'⟩ := Finset.mem_image.mp h2
    exact ⟨k, Finset.mem_range.mp hk, hk'.symm⟩
  · exact Or.inr h2

/-- After the surgery, the clusters off `σ` are unchanged. -/
theorem tsg_cluster_off {σ : Finset (Site d)} {S : Finset (Site d)}
    (η ω : ConfigSpace (Sym2 (Site d))) (b : Site d) :
    clusterWithin d (tbb_force (tsg_edgesAt σ) η ω) (((S \ σ : Finset (Site d))) : Set (Site d)) b =
      clusterWithin d ω (((S \ σ : Finset (Site d))) : Set (Site d)) b := by
  refine tmb_clusterWithin_congr (S \ σ) b fun e he => ?_
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_edgesWithinFinset.mp (Finset.mem_coe.mp he)
  exact tsg_force_off η ω (Finset.mem_sdiff.mp hu).2 (Finset.mem_sdiff.mp hv).2

/-- A site of a cluster is connected to its root inside the cluster. -/
theorem tsg_conn_in_cluster {ω : ConfigSpace (Sym2 (Site d))} {T : Set (Site d)} {b a : Site d}
    (ha : a ∈ clusterWithin d ω T b) :
    ω ∈ withinConnEvent d (clusterWithin d ω T b) b a :=
  tbb_conn_restrict (tmb_clusterWithin_subset ω T b) le_rfl (anT_mem_within_iff_cluster.mpr ha)

/-- Median facts: two indices strictly on the same side of the median of three are impossible,
and an index different from the median lies strictly on one side. -/
theorem tsg_med_arm_disjoint {i₀ i₁ i₂ k : ℕ} (h₁ : tsg_arm (tsg_med i₀ i₁ i₂) i₁ k)
    (h₂ : tsg_arm (tsg_med i₀ i₁ i₂) i₂ k) : False := by
  unfold tsg_arm tsg_med at *
  omega


/-- Membership in `S \ σ`, as sets. -/
theorem tsg_mem_sdiff {S σ : Finset (Site d)} {a : Site d} :
    a ∈ ((S \ σ : Finset (Site d)) : Set (Site d)) ↔ a ∈ S ∧ a ∉ σ := by
  simp

open scoped Classical in
/-- **An arm of the branch point.** After the surgery, `c = P m` is joined to the green site `g`
inside `{c} ∪ Y(g) ∪ {P k : k in the arm from m to i}`, where `w ∈ Y(g) = C_{S \ σ}(g)` is
attached to `P i`. -/
theorem tsg_arm_conn {S : Finset (Site d)} {P : ℕ → Site d} {N : ℕ} {e₀ e₁ e₂ : Sym2 (Site d)}
    {ω : ConfigSpace (Sym2 (Site d))}
    (hPadj : ∀ i < N, (hypercubicLattice d).Adj (P i) (P (i + 1)))
    {m i : ℕ} (hm : m ≤ N) (hi : i ≤ N) {w g : Site d}
    (hw : w ∈ clusterWithin d ω (((S \ tsg_sites P N : Finset (Site d))) : Set (Site d)) g)
    (hadj : (hypercubicLattice d).Adj w (P i)) (he : s(w, P i) = e₀ ∨ s(w, P i) = e₁ ∨
      s(w, P i) = e₂) :
    tbb_force (tsg_edgesAt (tsg_sites P N)) (tsg_pattern P N e₀ e₁ e₂) ω ∈
      withinConnEvent d ((insert (P m) (((S \ tsg_sites P N).filter (fun a => a ∈
        clusterWithin d ω (((S \ tsg_sites P N : Finset (Site d))) : Set (Site d)) g)) ∪
          tsg_armSites P N m i) : Finset (Site d)) : Set (Site d)) (P m) g := by
  classical
  set σ := tsg_sites P N
  set ω' := tbb_force (tsg_edgesAt σ) (tsg_pattern P N e₀ e₁ e₂) ω
  set Y := clusterWithin d ω (((S \ σ : Finset (Site d))) : Set (Site d)) g
  set W : Finset (Site d) := insert (P m) ((S \ σ).filter (fun a => a ∈ Y) ∪ tsg_armSites P N m i)
  have hopen : ∀ k < N, IsOpenEdge d ω' (P k) (P (k + 1)) := fun k hk =>
    tsg_force_path_open e₀ e₁ e₂ ω hPadj hk
  have hYW : Y ⊆ (W : Set (Site d)) := by
    intro a ha
    have ha' := tsg_mem_sdiff.mp (tmb_clusterWithin_subset ω _ g ha)
    simp only [W, Finset.coe_insert, Finset.coe_union, Finset.coe_filter, Set.mem_insert_iff,
      Set.mem_union, Set.mem_ofPred_eq]
    exact Or.inr (Or.inl ⟨Finset.mem_sdiff.mpr ha', ha⟩)
  have harmW : ∀ k ≤ N, (k = m ∨ tsg_arm m i k) → P k ∈ (W : Set (Site d)) := by
    intro k hk hk'
    simp only [W, Finset.coe_insert, Finset.coe_union, Set.mem_insert_iff, Set.mem_union,
      Finset.mem_coe]
    rcases hk' with rfl | hk'
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (tsg_mem_armSites.mpr ⟨k, hk, hk', rfl⟩))
  -- along the path from `P m` to `P i`
  have h1 : ω' ∈ withinConnEvent d (W : Set (Site d)) (P m) (P i) := by
    refine tbr_withinConnEvent_mono ?_ _ _ (tsg_path_conn_any hopen hm hi)
    rintro a ⟨k, hk1, hk2, rfl⟩
    refine harmW k (by omega) ?_
    unfold tsg_arm
    omega
  -- the attaching edge
  have h2 : ω' ∈ withinConnEvent d (W : Set (Site d)) (P i) w := by
    refine tbb_conn_of_edge (harmW i hi (by unfold tsg_arm; omega)) (hYW hw) ?_
    exact isOpenEdge_symm (tsg_force_attach_open ω hi hadj he)
  -- inside the cluster `Y`, unchanged by the surgery
  have h3 : ω' ∈ withinConnEvent d (W : Set (Site d)) w g := by
    have hY' : clusterWithin d ω' (((S \ σ : Finset (Site d))) : Set (Site d)) g = Y :=
      tsg_cluster_off _ ω g
    have hw' : w ∈ clusterWithin d ω' (((S \ σ : Finset (Site d))) : Set (Site d)) g := by
      rw [hY']; exact hw
    have := tsg_conn_in_cluster hw'
    rw [hY'] at this
    exact tbs_withinConn_comm.mp (tbr_withinConnEvent_mono hYW _ _ this)
  exact tbs_withinConn_trans h1 (tbs_withinConn_trans h2 h3)

/-- **The surgery produces a branch point** (Barsky–Aizenman (1991), proof of Lemma 3.2, `K = 0`).
Let `P` be a self-avoiding lattice path whose sites `σ` lie in `S` and hold no green site, and let
the clusters `Y₀ ∋ 0` (or `0 = P i₀`), `Y₁ ∋ g₁`, `Y₂ ∋ g₂` of `S \ σ` be attached to `P i₀`,
`P i₁`, `P i₂` by open edges, where `C_S(0)` misses `G` and `g₁ ↮ g₂` inside `S`. Opening the path
and the three attaching edges and closing every other lattice edge at `σ` makes `P m` a branch
point, `m` the median of `i₀, i₁, i₂`. -/
theorem tsg_surgery_branch {S G : Finset (Site d)} {ω : ConfigSpace (Sym2 (Site d))}
    {P : ℕ → Site d} {N : ℕ}
    (hPinj : ∀ i ≤ N, ∀ j ≤ N, P i = P j → i = j)
    (hPadj : ∀ i < N, (hypercubicLattice d).Adj (P i) (P (i + 1)))
    (hσS : tsg_sites P N ⊆ S) (hσG : Disjoint (tsg_sites P N) G)
    {i₀ i₁ i₂ : ℕ} (hi₀ : i₀ ≤ N) (hi₁ : i₁ ≤ N) (hi₂ : i₂ ≤ N)
    {u₀ w₁ w₂ g₁ g₂ : Site d} (hg₁ : g₁ ∈ G) (hg₂ : g₂ ∈ G) (h0S : origin d ∈ S)
    (hcut : ω ∉ tbs_toG (S : Set (Site d)) (origin d) G)
    (hsep : ω ∉ withinConnEvent d (S : Set (Site d)) g₁ g₂)
    (hA : (origin d ∉ tsg_sites P N ∧
        u₀ ∈ clusterWithin d ω (((S \ tsg_sites P N : Finset (Site d))) : Set (Site d))
          (origin d) ∧ IsOpenEdge d ω u₀ (P i₀)) ∨ (P i₀ = origin d ∧ u₀ = origin d))
    (hB : w₁ ∈ clusterWithin d ω (((S \ tsg_sites P N : Finset (Site d))) : Set (Site d)) g₁ ∧
      IsOpenEdge d ω w₁ (P i₁))
    (hC : w₂ ∈ clusterWithin d ω (((S \ tsg_sites P N : Finset (Site d))) : Set (Site d)) g₂ ∧
      IsOpenEdge d ω w₂ (P i₂)) :
    tbb_force (tsg_edgesAt (tsg_sites P N))
        (tsg_pattern P N s(u₀, P i₀) s(w₁, P i₁) s(w₂, P i₂)) ω ∈
      tbb_branch S G (P (tsg_med i₀ i₁ i₂)) := by
  classical
  set σ := tsg_sites P N with hσdef
  set m := tsg_med i₀ i₁ i₂ with hmdef
  have hmed : m = max (min i₀ i₁) (min (max i₀ i₁) i₂) := rfl
  have hmN : m ≤ N := by omega
  set e₀ := s(u₀, P i₀)
  set e₁ := s(w₁, P i₁)
  set e₂ := s(w₂, P i₂)
  set ω' := tbb_force (tsg_edgesAt σ) (tsg_pattern P N e₀ e₁ e₂) ω with hω'
  set Y : Site d → Set (Site d) := fun b =>
    clusterWithin d ω (((S \ σ : Finset (Site d))) : Set (Site d)) b with hYdef
  have hYmem : ∀ {a b}, a ∈ Y b → a ∈ S ∧ a ∉ σ := fun ha =>
    tsg_mem_sdiff.mp (tmb_clusterWithin_subset ω _ _ ha)
  have hYS : ∀ {a b}, a ∈ Y b → ω ∈ withinConnEvent d (S : Set (Site d)) b a := by
    intro a b ha
    refine tbr_withinConnEvent_mono (fun t ht => (tsg_mem_sdiff.mp ht).1) _ _
      (anT_mem_within_iff_cluster.mpr ha)
  have hσmem : ∀ {k}, k ≤ N → P k ∈ σ := fun hk => tsg_mem_sites_of hk
  have hPS : ∀ {k}, k ≤ N → P k ∈ S := fun hk => hσS (hσmem hk)
  have hopen : ∀ k < N, IsOpenEdge d ω' (P k) (P (k + 1)) := fun k hk =>
    tsg_force_path_open e₀ e₁ e₂ ω hPadj hk
  have hcY0 : ∀ {g}, g ∈ G → g ∈ Y (origin d) → False := by
    intro g hg hgY
    exact hcut (by
      simp only [tbs_toG, Set.mem_iUnion]
      exact ⟨g, hg, hYS hgY⟩)
  have hY12 : ∀ {a}, a ∈ Y g₁ → a ∈ Y g₂ → False := by
    intro a h1 h2
    exact hsep (tbs_withinConn_trans (hYS h1) (tbs_withinConn_comm.mp (hYS h2)))
  have hg₁Y : g₁ ∈ Y g₁ := by
    have := hB.1.2.1
    exact ⟨this, this, connectedWithin_refl _ _ ⟨g₁, this⟩⟩
  have hg₂Y : g₂ ∈ Y g₂ := by
    have := hC.1.2.1
    exact ⟨this, this, connectedWithin_refl _ _ ⟨g₂, this⟩⟩
  have hw₁σ : w₁ ∉ σ := (hYmem hB.1).2
  have hw₂σ : w₂ ∉ σ := (hYmem hC.1).2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- `0 ↔ P i₀ ↔ P m` inside `S`
    have hpath : ω' ∈ withinConnEvent d (S : Set (Site d)) (P i₀) (P m) := by
      refine tbr_withinConnEvent_mono ?_ _ _ (tsg_path_conn_any hopen hi₀ hmN)
      rintro a ⟨k, hk1, hk2, rfl⟩
      exact Finset.mem_coe.mpr (hPS (by omega))
    rcases hA with ⟨_, hu₀, hedge⟩ | ⟨hP0, rfl⟩
    · have hY' : clusterWithin d ω' (((S \ σ : Finset (Site d))) : Set (Site d)) (origin d) =
          Y (origin d) := tsg_cluster_off _ ω _
      have hu₀' : u₀ ∈ clusterWithin d ω' (((S \ σ : Finset (Site d))) : Set (Site d))
          (origin d) := by rw [hY']; exact hu₀
      have h1 : ω' ∈ withinConnEvent d (S : Set (Site d)) (origin d) u₀ :=
        tbr_withinConnEvent_mono (fun t ht => (tsg_mem_sdiff.mp ht).1) _ _
          (anT_mem_within_iff_cluster.mpr hu₀')
      have h2 : ω' ∈ withinConnEvent d (S : Set (Site d)) u₀ (P i₀) :=
        tbb_conn_of_edge (Finset.mem_coe.mpr (hYmem hu₀).1) (Finset.mem_coe.mpr (hPS hi₀))
          (tsg_force_attach_open ω hi₀ hedge.1 (Or.inl rfl))
      exact tbs_withinConn_trans h1 (tbs_withinConn_trans h2 hpath)
    · rw [← hP0]; exact hpath
  · -- the cut: `Z = Y₀ ∪ {P k : k strictly on the side of i₀}` is closed off `P m`
    intro hG
    simp only [tbs_toG, Set.mem_iUnion] at hG
    obtain ⟨g, hg, hconn⟩ := hG
    have h0c : origin d ≠ P m := by
      have := hconn.1
      rw [tbb_coe_erase] at this
      exact fun h => this.2 (Set.mem_singleton_iff.mpr h)
    set Z : Set (Site d) := Y (origin d) ∪
      {a | ∃ k ≤ N, ((i₀ < m ∧ k < m) ∨ (m < i₀ ∧ m < k)) ∧ P k = a} with hZ
    have h0Z : origin d ∈ Z := by
      rcases hA with ⟨h0σ, _, _⟩ | ⟨hP0, _⟩
      · exact Or.inl ⟨tsg_mem_sdiff.mpr ⟨h0S, h0σ⟩, tsg_mem_sdiff.mpr ⟨h0S, h0σ⟩,
          connectedWithin_refl _ _ ⟨origin d, tsg_mem_sdiff.mpr ⟨h0S, h0σ⟩⟩⟩
      · have hne : i₀ ≠ m := fun h => h0c (by rw [← hP0, h])
        exact Or.inr ⟨i₀, hi₀, by omega, hP0⟩
    have hclosed : ∀ a ∈ Z, ∀ t ∈ ((S.erase (P m) : Finset (Site d)) : Set (Site d)),
        IsOpenEdge d ω' a t → t ∈ Z := by
      intro a ha t ht hat
      rw [tbb_coe_erase] at ht
      have htS : t ∈ S := Finset.mem_coe.mp ht.1
      have htc : t ≠ P m := fun h => ht.2 (Set.mem_singleton_iff.mpr h)
      rcases ha with haY | ⟨k, hk, hsd, rfl⟩
      · have haσ : a ∉ σ := (hYmem haY).2
        by_cases htσ : t ∈ σ
        · obtain ⟨j, hj, rfl⟩ := tsg_mem_sites.mp htσ
          rcases tsg_force_open_spec (Or.inr htσ) hat with ⟨l, hl, hle⟩ | he | he | he
          · exfalso
            rcases Sym2.eq_iff.mp hle with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact haσ (h1 ▸ hσmem (by omega))
            · exact haσ (h1 ▸ hσmem (by omega))
          · rcases Sym2.eq_iff.mp he with ⟨_, h2⟩ | ⟨h1, _⟩
            · have hj0 : j = i₀ := hPinj j hj i₀ hi₀ h2
              have hjm : j ≠ m := fun h => htc (by rw [h])
              exact Or.inr ⟨j, hj, by omega, rfl⟩
            · exact absurd (h1 ▸ hσmem hi₀) haσ
          · exfalso
            rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨h1, _⟩
            · subst h1
              have : ω ∈ withinConnEvent d (S : Set (Site d)) (origin d) g₁ :=
                tbs_withinConn_trans (hYS haY) (tbs_withinConn_comm.mp (hYS hB.1))
              exact hcut (by simp only [tbs_toG, Set.mem_iUnion]; exact ⟨g₁, hg₁, this⟩)
            · exact haσ (h1 ▸ hσmem hi₁)
          · exfalso
            rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨h1, _⟩
            · subst h1
              have : ω ∈ withinConnEvent d (S : Set (Site d)) (origin d) g₂ :=
                tbs_withinConn_trans (hYS haY) (tbs_withinConn_comm.mp (hYS hC.1))
              exact hcut (by simp only [tbs_toG, Set.mem_iUnion]; exact ⟨g₂, hg₂, this⟩)
            · exact haσ (h1 ▸ hσmem hi₂)
        · have hat' : IsOpenEdge d ω a t :=
            ⟨hat.1, by rw [← tsg_force_off _ ω haσ htσ]; exact hat.2⟩
          exact Or.inl (clusterWithin_closed haY (tsg_mem_sdiff.mpr ⟨htS, htσ⟩) hat')
      · have hPkσ : P k ∈ σ := hσmem hk
        have spec := tsg_force_open_spec (Or.inl hPkσ) hat
        by_cases htσ : t ∈ σ
        · obtain ⟨j, hj, rfl⟩ := tsg_mem_sites.mp htσ
          have hjm : j ≠ m := fun h => htc (by rw [h])
          rcases spec with ⟨l, hl, hle⟩ | he | he | he
          · rcases Sym2.eq_iff.mp hle with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have := hPinj k hk l (by omega) h1
              have := hPinj j hj (l + 1) (by omega) h2
              exact Or.inr ⟨j, hj, by omega, rfl⟩
            · have := hPinj k hk (l + 1) (by omega) h1
              have := hPinj j hj l (by omega) h2
              exact Or.inr ⟨j, hj, by omega, rfl⟩
          · exfalso
            rcases hA with ⟨_, hu₀, _⟩ | ⟨hP0, hu⟩
            · have hu₀σ : u₀ ∉ σ := (hYmem hu₀).2
              rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hu₀σ (h1 ▸ hPkσ)
              · exact hu₀σ (h2 ▸ hσmem hj)
            · have hkj : P k = P j := by
                rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rw [h1, h2, hu, hP0]
                · rw [h1, h2, hu, hP0]
              exact hat.1.ne hkj
          · exfalso
            rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hw₁σ (h1 ▸ hPkσ)
            · exact hw₁σ (h2 ▸ hσmem hj)
          · exfalso
            rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hw₂σ (h1 ▸ hPkσ)
            · exact hw₂σ (h2 ▸ hσmem hj)
        · rcases spec with ⟨l, hl, hle⟩ | he | he | he
          · exfalso
            rcases Sym2.eq_iff.mp hle with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact htσ (h2 ▸ hσmem (by omega))
            · exact htσ (h2 ▸ hσmem (by omega))
          · rcases Sym2.eq_iff.mp he with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact absurd (h2 ▸ hσmem hi₀) htσ
            · rcases hA with ⟨_, hu₀, _⟩ | ⟨hP0, hu⟩
              · exact Or.inl (h2 ▸ hu₀)
              · exfalso; rw [h2, hu, ← hP0] at htσ; exact htσ (hσmem hi₀)
          · exfalso
            rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hw₁σ (h1 ▸ hPkσ)
            · have := hPinj k hk i₁ hi₁ h1
              omega
          · exfalso
            rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hw₂σ (h1 ▸ hPkσ)
            · have := hPinj k hk i₂ hi₂ h1
              omega
    have hgZ : g ∈ Z :=
      tmb_clusterWithin_subset_of_closed h0Z hclosed (anT_mem_within_iff_cluster.mp hconn)
    rcases hgZ with hgY | ⟨k, hk, _, hkg⟩
    · exact hcY0 hg hgY
    · exact Finset.disjoint_left.mp hσG (hkg ▸ hσmem hk) hg
  · -- the two arms
    set W₁ : Finset (Site d) := (S \ σ).filter (fun a => a ∈ Y g₁) ∪ tsg_armSites P N m i₁
    set W₂ : Finset (Site d) := (S \ σ).filter (fun a => a ∈ Y g₂) ∪ tsg_armSites P N m i₂
    have hWS : ∀ {g i}, (S \ σ).filter (fun a => a ∈ Y g) ∪ tsg_armSites P N m i ⊆ S := by
      intro g i a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).1
      · obtain ⟨k, hk, _, rfl⟩ := tsg_mem_armSites.mp ha
        exact hPS hk
    have hcW : ∀ {g i}, P m ∉ (S \ σ).filter (fun a => a ∈ Y g) ∪ tsg_armSites P N m i := by
      intro g i ha
      rcases Finset.mem_union.mp ha with ha | ha
      · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).2 (hσmem hmN)
      · obtain ⟨k, hk, harm, hkm⟩ := tsg_mem_armSites.mp ha
        have := hPinj k hk m hmN hkm
        unfold tsg_arm at harm
        omega
    have hgW : ∀ {g i}, g ∈ Y g → g ∈ (S \ σ).filter (fun a => a ∈ Y g) ∪
        tsg_armSites P N m i := by
      intro g i hgY
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr (hYmem hgY), hgY⟩)
    refine ⟨g₁, hg₁, g₂, hg₂, W₁, W₂, hWS, hWS, ?_, hcW, hcW, hgW hg₁Y, hgW hg₂Y, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro a ha₁ ha₂
      rcases Finset.mem_union.mp ha₁ with ha₁ | ha₁ <;>
        rcases Finset.mem_union.mp ha₂ with ha₂ | ha₂
      · exact hY12 (Finset.mem_filter.mp ha₁).2 (Finset.mem_filter.mp ha₂).2
      · obtain ⟨k, hk, _, rfl⟩ := tsg_mem_armSites.mp ha₂
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha₁).1).2 (hσmem hk)
      · obtain ⟨k, hk, _, rfl⟩ := tsg_mem_armSites.mp ha₁
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha₂).1).2 (hσmem hk)
      · obtain ⟨k, hk, harm₁, rfl⟩ := tsg_mem_armSites.mp ha₁
        obtain ⟨k', hk', harm₂, hkk'⟩ := tsg_mem_armSites.mp ha₂
        have := hPinj k' hk' k hk hkk'
        subst this
        exact tsg_med_arm_disjoint harm₁ harm₂
    · exact tsg_arm_conn hPadj hmN hi₁ hB.1 hB.2.1 (Or.inr (Or.inl rfl))
    · exact tsg_arm_conn hPadj hmN hi₂ hC.1 hC.2.1 (Or.inr (Or.inr rfl))

/-! ## D. The surgery on the point-split event -/

/-- **Every point-split configuration is sent to a branch point on the path.** If `x, y, z` lie
on a self-avoiding lattice path `P` inside `S` with no green site, every configuration of
`𝓔_s(x, y, z)` is sent by resetting the lattice edges at the sites of `P` into `𝓔(c)` for some
site `c` of `P`. -/
theorem tsg_Es_surgery {S G : Finset (Site d)} {P : ℕ → Site d} {N : ℕ}
    (hPinj : ∀ i ≤ N, ∀ j ≤ N, P i = P j → i = j)
    (hPadj : ∀ i < N, (hypercubicLattice d).Adj (P i) (P (i + 1)))
    (hσS : tsg_sites P N ⊆ S) (hσG : Disjoint (tsg_sites P N) G) (h0S : origin d ∈ S)
    {ix iy iz : ℕ} (hix : ix ≤ N) (hiy : iy ≤ N) (hiz : iz ≤ N)
    {ω : ConfigSpace (Sym2 (Site d))} (hω : ω ∈ tbs_Es (S : Set (Site d)) G (P ix) (P iy) (P iz)) :
    ∃ η : ConfigSpace (Sym2 (Site d)), tbb_force (tsg_edgesAt (tsg_sites P N)) η ω ∈
      ⋃ c ∈ tsg_sites P N, tbb_branch S G c := by
  classical
  set σ := tsg_sites P N with hσdef
  obtain ⟨⟨h0x, hcut⟩, hU⟩ := hω
  simp only [Set.mem_iUnion] at hU
  obtain ⟨g₁, hg₁, g₂, hg₂, ⟨hyg, hzg⟩, hsep⟩ := hU
  have hcoe : ((S \ σ : Finset (Site d)) : Set (Site d)) =
      (S : Set (Site d)) \ (σ : Set (Site d)) :=
    Finset.coe_sdiff _ _
  have hσ : ∀ {k}, k ≤ N → P k ∈ (σ : Set (Site d)) := fun hk =>
    Finset.mem_coe.mpr (tsg_mem_sites_of hk)
  -- the two green clusters
  obtain ⟨w₁, hw₁, s₁, hs₁σ, _, hw₁s⟩ := tsg_exists_attach (σ := (σ : Set (Site d)))
    (tbs_withinConn_comm.mp hyg) (fun h => Finset.disjoint_left.mp hσG (Finset.mem_coe.mp h) hg₁)
    (hσ hiy)
  obtain ⟨i₁, hi₁, rfl⟩ := tsg_mem_sites.mp (Finset.mem_coe.mp hs₁σ)
  obtain ⟨w₂, hw₂, s₂, hs₂σ, _, hw₂s⟩ := tsg_exists_attach (σ := (σ : Set (Site d)))
    (tbs_withinConn_comm.mp hzg) (fun h => Finset.disjoint_left.mp hσG (Finset.mem_coe.mp h) hg₂)
    (hσ hiz)
  obtain ⟨i₂, hi₂, rfl⟩ := tsg_mem_sites.mp (Finset.mem_coe.mp hs₂σ)
  rw [← hcoe] at hw₁ hw₂
  -- the cluster of the origin
  have hA : ∃ i₀ ≤ N, ∃ u₀ : Site d, (origin d ∉ σ ∧
      u₀ ∈ clusterWithin d ω (((S \ σ : Finset (Site d))) : Set (Site d)) (origin d) ∧
        IsOpenEdge d ω u₀ (P i₀)) ∨ (P i₀ = origin d ∧ u₀ = origin d) := by
    by_cases h0σ : origin d ∈ σ
    · obtain ⟨i₀, hi₀, hP⟩ := tsg_mem_sites.mp h0σ
      exact ⟨i₀, hi₀, origin d, Or.inr ⟨hP, rfl⟩⟩
    · obtain ⟨u₀, hu₀, s₀, hs₀σ, _, hu₀s⟩ := tsg_exists_attach (σ := (σ : Set (Site d))) h0x
        (fun h => h0σ (Finset.mem_coe.mp h)) (hσ hix)
      obtain ⟨i₀, hi₀, rfl⟩ := tsg_mem_sites.mp (Finset.mem_coe.mp hs₀σ)
      rw [← hcoe] at hu₀
      exact ⟨i₀, hi₀, u₀, Or.inl ⟨h0σ, hu₀, hu₀s⟩⟩
  obtain ⟨i₀, hi₀, u₀, hA⟩ := hA
  refine ⟨tsg_pattern P N s(u₀, P i₀) s(w₁, P i₁) s(w₂, P i₂), ?_⟩
  simp only [Set.mem_iUnion]
  refine ⟨P (tsg_med i₀ i₁ i₂), tsg_mem_sites_of (by unfold tsg_med; omega), ?_⟩
  exact tsg_surgery_branch hPinj hPadj hσS hσG hi₀ hi₁ hi₂ hg₁ hg₂ h0S hcut hsep hA
    ⟨hw₁, hw₁s⟩ ⟨hw₂, hw₂s⟩

/-- **Lemma 3.2 of Barsky–Aizenman (1991), `K = 0` part, for a fixed green set** ((3.8)): if
`x, y, z` lie on a self-avoiding lattice path `P` inside `S` with no green site, then
`min(p, 1 - p)^|D| ℙ(𝓔_s(x, y, z)) ≤ 2^|D| ∑_{c ∈ P} ℙ(𝓔(c))`, `D` the lattice edges at `P`. -/
theorem tsg_Es_le_branch (p : ℝ≥0) (hp : p ≤ 1) {S G : Finset (Site d)} {P : ℕ → Site d}
    {N : ℕ}
    (hPinj : ∀ i ≤ N, ∀ j ≤ N, P i = P j → i = j)
    (hPadj : ∀ i < N, (hypercubicLattice d).Adj (P i) (P (i + 1)))
    (hσS : tsg_sites P N ⊆ S) (hσG : Disjoint (tsg_sites P N) G) (h0S : origin d ∈ S)
    {ix iy iz : ℕ} (hix : ix ≤ N) (hiy : iy ≤ N) (hiz : iz ≤ N) :
    min (p : ℝ) (1 - p) ^ (tsg_edgesAt (tsg_sites P N)).card *
        (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (tbs_Es (S : Set (Site d)) G (P ix) (P iy) (P iz)) ≤
      2 ^ (tsg_edgesAt (tsg_sites P N)).card * ∑ c ∈ tsg_sites P N,
        (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real (tbb_branch S G c) := by
  have hdep : StatMech.DependsOn (⋃ c ∈ tsg_sites P N, tbb_branch S G c)
      (edgesWithinFinset S : Set (Sym2 (Site d))) := by
    intro ω ω' hag
    simp only [Set.mem_iUnion]
    exact exists_congr fun c => exists_congr fun _ => tbb_branch_dependsOn S G c ω ω' hag
  refine (tbb_finiteEnergy_le p hp _ (edgesWithinFinset S) (tbs_indicator_dependsOn hdep)
    fun ω hω => tsg_Es_surgery hPinj hPadj hσS hσG h0S hix hiy hiz hω).trans ?_
  exact mul_le_mul_of_nonneg_left (measureReal_biUnion_finset_le _ _) (by positivity)

end Percolation

end StatMech
