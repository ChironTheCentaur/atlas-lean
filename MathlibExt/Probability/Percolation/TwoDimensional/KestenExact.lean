/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.TwoDimensional.PlanarCrossingDuality
public import MathlibExt.Probability.Percolation.GrimmettMarstrandFaceGrowth
public import MathlibExt.Probability.Percolation.BurtonKeane.FiniteModification
public import MathlibExt.Probability.Percolation.VanDenBergKeane

/-!
# Harris's theorem (`θ_2(1/2) = 0`) and Kesten's theorem (`p_c(ℤ²) = 1/2`)

This module proves unconditionally that critical Bernoulli bond percolation on the square lattice
`ℤ²` has no infinite open cluster at `p = 1/2` (Harris 1960) and that its critical probability is
exactly `1/2` (Kesten 1980).

## Proof architecture

Assume for contradiction that `θ_2(1/2) > 0`.

1. **Box and dual-box geometry (`Section A`):** For `m ≥ 2`, let `B_m = [-m, m]²`, let
   `boxEdgesFinset m` be the finite set of edges with both endpoints in `B_m`, and let
   `D_m = [-m, m - 1]²`. Every edge in `boxEdgesFinset m` has at least one flanking face in `D_m`;
   contrapositively, for adjacent faces `f, g ∉ D_m`, `sharedPrimalEdge f g ∉ boxEdgesFinset m`.
2. **Deterministic winding-number contradiction (`Section B`):** If every edge of `boxEdgesFinset m`
   is closed in `ω`, yet there is an open primal walk `γ` joining the left and right sides of `B_m`,
   closing `γ` inside `B_m` along the `y = 0` midline gives a closed primal walk `C` traversing
   `s(![0, 0], ![1, 0])` exactly once. Meanwhile, open face-dual arms in `D_mᶜ` leaving the top
   and bottom exterior boundaries of `D_m` connect both faces `![0, 0]` and `![0, -1]` to infinity
   without crossing `C`, forcing `windWalk C ![0, 0] = 0` and `windWalk C ![0, -1] = 0`,
   contradicting `windWalk C ![0, 0] + windWalk C ![0, -1] = 1` in `ZMod 2`.
3. **Four-fold symmetric exterior exit events (`Section C`):** Using the finite-cylinder
   Harris–FKG square-root trick (`fkg_sqrt_trick`) on increasing finite-horizon shell-exit events
   for both primal (`B_m`) and dual (`D_m`) boxes, and passing to the monotone limit `R → ∞` via
   `tendsto_measure_iInter_atTop`, we obtain an event `A` invariant under closing `boxEdgesFinset m`
   with `halfMeasure.real A ≥ 3 / 5 > 0`.
4. **Finite modification and Burton–Keane uniqueness (`Section D`):** By absolute continuity of
   finite edge modification (`map_setPattern_absolutelyContinuous`), closing `boxEdgesFinset m`
   yields `halfMeasure (A ∩ allClosed m) > 0`. Intersecting with the full-measure uniqueness event
   `numInfiniteClusters 2 ω = 1` (`numInfiniteClusters_eq_one_ae_of_theta_pos`) produces a
   configuration violating Section B. Hence `θ_2(1/2) = 0` (`theta_two_half_eq_zero`), so
   `1 / 2 ≤ p_c(2)`. Combined with `pc_two_le_half`, this establishes `p_c(2) = 1 / 2`
   (`pc_two_eq_half`).

## Main results

* `StatMech.TwoDim.theta_two_half_eq_zero`: `theta 2 (1 / 2 : ℝ≥0) (by norm_num) = 0`.
* `StatMech.TwoDim.pc_two_eq_half`: `pc 2 = 1 / 2`.

## References

* T. E. Harris, *A lower bound for the critical probability in a certain percolation process*,
  Proc. Cambridge Philos. Soc. 56 (1960), 13–20.
* H. Kesten, *The critical probability of bond percolation on the square lattice equals 1/2*,
  Comm. Math. Phys. 74 (1980), 41–59.
* H. Duminil-Copin, *Introduction to Bernoulli percolation*, lecture notes, IHÉS (2018),
  Corollary 4.2 and Theorem 4.3.
-/

@[expose] public section

open MeasureTheory Set Filter Topology SimpleGraph Finset
open scoped ENNReal NNReal BigOperators

namespace StatMech
namespace TwoDim

open StatMech.Lattice StatMech.Percolation StatMech.Universality
open MathlibExt.Probability.Percolation.BurtonKeaneWanted

/-! ## A. Box edges, dual boxes, and the key disjointness lemma -/

section BoxAndDualGeometry

private lemma site2_eta' (p : Site 2) : p = ![p 0, p 1] := by
  ext i; fin_cases i <;> rfl

/-- The finite set of all sites in `box 2 m = [-m, m]²`. -/
def boxSitesFinset (m : ℕ) : Finset (Site 2) :=
  ((Finset.Icc (-(m : ℤ)) m) ×ˢ (Finset.Icc (-(m : ℤ)) m)).image (fun p => ![p.1, p.2])

lemma mem_boxSitesFinset {m : ℕ} {x : Site 2} : x ∈ boxSitesFinset m ↔ x ∈ box 2 m := by
  simp only [boxSitesFinset, Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, rfl⟩ i
    fin_cases i
    · change a.natAbs ≤ m; omega
    · change b.natAbs ≤ m; omega
  · intro hx
    have h0 : (x 0).natAbs ≤ m := hx 0
    have h1 : (x 1).natAbs ≤ m := hx 1
    exact ⟨x 0, x 1, ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, (site2_eta' x).symm⟩

/-- The finite set of unordered site pairs with both endpoints in `box 2 m`. -/
def boxEdgesFinset (m : ℕ) : Finset (Sym2 (Site 2)) :=
  ((boxSitesFinset m) ×ˢ (boxSitesFinset m)).image (fun p => s(p.1, p.2))

lemma mem_boxEdgesFinset_mk {m : ℕ} {x y : Site 2} :
    s(x, y) ∈ boxEdgesFinset m ↔ x ∈ box 2 m ∧ y ∈ box 2 m := by
  simp only [boxEdgesFinset, Finset.mem_image, Finset.mem_product, mem_boxSitesFinset, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha, hb⟩
    · exact ⟨hb, ha⟩
  · rintro ⟨hx, hy⟩
    exact ⟨x, y, ⟨hx, hy⟩, rfl⟩

lemma box_mono_le {m n : ℕ} (hmn : m ≤ n) : box 2 m ⊆ box 2 n := by
  intro x hx i
  exact (hx i).trans hmn

/-- The dual box `D_m = [-m, m - 1] × [-m, m - 1]` of faces whose unit squares lie inside
`[-m, m]²`. -/
def dualBox (m : ℕ) : Set (Site 2) :=
  {f : Site 2 | -(m : ℤ) ≤ f 0 ∧ f 0 ≤ (m : ℤ) - 1 ∧ -(m : ℤ) ≤ f 1 ∧ f 1 ≤ (m : ℤ) - 1}

lemma mem_dualBox {m : ℕ} {f : Site 2} :
    f ∈ dualBox m ↔ -(m : ℤ) ≤ f 0 ∧ f 0 ≤ (m : ℤ) - 1 ∧ -(m : ℤ) ≤ f 1 ∧ f 1 ≤ (m : ℤ) - 1 :=
  Iff.rfl

lemma dualBox_mono {m n : ℕ} (hmn : m ≤ n) : dualBox m ⊆ dualBox n := by
  intro f hf; rw [mem_dualBox] at hf ⊢; omega

lemma dualBox_subset_box (m : ℕ) : dualBox m ⊆ box 2 m := by
  intro f hf i
  rw [mem_dualBox] at hf
  fin_cases i
  · change (f 0).natAbs ≤ m; omega
  · change (f 1).natAbs ≤ m; omega

lemma box_pred_subset_dualBox {R : ℕ} (hR : 1 ≤ R) : box 2 (R - 1) ⊆ dualBox R := by
  intro f hf
  have h0 : (f 0).natAbs ≤ R - 1 := hf 0
  have h1 : (f 1).natAbs ≤ R - 1 := hf 1
  rw [mem_dualBox]
  omega

/-- **Key disjointness lemma:** for `m ≥ 2`, if two adjacent faces `f, g` both lie outside
`dualBox m`, then their shared primal edge does not belong to `boxEdgesFinset m`. -/
lemma sharedPrimalEdge_not_mem_boxEdgesFinset {m : ℕ} (hm : 2 ≤ m) {f g : Site 2}
    (hadj : (hypercubicLattice 2).Adj f g) (hf : f ∉ dualBox m) (hg : g ∉ dualBox m) :
    sharedPrimalEdge f g ∉ boxEdgesFinset m := by
  intro hmem
  have hstep :
      (f 0 = g 0 ∧ (g 1 = f 1 + 1 ∨ f 1 = g 1 + 1)) ∨
      (f 1 = g 1 ∧ (g 0 = f 0 + 1 ∨ f 0 = g 0 + 1)) := by
    rw [hypercubicLattice_adj, Fin.sum_univ_two] at hadj; omega
  unfold sharedPrimalEdge at hmem
  split_ifs at hmem with h0
  · rw [mem_boxEdgesFinset_mk] at hmem
    have hp0 : (f 0).natAbs ≤ m := hmem.1 0
    have hp1 : (max (f 1) (g 1)).natAbs ≤ m := hmem.1 1
    have hq0 : (f 0 + 1).natAbs ≤ m := hmem.2 0
    rcases hstep with ⟨_, h1 | h1⟩ | ⟨_, h0' | h0'⟩
    · by_cases hcase : g 1 = -(m : ℤ)
      · exact hg (by rw [mem_dualBox]; omega)
      · exact hf (by rw [mem_dualBox]; omega)
    · by_cases hcase : f 1 = -(m : ℤ)
      · exact hf (by rw [mem_dualBox]; omega)
      · exact hg (by rw [mem_dualBox]; omega)
    · omega
    · omega
  · rw [mem_boxEdgesFinset_mk] at hmem
    have hp0 : (max (f 0) (g 0)).natAbs ≤ m := hmem.1 0
    have hp1 : (f 1).natAbs ≤ m := hmem.1 1
    have hq1 : (f 1 + 1).natAbs ≤ m := hmem.2 1
    rcases hstep with ⟨h0', _⟩ | ⟨h1, h0' | h0'⟩
    · exact h0 h0'
    · by_cases hcase : g 0 = -(m : ℤ)
      · exact hg (by rw [mem_dualBox]; omega)
      · exact hf (by rw [mem_dualBox]; omega)
    · by_cases hcase : f 0 = -(m : ℤ)
      · exact hf (by rw [mem_dualBox]; omega)
      · exact hg (by rw [mem_dualBox]; omega)

/-- Close all edges in `boxEdgesFinset m` while keeping all exterior edges unchanged. -/
noncomputable def clearBox (m : ℕ) (ω : ConfigSpace (Sym2 (Site 2))) :
    ConfigSpace (Sym2 (Site 2)) :=
  setPattern (boxEdgesFinset m) (fun _ => false) ω

lemma clearBox_idem (m : ℕ) (ω : ConfigSpace (Sym2 (Site 2))) :
    clearBox m (clearBox m ω) = clearBox m ω := by
  funext e
  unfold clearBox
  by_cases he : e ∈ boxEdgesFinset m
  · rw [setPattern_of_mem _ he, setPattern_of_mem _ he]
  · rw [setPattern_of_not_mem _ he, setPattern_of_not_mem _ he]

lemma clearBox_eq_self_of_allClosed {m : ℕ} {ω : ConfigSpace (Sym2 (Site 2))}
    (hcl : ∀ e ∈ boxEdgesFinset m, ω e = false) :
    clearBox m ω = ω := by
  funext e
  unfold clearBox
  by_cases he : e ∈ boxEdgesFinset m
  · rw [setPattern_of_mem _ he, hcl e he]
  · rw [setPattern_of_not_mem _ he]

lemma clearBox_mono (m : ℕ) {ω₁ ω₂ : ConfigSpace (Sym2 (Site 2))} (hle : ω₁ ≤ ω₂) :
    clearBox m ω₁ ≤ clearBox m ω₂ := by
  intro e
  unfold clearBox
  by_cases he : e ∈ boxEdgesFinset m
  · rw [setPattern_of_mem _ he, setPattern_of_mem _ he]
  · rw [setPattern_of_not_mem _ he, setPattern_of_not_mem _ he]; exact hle e

/-- On any vertex set disjoint from `dualBox m`, the face-open dual graph is unchanged by
`clearBox m`. -/
lemma faceDual_induce_clearBox_eq {m : ℕ} (hm : 2 ≤ m) {S : Set (Site 2)}
    (hdisj : ∀ f ∈ S, f ∉ dualBox m) (ω : ConfigSpace (Sym2 (Site 2))) :
    openSubgraphInduce 2 (fci_faceDualConfig (clearBox m ω)) S =
      openSubgraphInduce 2 (fci_faceDualConfig ω) S := by
  ext a b
  rw [openSubgraphInduce_adj, openSubgraphInduce_adj, ← fci_faceOpenDual_eq_openSubgraph,
    ← fci_faceOpenDual_eq_openSubgraph, fci_faceOpenDual_adj, fci_faceOpenDual_adj]
  constructor
  · rintro ⟨hadj, hcl⟩
    have hnot := sharedPrimalEdge_not_mem_boxEdgesFinset hm hadj (hdisj a.1 a.2) (hdisj b.1 b.2)
    rw [clearBox, setPattern_of_not_mem _ hnot] at hcl
    exact ⟨hadj, hcl⟩
  · rintro ⟨hadj, hcl⟩
    have hnot := sharedPrimalEdge_not_mem_boxEdgesFinset hm hadj (hdisj a.1 a.2) (hdisj b.1 b.2)
    exact ⟨hadj, by rw [clearBox, setPattern_of_not_mem _ hnot]; exact hcl⟩

end BoxAndDualGeometry

/-! ## B. Deterministic topological contradiction via `ℤ/2ℤ` winding numbers -/

section DeterministicContradiction

private lemma boxEdges_not_mem_of_open_and_closed {m : ℕ} {ω : ConfigSpace (Sym2 (Site 2))}
    (hcl : ∀ e ∈ boxEdgesFinset m, ω e = false) {u v : Site 2}
    (γ : (openSubgraph 2 ω).Walk u v) {e : Sym2 (Site 2)} (he : e ∈ boxEdgesFinset m) :
    e ∉ (γ.mapLe (openSubgraph_le ω)).edges := by
  intro hmem
  have hmem' : e ∈ γ.edges := by simpa [SimpleGraph.Walk.mapLe] using hmem
  have hopen : ω e = true := by
    induction e using Sym2.inductionOn with
    | _ x y => exact (γ.adj_of_mem_edges hmem').2
  exact Bool.noConfusion ((hcl e he).symm.trans hopen)

private lemma mem_box2_of_coords {m : ℕ} {x y : ℤ}
    (hx : -(m : ℤ) ≤ x) (hx' : x ≤ m) (hy : -(m : ℤ) ≤ y) (hy' : y ≤ m) :
    (![x, y] : Site 2) ∈ box 2 m := by
  intro i; fin_cases i
  · change x.natAbs ≤ m; omega
  · change y.natAbs ≤ m; omega

private lemma windWalk_zero_of_top_dual_arm {m R : ℕ} (hm : 2 ≤ m) (hR : m < R)
    {yL yR aTop : ℤ} (haT1 : -(m : ℤ) ≤ aTop) (haT2 : aTop ≤ (m : ℤ) - 1)
    {u : Site 2} (C : (hypercubicLattice 2).Walk u u)
    (hC_box : ∀ v ∈ C.support, v ∈ box 2 (R - 1))
    (hnot_C : ∀ e : Sym2 (Site 2), e ∈ boxEdgesFinset m →
      e ∉ (vertWalk (m : ℤ) yR 0).edges →
      e ∉ (horizWalk (m : ℤ) (-(m : ℤ)) 0).edges →
      e ∉ (vertWalk (-(m : ℤ)) 0 yL).edges → e ∉ C.edges)
    {gTop : Site 2} (hgTop : gTop ∉ dualBox R)
    (D4 : (hypercubicLattice 2).Walk ![aTop, (m : ℤ)] gTop)
    (hD4 : ∀ {a b : Site 2}, s(a, b) ∈ D4.edges → sharedPrimalEdge a b ∉ C.edges) :
    windWalk C ![0, 0] = 0 := by
  let D1 := vertWalk 0 0 ((m : ℤ) - 1)
  let D2 := horizWalk 0 aTop ((m : ℤ) - 1)
  let D3 := vertWalk aTop ((m : ℤ) - 1) (m : ℤ)
  let D_all := ((D1.append D2).append D3).append D4
  have hD1 : ∀ {a b : Site 2}, s(a, b) ∈ D1.edges → sharedPrimalEdge a b ∉ C.edges := by
    intro a b hab
    rw [mem_vertWalk_edges_iff] at hab
    rcases hab with ⟨t, ht1, ht2, heq⟩
    have hsh : sharedPrimalEdge a b = s(![0, t + 1], ![1, t + 1]) := by
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [sharedPrimalEdge_top]; rfl
      · have hadj : (hypercubicLattice 2).Adj (![0, t] : Site 2) ![0, t + 1] := by
          rw [hypercubicLattice_adj, Fin.sum_univ_two]; simp
        rw [← sharedPrimalEdge_comm_of_adj hadj, sharedPrimalEdge_top]; rfl
    rw [hsh]
    refine hnot_C _ ?_ ?_ ?_ ?_
    · rw [mem_boxEdgesFinset_mk]
      exact ⟨mem_box2_of_coords (by omega) (by omega) (by omega) (by omega),
        mem_box2_of_coords (by omega) (by omega) (by omega) (by omega)⟩
    · simp only [mem_vertWalk_edges_iff]; rintro ⟨s, _, _, h⟩
      rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        (have := congrFun h1 0; simp at *; omega)
    · simp only [mem_horizWalk_edges_iff]; rintro ⟨s, _, _, h⟩
      rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        (have := congrFun h1 1; simp at *; omega)
    · simp only [mem_vertWalk_edges_iff]; rintro ⟨s, _, _, h⟩
      rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        (have := congrFun h1 0; simp at *; omega)
  have hD2 : ∀ {a b : Site 2}, s(a, b) ∈ D2.edges → sharedPrimalEdge a b ∉ C.edges := by
    intro a b hab
    rw [mem_horizWalk_edges_iff] at hab
    rcases hab with ⟨t, ht1, ht2, heq⟩
    have hsh : sharedPrimalEdge a b = s(![t + 1, (m : ℤ) - 1], ![t + 1, (m : ℤ)]) := by
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [sharedPrimalEdge_right]; simp [faceCorner10, faceCorner11]
      · have hadj : (hypercubicLattice 2).Adj (![t, (m : ℤ) - 1] : Site 2)
            ![t + 1, (m : ℤ) - 1] := by
          rw [hypercubicLattice_adj, Fin.sum_univ_two]; simp
        rw [← sharedPrimalEdge_comm_of_adj hadj, sharedPrimalEdge_right]
        simp [faceCorner10, faceCorner11]
    rw [hsh]
    refine hnot_C _ ?_ ?_ ?_ ?_
    · rw [mem_boxEdgesFinset_mk]
      exact ⟨mem_box2_of_coords (by omega) (by omega) (by omega) (by omega),
        mem_box2_of_coords (by omega) (by omega) (by omega) (by omega)⟩
    · simp only [mem_vertWalk_edges_iff]; rintro ⟨s, _, _, h⟩
      rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        (have := congrFun h1 0; simp at *; omega)
    · simp only [mem_horizWalk_edges_iff]; rintro ⟨s, _, _, h⟩
      rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        (have := congrFun h1 1; simp at *; omega)
    · simp only [mem_vertWalk_edges_iff]; rintro ⟨s, _, _, h⟩
      rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        (have := congrFun h1 0; simp at *; omega)
  have hD3 : ∀ {a b : Site 2}, s(a, b) ∈ D3.edges → sharedPrimalEdge a b ∉ C.edges := by
    intro a b hab
    rw [mem_vertWalk_edges_iff] at hab
    rcases hab with ⟨t, ht1, ht2, heq⟩
    have ht_eq : t = (m : ℤ) - 1 := by omega
    subst ht_eq
    have hsh : sharedPrimalEdge a b = s(![aTop, (m : ℤ)], ![aTop + 1, (m : ℤ)]) := by
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [sharedPrimalEdge_top]; simp [faceCorner01, faceCorner11]
      · have hadj : (hypercubicLattice 2).Adj (![aTop, (m : ℤ) - 1] : Site 2)
            ![aTop, (m : ℤ) - 1 + 1] := by
          rw [hypercubicLattice_adj, Fin.sum_univ_two]; simp
        rw [← sharedPrimalEdge_comm_of_adj hadj, sharedPrimalEdge_top]
        simp [faceCorner01, faceCorner11]
    rw [hsh]
    refine hnot_C _ ?_ ?_ ?_ ?_
    · rw [mem_boxEdgesFinset_mk]
      exact ⟨mem_box2_of_coords (by omega) (by omega) (by omega) (by omega),
        mem_box2_of_coords (by omega) (by omega) (by omega) (by omega)⟩
    · simp only [mem_vertWalk_edges_iff]; rintro ⟨s, _, _, h⟩
      rw [Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (have := congrFun h1 0; have := congrFun h2 0; simp at *; omega)
    · simp only [mem_horizWalk_edges_iff]; rintro ⟨s, _, _, h⟩
      rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        (have := congrFun h1 1; simp at *; omega)
    · simp only [mem_vertWalk_edges_iff]; rintro ⟨s, _, _, h⟩
      rw [Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (have := congrFun h1 0; have := congrFun h2 0; simp at *; omega)
  have hD_all : ∀ {a b : Site 2}, s(a, b) ∈ D_all.edges → sharedPrimalEdge a b ∉ C.edges := by
    intro a b hab
    simp only [D_all, SimpleGraph.Walk.edges_append, List.mem_append] at hab
    rcases hab with ((h | h) | h) | h
    · exact hD1 h
    · exact hD2 h
    · exact hD3 h
    · exact hD4 h
  have heq := windWalk_eq_of_avoiding_dualWalk C D_all hD_all
  have hgT_box : gTop ∉ box 2 (R - 1) := fun h => hgTop (box_pred_subset_dualBox (by omega) h)
  rw [heq]
  exact windWalk_eq_zero_of_not_mem_box C hC_box hgT_box

private lemma windWalk_zero_of_bot_dual_arm {m R : ℕ} (hm : 2 ≤ m) (hR : m < R)
    {yL yR aBot : ℤ} (haB1 : -(m : ℤ) ≤ aBot) (haB2 : aBot ≤ (m : ℤ) - 1)
    {u : Site 2} (C : (hypercubicLattice 2).Walk u u)
    (hC_box : ∀ v ∈ C.support, v ∈ box 2 (R - 1))
    (hnot_C : ∀ e : Sym2 (Site 2), e ∈ boxEdgesFinset m →
      e ∉ (vertWalk (m : ℤ) yR 0).edges →
      e ∉ (horizWalk (m : ℤ) (-(m : ℤ)) 0).edges →
      e ∉ (vertWalk (-(m : ℤ)) 0 yL).edges → e ∉ C.edges)
    {gBot : Site 2} (hgBot : gBot ∉ dualBox R)
    (E4 : (hypercubicLattice 2).Walk ![aBot, -(m : ℤ) - 1] gBot)
    (hE4 : ∀ {a b : Site 2}, s(a, b) ∈ E4.edges → sharedPrimalEdge a b ∉ C.edges) :
    windWalk C ![0, -1] = 0 := by
  let E1 := vertWalk 0 (-1) (-(m : ℤ))
  let E2 := horizWalk 0 aBot (-(m : ℤ))
  let E3 := vertWalk aBot (-(m : ℤ)) (-(m : ℤ) - 1)
  let E_all := ((E1.append E2).append E3).append E4
  have hE1 : ∀ {a b : Site 2}, s(a, b) ∈ E1.edges → sharedPrimalEdge a b ∉ C.edges := by
    intro a b hab
    rw [mem_vertWalk_edges_iff] at hab
    rcases hab with ⟨t, ht1, ht2, heq⟩
    have hsh : sharedPrimalEdge a b = s(![0, t + 1], ![1, t + 1]) := by
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [sharedPrimalEdge_top]; rfl
      · have hadj : (hypercubicLattice 2).Adj (![0, t] : Site 2) ![0, t + 1] := by
          rw [hypercubicLattice_adj, Fin.sum_univ_two]; simp
        rw [← sharedPrimalEdge_comm_of_adj hadj, sharedPrimalEdge_top]; rfl
    rw [hsh]
    refine hnot_C _ ?_ ?_ ?_ ?_
    · rw [mem_boxEdgesFinset_mk]
      exact ⟨mem_box2_of_coords (by omega) (by omega) (by omega) (by omega),
        mem_box2_of_coords (by omega) (by omega) (by omega) (by omega)⟩
    · simp only [mem_vertWalk_edges_iff]; rintro ⟨s, _, _, h⟩
      rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        (have := congrFun h1 0; simp at *; omega)
    · simp only [mem_horizWalk_edges_iff]; rintro ⟨s, _, _, h⟩
      rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        (have := congrFun h1 1; simp at *; omega)
    · simp only [mem_vertWalk_edges_iff]; rintro ⟨s, _, _, h⟩
      rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        (have := congrFun h1 0; simp at *; omega)
  have hE2 : ∀ {a b : Site 2}, s(a, b) ∈ E2.edges → sharedPrimalEdge a b ∉ C.edges := by
    intro a b hab
    rw [mem_horizWalk_edges_iff] at hab
    rcases hab with ⟨t, ht1, ht2, heq⟩
    have hsh : sharedPrimalEdge a b = s(![t + 1, -(m : ℤ)], ![t + 1, -(m : ℤ) + 1]) := by
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [sharedPrimalEdge_right]; rfl
      · have hadj : (hypercubicLattice 2).Adj (![t, -(m : ℤ)] : Site 2)
            ![t + 1, -(m : ℤ)] := by
          rw [hypercubicLattice_adj, Fin.sum_univ_two]; simp
        rw [← sharedPrimalEdge_comm_of_adj hadj, sharedPrimalEdge_right]; rfl
    rw [hsh]
    refine hnot_C _ ?_ ?_ ?_ ?_
    · rw [mem_boxEdgesFinset_mk]
      exact ⟨mem_box2_of_coords (by omega) (by omega) (by omega) (by omega),
        mem_box2_of_coords (by omega) (by omega) (by omega) (by omega)⟩
    · simp only [mem_vertWalk_edges_iff]; rintro ⟨s, _, _, h⟩
      rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        (have := congrFun h1 0; simp at *; omega)
    · simp only [mem_horizWalk_edges_iff]; rintro ⟨s, _, _, h⟩
      rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        (have := congrFun h1 1; simp at *; omega)
    · simp only [mem_vertWalk_edges_iff]; rintro ⟨s, _, _, h⟩
      rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        (have := congrFun h1 0; simp at *; omega)
  have hE3 : ∀ {a b : Site 2}, s(a, b) ∈ E3.edges → sharedPrimalEdge a b ∉ C.edges := by
    intro a b hab
    rw [mem_vertWalk_edges_iff] at hab
    rcases hab with ⟨t, ht1, ht2, heq⟩
    have ht_eq : t = -(m : ℤ) - 1 := by omega
    subst ht_eq
    have hsh : sharedPrimalEdge a b = s(![aBot, -(m : ℤ)], ![aBot + 1, -(m : ℤ)]) := by
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [sharedPrimalEdge_top]; simp [faceCorner01, faceCorner11]
      · have hadj : (hypercubicLattice 2).Adj (![aBot, -(m : ℤ) - 1] : Site 2)
            ![aBot, -(m : ℤ) - 1 + 1] := by
          rw [hypercubicLattice_adj, Fin.sum_univ_two]; simp; omega
        rw [← sharedPrimalEdge_comm_of_adj hadj, sharedPrimalEdge_top]
        simp [faceCorner01, faceCorner11]
    rw [hsh]
    refine hnot_C _ ?_ ?_ ?_ ?_
    · rw [mem_boxEdgesFinset_mk]
      exact ⟨mem_box2_of_coords (by omega) (by omega) (by omega) (by omega),
        mem_box2_of_coords (by omega) (by omega) (by omega) (by omega)⟩
    · simp only [mem_vertWalk_edges_iff]; rintro ⟨s, _, _, h⟩
      rw [Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (have := congrFun h1 0; have := congrFun h2 0; simp at *; omega)
    · simp only [mem_horizWalk_edges_iff]; rintro ⟨s, _, _, h⟩
      rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        (have := congrFun h1 1; simp at *; omega)
    · simp only [mem_vertWalk_edges_iff]; rintro ⟨s, _, _, h⟩
      rw [Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (have := congrFun h1 0; have := congrFun h2 0; simp at *; omega)
  have hE_all : ∀ {a b : Site 2}, s(a, b) ∈ E_all.edges → sharedPrimalEdge a b ∉ C.edges := by
    intro a b hab
    simp only [E_all, SimpleGraph.Walk.edges_append, List.mem_append] at hab
    rcases hab with ((h | h) | h) | h
    · exact hE1 h
    · exact hE2 h
    · exact hE3 h
    · exact hE4 h
  have heq := windWalk_eq_of_avoiding_dualWalk C E_all hE_all
  have hgB_box : gBot ∉ box 2 (R - 1) := fun h => hgBot (box_pred_subset_dualBox (by omega) h)
  rw [heq]
  exact windWalk_eq_zero_of_not_mem_box C hC_box hgB_box

/-- **Deterministic Harris topological contradiction:** if every edge in `boxEdgesFinset m`
(`m ≥ 2`) is closed in `ω`, an open primal walk `γ` joins `![-m, y_L]` to `![m, y_R]`
(`|y_L|, |y_R| ≤ m`), and for a sufficiently large `R > m` enclosing `γ` there exist face-open
dual walks in `(dualBox m)ᶜ` from `![a_top, m]` and `![a_bot, -m - 1]`
(`a_top, a_bot ∈ [-m, m - 1]`) to faces outside `dualBox R`, then a contradiction arises in
`ZMod 2`. -/
theorem no_primal_bridge_and_dual_arms {m : ℕ} (hm : 2 ≤ m)
    {ω : ConfigSpace (Sym2 (Site 2))} (hcl : ∀ e ∈ boxEdgesFinset m, ω e = false)
    {yL yR : ℤ} (hyL1 : -(m : ℤ) ≤ yL) (hyL2 : yL ≤ m)
    (hyR1 : -(m : ℤ) ≤ yR) (hyR2 : yR ≤ m)
    (γ : (openSubgraph 2 ω).Walk ![-(m : ℤ), yL] ![(m : ℤ), yR])
    {R : ℕ} (hR : m < R)
    (hγ_box : ∀ v ∈ (γ.mapLe (openSubgraph_le ω)).support, v ∈ box 2 (R - 1))
    {aTop aBot : ℤ} (haT1 : -(m : ℤ) ≤ aTop) (haT2 : aTop ≤ (m : ℤ) - 1)
    (haB1 : -(m : ℤ) ≤ aBot) (haB2 : aBot ≤ (m : ℤ) - 1)
    {gTop gBot : Site 2} (hgTop : gTop ∉ dualBox R) (hgBot : gBot ∉ dualBox R)
    (hT_out : (![aTop, (m : ℤ)] : Site 2) ∉ dualBox m)
    (hB_out : (![aBot, -(m : ℤ) - 1] : Site 2) ∉ dualBox m)
    (hgT_out : gTop ∉ dualBox m) (hgB_out : gBot ∉ dualBox m)
    (Dtop : (openSubgraphInduce 2 (fci_faceDualConfig ω) (dualBox m)ᶜ).Walk
      ⟨![aTop, (m : ℤ)], hT_out⟩ ⟨gTop, hgT_out⟩)
    (Dbot : (openSubgraphInduce 2 (fci_faceDualConfig ω) (dualBox m)ᶜ).Walk
      ⟨![aBot, -(m : ℤ) - 1], hB_out⟩ ⟨gBot, hgB_out⟩) :
    False := by
  let γL : (hypercubicLattice 2).Walk ![-(m : ℤ), yL] ![(m : ℤ), yR] :=
    γ.mapLe (openSubgraph_le ω)
  let P1 := vertWalk (m : ℤ) yR 0
  let P2 := horizWalk (m : ℤ) (-(m : ℤ)) 0
  let P3 := vertWalk (-(m : ℤ)) 0 yL
  let Pin : (hypercubicLattice 2).Walk ![(m : ℤ), yR] ![-(m : ℤ), yL] :=
    (P1.append P2).append P3
  let C : (hypercubicLattice 2).Walk ![-(m : ℤ), yL] ![-(m : ℤ), yL] := γL.append Pin
  have hPin_boxEdges : ∀ e ∈ Pin.edges, e ∈ boxEdgesFinset m := by
    intro e he
    simp only [Pin, P1, P2, P3, SimpleGraph.Walk.edges_append, List.mem_append,
      mem_vertWalk_edges_iff, mem_horizWalk_edges_iff] at he
    rcases he with (⟨t, ht1, ht2, rfl⟩ | ⟨t, ht1, ht2, rfl⟩) | ⟨t, ht1, ht2, rfl⟩
    · rw [mem_boxEdgesFinset_mk]
      exact ⟨mem_box2_of_coords (by omega) (by omega) (by omega) (by omega),
        mem_box2_of_coords (by omega) (by omega) (by omega) (by omega)⟩
    · rw [mem_boxEdgesFinset_mk]
      exact ⟨mem_box2_of_coords (by omega) (by omega) (by omega) (by omega),
        mem_box2_of_coords (by omega) (by omega) (by omega) (by omega)⟩
    · rw [mem_boxEdgesFinset_mk]
      exact ⟨mem_box2_of_coords (by omega) (by omega) (by omega) (by omega),
        mem_box2_of_coords (by omega) (by omega) (by omega) (by omega)⟩
  have hPin_supp : ∀ v ∈ Pin.support, v ∈ box 2 m := by
    have hsupp_edge : ∀ {a b : Site 2} (t : (hypercubicLattice 2).Walk a b) (w : Site 2),
        w ∈ t.support → w = b ∨ ∃ e ∈ t.edges, w ∈ e := by
      intro a b t
      induction t with
      | nil => intro w hw; exact Or.inl (by simpa using hw)
      | @cons p' q' s' hpq rest ihr =>
        intro w hw
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hrest
        · exact Or.inr ⟨s(w, q'), by simp, Sym2.mem_mk_left _ _⟩
        · rcases ihr w hrest with rfl | ⟨e, he, hwe⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨e, by simp [he], hwe⟩
    intro v hv
    rcases hsupp_edge Pin v hv with rfl | ⟨e, he, hve⟩
    · exact mem_box2_of_coords (by omega) (by omega) (by omega) (by omega)
    · have hbe := hPin_boxEdges e he
      induction e using Sym2.inductionOn with
      | _ x y =>
        rw [mem_boxEdgesFinset_mk] at hbe
        rw [Sym2.mem_iff] at hve
        rcases hve with rfl | rfl
        · exact hbe.1
        · exact hbe.2
  have hC_box : ∀ v ∈ C.support, v ∈ box 2 (R - 1) := by
    intro v hv
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hv
    rcases hv with hγv | hPv
    · exact hγ_box v hγv
    · exact box_mono_le (by omega) (hPin_supp v (List.mem_of_mem_tail hPv))
  have hmid_edge : s((![0, 0] : Site 2), (![1, 0] : Site 2)) ∈ boxEdgesFinset m := by
    rw [mem_boxEdgesFinset_mk]
    exact ⟨mem_box2_of_coords (by omega) (by omega) (by omega) (by omega),
      mem_box2_of_coords (by omega) (by omega) (by omega) (by omega)⟩
  have hcnt_mid : edgeCountZ2 C.edges s(![0, 0], ![1, 0]) = 1 := by
    have hnot_γ : s(![0, 0], ![1, 0]) ∉ γL.edges :=
      boxEdges_not_mem_of_open_and_closed hcl γ hmid_edge
    have hnot_1 : s(![0, 0], ![1, 0]) ∉ P1.edges := by
      simp only [P1, mem_vertWalk_edges_iff]; rintro ⟨t, _, _, heq⟩
      rw [Sym2.eq_iff] at heq; rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        (have := congrFun h1 0; simp at *; omega)
    have hnot_3 : s(![0, 0], ![1, 0]) ∉ P3.edges := by
      simp only [P3, mem_vertWalk_edges_iff]; rintro ⟨t, _, _, heq⟩
      rw [Sym2.eq_iff] at heq; rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        (have := congrFun h1 0; simp at *; omega)
    have hmem_2 : s(![0, 0], ![1, 0]) ∈ P2.edges := by
      simp only [P2, mem_horizWalk_edges_iff]
      exact ⟨0, by omega, by omega, rfl⟩
    have hcnt_2 : edgeCountZ2 P2.edges s(![0, 0], ![1, 0]) = 1 :=
      edgeCountZ2_eq_one_of_nodup_mem (horizWalk_edges_nodup _ _ _) hmem_2
    simp only [C, Pin, SimpleGraph.Walk.edges_append, edgeCountZ2_append,
      edgeCountZ2_eq_zero_of_notMem hnot_γ, edgeCountZ2_eq_zero_of_notMem hnot_1,
      edgeCountZ2_eq_zero_of_notMem hnot_3, hcnt_2, zero_add, add_zero]
  have hsum_mid : windWalk C ![0, 0] + windWalk C ![0, -1] = 1 := by
    have hadj : (hypercubicLattice 2).Adj (![0, -1] : Site 2) ![0, 0] := by
      rw [hypercubicLattice_adj, Fin.sum_univ_two]; simp
    have hsh : sharedPrimalEdge (![0, -1] : Site 2) ![0, 0] = s(![0, 0], ![1, 0]) := by
      have h0 : (![0, 0] : Site 2) = ![0, (-1 : ℤ) + 1] := by ext i; fin_cases i <;> simp
      rw [h0, sharedPrimalEdge_top]; simp [faceCorner01, faceCorner11]
    have hwa := windWalk_adj C hadj
    rw [hsh, hcnt_mid, add_comm] at hwa
    exact hwa
  let homD : openSubgraphInduce 2 (fci_faceDualConfig ω) (dualBox m)ᶜ →g
      hypercubicLattice 2 := ⟨Subtype.val, fun h => h.1⟩
  have hdual_ext_avoid : ∀ {u v : ↥(dualBox m)ᶜ}
      (D : (openSubgraphInduce 2 (fci_faceDualConfig ω) (dualBox m)ᶜ).Walk u v),
      ∀ {a b : Site 2}, s(a, b) ∈ (D.map homD).edges → sharedPrimalEdge a b ∉ C.edges := by
    intro u v D a b hab hmem
    rw [SimpleGraph.Walk.edges_map, List.mem_map] at hab
    rcases hab with ⟨e', he', heq⟩
    induction e' using Sym2.inductionOn with
    | _ x y =>
      have hadj := D.adj_of_mem_edges he'
      rw [openSubgraphInduce_adj, ← fci_faceOpenDual_eq_openSubgraph, fci_faceOpenDual_adj] at hadj
      change s(x.1, y.1) = s(a, b) at heq
      have hsh_ab : sharedPrimalEdge a b = sharedPrimalEdge x.1 y.1 := by
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact (sharedPrimalEdge_comm_of_adj hadj.1).symm
      rw [hsh_ab, SimpleGraph.Walk.edges_append, List.mem_append] at hmem
      rcases hmem with hγm | hPm
      · have hγm' : sharedPrimalEdge x.1 y.1 ∈ γ.edges := by
          simpa [γL, SimpleGraph.Walk.mapLe] using hγm
        have hopen : ω (sharedPrimalEdge x.1 y.1) = true := by
          generalize hsp : sharedPrimalEdge x.1 y.1 = e at hγm' ⊢
          induction e using Sym2.inductionOn with
          | _ p q => exact (γ.adj_of_mem_edges hγm').2
        exact Bool.noConfusion (hadj.2.symm.trans hopen)
      · exact sharedPrimalEdge_not_mem_boxEdgesFinset hm hadj.1 x.2 y.2 (hPin_boxEdges _ hPm)
  have hnot_C_of_boxEdge : ∀ e : Sym2 (Site 2), e ∈ boxEdgesFinset m →
      e ∉ P1.edges → e ∉ P2.edges → e ∉ P3.edges → e ∉ C.edges := by
    intro e hbe h1 h2 h3 hmem
    rw [SimpleGraph.Walk.edges_append, List.mem_append] at hmem
    rcases hmem with hγm | hPm
    · exact boxEdges_not_mem_of_open_and_closed hcl γ hbe hγm
    · simp only [Pin, SimpleGraph.Walk.edges_append, List.mem_append] at hPm
      rcases hPm with (h | h) | h
      · exact h1 h
      · exact h2 h
      · exact h3 h
  have hwind_top : windWalk C ![0, 0] = 0 :=
    windWalk_zero_of_top_dual_arm hm hR haT1 haT2 C hC_box hnot_C_of_boxEdge hgTop
      (Dtop.map homD) (hdual_ext_avoid Dtop)
  have hwind_bot : windWalk C ![0, -1] = 0 :=
    windWalk_zero_of_bot_dual_arm hm hR haB1 haB2 C hC_box hnot_C_of_boxEdge hgBot
      (Dbot.map homD) (hdual_ext_avoid Dbot)
  rw [hwind_top, hwind_bot, zero_add] at hsum_mid
  exact absurd hsum_mid (by decide)

end DeterministicContradiction

/-! ## C. Four-fold symmetric exterior exit events and Harris–FKG lower bounds -/

section SymmetricExitEvents

/-- Generic first-exit lemma for lattice walks: if a walk inside `A` starts in `K` and ends
outside `K`, and every lattice neighbor of `K` lies in `K'` (`K ⊆ K'`), then some prefix stays
inside `A ∩ K'` and terminates in `K' \ K`. -/
private lemma exists_first_exit_walk {η : ConfigSpace (Sym2 (Site 2))} {A K K' : Set (Site 2)}
    (hKK' : K ⊆ K')
    (hstep : ∀ x y : Site 2, x ∈ K → (hypercubicLattice 2).Adj x y → y ∈ K')
    {a b : A} (w : (openSubgraphInduce 2 η A).Walk a b) (ha : a.1 ∈ K) (hb : b.1 ∉ K) :
    ∃ (y : Site 2) (hyA : y ∈ A) (hyK' : y ∈ K'), y ∉ K ∧
      ConnectedWithin 2 η (A ∩ K') ⟨a.1, a.2, hKK' ha⟩ ⟨y, hyA, hyK'⟩ := by
  induction w with
  | nil => exact absurd ha hb
  | @cons x y z hxy rest ih =>
    rw [openSubgraphInduce_adj] at hxy
    have hyK' : y.1 ∈ K' := hstep x.1 y.1 ha hxy.1
    by_cases hyK : y.1 ∈ K
    · obtain ⟨v, hvA, hvK', hvK, hconn⟩ := ih hyK hb
      have hadj : (openSubgraphInduce 2 η (A ∩ K')).Adj
          ⟨x.1, x.2, hKK' ha⟩ ⟨y.1, y.2, hyK'⟩ := by
        rw [openSubgraphInduce_adj]; exact hxy
      exact ⟨v, hvA, hvK', hvK, hadj.reachable.trans hconn⟩
    · have hadj : (openSubgraphInduce 2 η (A ∩ K')).Adj
          ⟨x.1, x.2, hKK' ha⟩ ⟨y.1, y.2, hyK'⟩ := by
        rw [openSubgraphInduce_adj]; exact hxy
      exact ⟨y.1, y.2, hyK', hyK, hadj.reachable⟩

/-- Generic last-visit lemma for lattice walks: if a walk in `openSubgraph 2 η` starts in `K` and
ends outside `K`, then there exist adjacent vertices `u ∈ K` and `v ∉ K` along the walk such that
the suffix from `u` to `b` uses no edge with both endpoints in `K`, and the suffix from `v` to `b`
never re-enters `K`. -/
private lemma exists_last_visit_walk {η : ConfigSpace (Sym2 (Site 2))} {K : Set (Site 2)}
    {a b : Site 2} (w : (openSubgraph 2 η).Walk a b) (ha : a ∈ K) (hb : b ∉ K) :
    ∃ (u v : Site 2) (hv : v ∉ K), u ∈ K ∧ (openSubgraph 2 η).Adj u v ∧
      ConnectedWithin 2 η Kᶜ ⟨v, hv⟩ ⟨b, hb⟩ := by
  have hlift : ∀ {c d : Site 2} (t : (openSubgraph 2 η).Walk c d),
      (∀ w ∈ t.support, w ∉ K) → (hc : c ∉ K) → (hd : d ∉ K) →
      ConnectedWithin 2 η Kᶜ ⟨c, hc⟩ ⟨d, hd⟩ := by
    intro c d t
    induction t with
    | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
    | @cons c1 c2 c3 hc12 t' iht =>
      intro hall hc1 hc3
      have hc2 : c2 ∉ K := hall c2 (by simp [t'.start_mem_support])
      have hadj : (openSubgraphInduce 2 η Kᶜ).Adj ⟨c1, hc1⟩ ⟨c2, hc2⟩ := by
        rw [openSubgraphInduce_adj]; exact hc12
      exact hadj.reachable.trans (iht (fun w hw => hall w (by simp [hw])) hc2 hc3)
  have hex : ∀ {p q : Site 2} (r : (openSubgraph 2 η).Walk p q),
      (∃ t ∈ r.support, t ∈ K) → (hq : q ∉ K) →
      ∃ (u v : Site 2) (hv : v ∉ K), u ∈ K ∧ (openSubgraph 2 η).Adj u v ∧
        ConnectedWithin 2 η Kᶜ ⟨v, hv⟩ ⟨q, hq⟩ := by
    intro p q r
    induction r with
    | nil =>
      rintro ⟨t, ht, htK⟩ hq
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at ht
      subst ht; exact absurd htK hq
    | @cons p' q' s' hpq r' ihr =>
      intro hmem hs
      by_cases hre' : ∃ t ∈ r'.support, t ∈ K
      · exact ihr hre' hs
      · have hpK : p' ∈ K := by
          rcases hmem with ⟨t, ht, htK⟩
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at ht
          rcases ht with rfl | ht'
          · exact htK
          · exact absurd ⟨t, ht', htK⟩ hre'
        have hqK : q' ∉ K := fun h => hre' ⟨q', r'.start_mem_support, h⟩
        exact ⟨p', q', hqK, hpK, hpq, hlift r' (fun w hw hwK => hre' ⟨w, hw, hwK⟩) hqK hs⟩
  exact hex w ⟨a, w.start_mem_support, ha⟩ hb

/-! ### C1. Four-fold primal exit events around `box 2 m` -/

/-- Counterclockwise 90° rotation `(x, y) ↦ (-y, x)` of `ℤ²` about the origin. -/
def rotOriginSite : Site 2 ≃ Site 2 where
  toFun p := ![-p 1, p 0]
  invFun q := ![q 1, -q 0]
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv q := by ext i; fin_cases i <;> simp

private lemma rotOriginSite_adj (p q : Site 2) :
    (hypercubicLattice 2).Adj (rotOriginSite p) (rotOriginSite q) ↔
      (hypercubicLattice 2).Adj p q := by
  simp only [hypercubicLattice_adj, Fin.sum_univ_two, rotOriginSite, Equiv.coe_fn_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

private lemma rotOriginSite_mem_box (k : ℕ) (p : Site 2) :
    rotOriginSite p ∈ box 2 k ↔ p ∈ box 2 k := by
  constructor
  · intro h i
    fin_cases i
    · simpa [rotOriginSite] using h 1
    · simpa [rotOriginSite] using h 0
  · intro h i
    fin_cases i
    · have := h 1; change (-p 1).natAbs ≤ k; rw [Int.natAbs_neg]; exact this
    · exact h 0

/-- Edge permutation induced by `rotOriginSite`. -/
def rotOriginEdge : Sym2 (Site 2) ≃ Sym2 (Site 2) where
  toFun := Sym2.map rotOriginSite
  invFun := Sym2.map rotOriginSite.symm
  left_inv e := by induction e using Sym2.inductionOn with | _ x y => simp
  right_inv e := by induction e using Sym2.inductionOn with | _ x y => simp

/-- Configuration pullback under `rotOriginSite`. -/
def rotOriginConfig (ω : ConfigSpace (Sym2 (Site 2))) : ConfigSpace (Sym2 (Site 2)) :=
  fun e => ω (rotOriginEdge.symm e)

private lemma rotOriginConfig_measurePreserving :
    MeasurePreserving rotOriginConfig halfMeasure halfMeasure := by
  have heq : rotOriginConfig = Equiv.piCongrLeft (fun _ => Bool) rotOriginEdge := by
    funext ω e; simp [rotOriginConfig, Equiv.piCongrLeft_apply]
  rw [heq]
  refine ⟨(MeasurableEquiv.piCongrLeft (fun _ => Bool) rotOriginEdge).measurable, ?_⟩
  unfold halfMeasure bernoulliProductMeasure
  exact Measure.infinitePi_map_piCongrLeft
    (fun _ : Sym2 (Site 2) => bernoulliMeasure (2⁻¹ : ℝ≥0) half_le_one) rotOriginEdge

private lemma rotOriginEdge_mem_boxEdgesFinset (m : ℕ) (e : Sym2 (Site 2)) :
    rotOriginEdge.symm e ∈ boxEdgesFinset m ↔ e ∈ boxEdgesFinset m := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    change s(rotOriginSite.symm x, rotOriginSite.symm y) ∈ boxEdgesFinset m ↔ _
    rw [mem_boxEdgesFinset_mk, mem_boxEdgesFinset_mk,
      ← rotOriginSite_mem_box m (rotOriginSite.symm x),
      ← rotOriginSite_mem_box m (rotOriginSite.symm y),
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private lemma clearBox_rotOriginConfig (m : ℕ) (ω : ConfigSpace (Sym2 (Site 2))) :
    clearBox m (rotOriginConfig ω) = rotOriginConfig (clearBox m ω) := by
  funext e
  unfold clearBox rotOriginConfig
  by_cases he : e ∈ boxEdgesFinset m
  · have he' : rotOriginEdge.symm e ∈ boxEdgesFinset m :=
      (rotOriginEdge_mem_boxEdgesFinset m e).mpr he
    rw [setPattern_of_mem _ he, setPattern_of_mem _ he']
  · have he' : rotOriginEdge.symm e ∉ boxEdgesFinset m :=
      fun h => he ((rotOriginEdge_mem_boxEdgesFinset m e).mp h)
    rw [setPattern_of_not_mem _ he, setPattern_of_not_mem _ he']

/-- The four sides of `box 2 m` in counterclockwise order:
`0` = left (`x = -m`), `1` = bottom (`y = -m`), `2` = right (`x = m`), `3` = top (`y = m`). -/
def primalSide (m : ℕ) : Fin 4 → Set (Site 2)
  | 0 => {x | x ∈ box 2 m ∧ x 0 = -(m : ℤ)}
  | 1 => {x | x ∈ box 2 m ∧ x 1 = -(m : ℤ)}
  | 2 => {x | x ∈ box 2 m ∧ x 0 = (m : ℤ)}
  | 3 => {x | x ∈ box 2 m ∧ x 1 = (m : ℤ)}

private lemma rotOriginSite_mem_primalSide (m : ℕ) (i : Fin 4) (x : Site 2) :
    rotOriginSite x ∈ primalSide m (i + 1) ↔ x ∈ primalSide m i := by
  fin_cases i
  · change rotOriginSite x ∈ box 2 m ∧ (rotOriginSite x) 1 = -(m : ℤ) ↔
      x ∈ box 2 m ∧ x 0 = -(m : ℤ)
    rw [rotOriginSite_mem_box]; simp [rotOriginSite]
  · change rotOriginSite x ∈ box 2 m ∧ (rotOriginSite x) 0 = (m : ℤ) ↔
      x ∈ box 2 m ∧ x 1 = -(m : ℤ)
    rw [rotOriginSite_mem_box]
    simp only [rotOriginSite, Equiv.coe_fn_mk, Matrix.cons_val_zero]
    constructor <;> rintro ⟨hx, h⟩ <;> exact ⟨hx, by omega⟩
  · change rotOriginSite x ∈ box 2 m ∧ (rotOriginSite x) 1 = (m : ℤ) ↔
      x ∈ box 2 m ∧ x 0 = (m : ℤ)
    rw [rotOriginSite_mem_box]; simp [rotOriginSite]
  · change rotOriginSite x ∈ box 2 m ∧ (rotOriginSite x) 0 = -(m : ℤ) ↔
      x ∈ box 2 m ∧ x 1 = (m : ℤ)
    rw [rotOriginSite_mem_box]
    simp only [rotOriginSite, Equiv.coe_fn_mk, Matrix.cons_val_zero]
    constructor <;> rintro ⟨hx, h⟩ <;> exact ⟨hx, by omega⟩

private lemma primalSide_subset_box (m : ℕ) (i : Fin 4) : primalSide m i ⊆ box 2 m := by
  fin_cases i <;> intro x hx <;> exact hx.1

private lemma primalSide_cover_exit {m : ℕ} {u v : Site 2} (hu : u ∈ box 2 m)
    (hv : v ∉ box 2 m) (hadj : (hypercubicLattice 2).Adj u v) :
    ∃ i : Fin 4, u ∈ primalSide m i := by
  have hu0 : (u 0).natAbs ≤ m := hu 0
  have hu1 : (u 1).natAbs ≤ m := hu 1
  have hstep : (u 0 - v 0).natAbs + (u 1 - v 1).natAbs = 1 := by
    rw [hypercubicLattice_adj, Fin.sum_univ_two] at hadj; exact hadj
  have hv_out : ¬ ((v 0).natAbs ≤ m ∧ (v 1).natAbs ≤ m) := fun ⟨h0, h1⟩ => hv fun i => by
    fin_cases i
    · exact h0
    · exact h1
  by_cases hL : u 0 = -(m : ℤ)
  · exact ⟨0, hu, hL⟩
  · by_cases hB : u 1 = -(m : ℤ)
    · exact ⟨1, hu, hB⟩
    · by_cases hR : u 0 = (m : ℤ)
      · exact ⟨2, hu, hR⟩
      · by_cases hT : u 1 = (m : ℤ)
        · exact ⟨3, hu, hT⟩
        · exfalso; apply hv_out; constructor <;> omega

/-- Finite-horizon exterior primal exit event from side `i` of `box 2 m` to
`box 2 (R + 1) \ box 2 R`, using only open edges outside `boxEdgesFinset m`. -/
def primalSideExit (m R : ℕ) (i : Fin 4) : Set (ConfigSpace (Sym2 (Site 2))) :=
  {ω | ∃ (u : Site 2) (_ : u ∈ primalSide m i) (huB : u ∈ box 2 (R + 1))
      (v : Site 2) (hvB : v ∈ box 2 (R + 1)), v ∉ box 2 R ∧
      ConnectedWithin 2 (clearBox m ω) (box 2 (R + 1)) ⟨u, huB⟩ ⟨v, hvB⟩}

private lemma primalSideExit_dependsOn (m R : ℕ) (i : Fin 4) :
    StatMech.DependsOn (primalSideExit m R i) (boxEdgesFinset (R + 1) : Set (Sym2 (Site 2))) := by
  intro ω₁ ω₂ hagree
  have hgraph : openSubgraphInduce 2 (clearBox m ω₁) (box 2 (R + 1)) =
      openSubgraphInduce 2 (clearBox m ω₂) (box 2 (R + 1)) := by
    ext a b
    rw [openSubgraphInduce_adj, openSubgraphInduce_adj, openSubgraph_adj, openSubgraph_adj]
    have hmem : s(a.1, b.1) ∈ boxEdgesFinset (R + 1) :=
      mem_boxEdgesFinset_mk.mpr ⟨a.2, b.2⟩
    have hcl : clearBox m ω₁ s(a.1, b.1) = clearBox m ω₂ s(a.1, b.1) := by
      unfold clearBox
      by_cases hm : s(a.1, b.1) ∈ boxEdgesFinset m
      · rw [setPattern_of_mem _ hm, setPattern_of_mem _ hm]
      · rw [setPattern_of_not_mem _ hm, setPattern_of_not_mem _ hm]
        exact (hagree s(a.1, b.1) hmem).symm
    rw [hcl]
  simp only [primalSideExit, Set.mem_ofPred_eq, ConnectedWithin, hgraph]

private lemma primalSideExit_isIncreasing (m R : ℕ) (i : Fin 4) :
    IsIncreasing (primalSideExit m R i) := by
  intro ω₁ ω₂ hle ⟨u, hu, huB, v, hvB, hvOut, hconn⟩
  refine ⟨u, hu, huB, v, hvB, hvOut, ?_⟩
  let hom : openSubgraphInduce 2 (clearBox m ω₁) (box 2 (R + 1)) →g
      openSubgraphInduce 2 (clearBox m ω₂) (box 2 (R + 1)) :=
    ⟨id, fun {a b} hab => by
      rw [openSubgraphInduce_adj] at hab ⊢
      refine ⟨hab.1, ?_⟩
      have h1 := clearBox_mono m hle s(a.1, b.1)
      rw [hab.2] at h1
      cases h2 : clearBox m ω₂ s(a.1, b.1) with
      | true => exact h2
      | false =>
        rw [h2] at h1
        have htf : ¬ (true ≤ false) := by decide
        exact absurd h1 htf⟩
  exact hconn.map hom

private lemma primalSideExit_clearBox (m R : ℕ) (i : Fin 4) (ω : ConfigSpace (Sym2 (Site 2))) :
    clearBox m ω ∈ primalSideExit m R i ↔ ω ∈ primalSideExit m R i := by
  simp only [primalSideExit, Set.mem_ofPred_eq, clearBox_idem]

private lemma primalSideExit_preimage_rot (m R : ℕ) (i : Fin 4) :
    rotOriginConfig ⁻¹' primalSideExit m R (i + 1) = primalSideExit m R i := by
  ext ω
  simp only [Set.mem_preimage, primalSideExit, Set.mem_ofPred_eq, clearBox_rotOriginConfig]
  let hiso : openSubgraphInduce 2 (clearBox m ω) (box 2 (R + 1)) ≃g
      openSubgraphInduce 2 (rotOriginConfig (clearBox m ω)) (box 2 (R + 1)) :=
    { toFun := fun x => ⟨rotOriginSite x.1, (rotOriginSite_mem_box (R + 1) x.1).mpr x.2⟩
      invFun := fun y =>
        ⟨rotOriginSite.symm y.1, (rotOriginSite_mem_box (R + 1) _).mp (by simp [y.2])⟩
      left_inv := fun x => Subtype.ext (rotOriginSite.left_inv x.1)
      right_inv := fun y => Subtype.ext (rotOriginSite.right_inv y.1)
      map_rel_iff' := by
        intro x y
        change ((hypercubicLattice 2).Adj (rotOriginSite x.1) (rotOriginSite y.1) ∧
          clearBox m ω s(rotOriginSite.symm (rotOriginSite x.1),
            rotOriginSite.symm (rotOriginSite y.1)) = true) ↔
          ((hypercubicLattice 2).Adj x.1 y.1 ∧ clearBox m ω s(x.1, y.1) = true)
        rw [rotOriginSite_adj, Equiv.symm_apply_apply, Equiv.symm_apply_apply] }
  constructor
  · rintro ⟨u, hu, huB, v, hvB, hvOut, hconn⟩
    refine ⟨rotOriginSite.symm u, (rotOriginSite_mem_primalSide m i _).mp (by simp [hu]),
      (rotOriginSite_mem_box (R + 1) _).mp (by simp [huB]),
      rotOriginSite.symm v, (rotOriginSite_mem_box (R + 1) _).mp (by simp [hvB]),
      fun h => hvOut (by
        have h' := (rotOriginSite_mem_box R (rotOriginSite.symm v)).mpr h
        simpa using h'),
      hconn.map hiso.symm.toHom⟩
  · rintro ⟨u, hu, huB, v, hvB, hvOut, hconn⟩
    refine ⟨rotOriginSite u, (rotOriginSite_mem_primalSide m i u).mpr hu,
      (rotOriginSite_mem_box (R + 1) u).mpr huB,
      rotOriginSite v, (rotOriginSite_mem_box (R + 1) v).mpr hvB,
      fun h => hvOut ((rotOriginSite_mem_box R v).mp h),
      hconn.map hiso.toHom⟩

private lemma primalSideExit_symm_prob (m R : ℕ) (i : Fin 4) :
    halfMeasure.real (primalSideExit m R i) = halfMeasure.real (primalSideExit m R 0) := by
  have hstep : ∀ j : Fin 4,
      halfMeasure.real (primalSideExit m R (j + 1)) = halfMeasure.real (primalSideExit m R j) := by
    intro j
    have hm : MeasurableSet (primalSideExit m R (j + 1)) :=
      measurableSet_of_dependsOn_finset (primalSideExit_dependsOn m R (j + 1))
    rw [← primalSideExit_preimage_rot m R j]
    exact (rotOriginConfig_measurePreserving.measureReal_preimage hm.nullMeasurableSet).symm
  fin_cases i
  · rfl
  · exact hstep 0
  · exact (hstep 1).trans (hstep 0)
  · exact (hstep 2).trans ((hstep 1).trans (hstep 0))

private lemma primalSideExit_antitone {m R₁ R₂ : ℕ} (hmR : m ≤ R₁) (hR : R₁ ≤ R₂) (i : Fin 4) :
    primalSideExit m R₂ i ⊆ primalSideExit m R₁ i := by
  intro ω ⟨u, hu, huB, v, hvB, hvOut, ⟨w⟩⟩
  have hstep : ∀ x y : Site 2, x ∈ box 2 R₁ → (hypercubicLattice 2).Adj x y →
      y ∈ box 2 (R₁ + 1) := by
    intro x y hx hadj k
    have hx0 : (x 0).natAbs ≤ R₁ := hx 0
    have hx1 : (x 1).natAbs ≤ R₁ := hx 1
    rw [hypercubicLattice_adj, Fin.sum_univ_two] at hadj
    fin_cases k
    · change (y 0).natAbs ≤ R₁ + 1; omega
    · change (y 1).natAbs ≤ R₁ + 1; omega
  have huR₁ : u ∈ box 2 R₁ := box_mono_le hmR (primalSide_subset_box m i hu)
  have hvR₁ : v ∉ box 2 R₁ := fun h => hvOut (box_mono_le hR h)
  obtain ⟨y, _, hyB, hyOut, hconn⟩ :=
    exists_first_exit_walk (box_mono_le (Nat.le_succ R₁)) hstep w huR₁ hvR₁
  refine ⟨u, hu, box_mono_le (by omega) (primalSide_subset_box m i hu), y, hyB, hyOut, ?_⟩
  let hom : openSubgraphInduce 2 (clearBox m ω) (box 2 (R₂ + 1) ∩ box 2 (R₁ + 1)) →g
      openSubgraphInduce 2 (clearBox m ω) (box 2 (R₁ + 1)) :=
    ⟨fun x => ⟨x.1, x.2.2⟩, fun h => h⟩
  exact hconn.map hom

private lemma infinite_in_box_subset_iUnion_primalSideExit {m R : ℕ} (hmR : m < R) :
    {ω | ∃ x ∈ box 2 m, (cluster 2 ω x).Infinite} ⊆ ⋃ i : Fin 4, primalSideExit m R i := by
  intro ω ⟨x, hxB, hinf⟩
  have hnot_sub : ¬ (cluster 2 ω x ⊆ box 2 R) := fun hsub =>
    hinf ((box_finite 2 R).subset hsub)
  rw [Set.not_subset] at hnot_sub
  obtain ⟨z, hzcl, hzOut⟩ := hnot_sub
  obtain ⟨w⟩ := mem_cluster.mp hzcl
  have hzNotM : z ∉ box 2 m := fun h => hzOut (box_mono_le (by omega) h)
  obtain ⟨u, v, hvNotM, huB, huv, hconn_ext⟩ := exists_last_visit_walk w hxB hzNotM
  obtain ⟨i, hui⟩ := primalSide_cover_exit huB hvNotM huv.1
  rw [Set.mem_iUnion]
  refine ⟨i, ?_⟩
  have huv_cl : (openSubgraph 2 (clearBox m ω)).Adj u v := by
    refine ⟨huv.1, ?_⟩
    have hnot : s(u, v) ∉ boxEdgesFinset m := fun h => hvNotM (mem_boxEdgesFinset_mk.mp h).2
    rw [clearBox, setPattern_of_not_mem _ hnot]
    exact huv.2
  have hlift_ext : ∀ {a b : ↥(box 2 m)ᶜ},
      ConnectedWithin 2 ω (box 2 m)ᶜ a b →
      ConnectedWithin 2 (clearBox m ω) Set.univ ⟨a.1, trivial⟩ ⟨b.1, trivial⟩ := by
    intro a b hreach
    let hom : openSubgraphInduce 2 ω (box 2 m)ᶜ →g
        openSubgraphInduce 2 (clearBox m ω) Set.univ :=
      ⟨fun t => ⟨t.1, trivial⟩, fun {p q} hpq => by
        rw [openSubgraphInduce_adj] at hpq ⊢
        refine ⟨hpq.1, ?_⟩
        have hnot : s(p.1, q.1) ∉ boxEdgesFinset m := fun h => p.2 (mem_boxEdgesFinset_mk.mp h).1
        rw [clearBox, setPattern_of_not_mem _ hnot]
        exact hpq.2⟩
    exact hreach.map hom
  have huv_univ : (openSubgraphInduce 2 (clearBox m ω) Set.univ).Adj
      ⟨u, trivial⟩ ⟨v, trivial⟩ := by
    rw [openSubgraphInduce_adj]; exact huv_cl
  obtain ⟨w_full⟩ := huv_univ.reachable.trans (hlift_ext hconn_ext)
  have hstep : ∀ a b : Site 2, a ∈ box 2 R → (hypercubicLattice 2).Adj a b →
      b ∈ box 2 (R + 1) := by
    intro a b ha hadj k
    have ha0 : (a 0).natAbs ≤ R := ha 0
    have ha1 : (a 1).natAbs ≤ R := ha 1
    rw [hypercubicLattice_adj, Fin.sum_univ_two] at hadj
    fin_cases k
    · change (b 0).natAbs ≤ R + 1; omega
    · change (b 1).natAbs ≤ R + 1; omega
  obtain ⟨y, _, hyB, hyOut, hconn_y⟩ :=
    exists_first_exit_walk (box_mono_le (Nat.le_succ R)) hstep w_full
      (box_mono_le (by omega) huB) hzOut
  refine ⟨u, hui, box_mono_le (by omega) huB, y, hyB, hyOut, ?_⟩
  let hom : openSubgraphInduce 2 (clearBox m ω) (Set.univ ∩ box 2 (R + 1)) →g
      openSubgraphInduce 2 (clearBox m ω) (box 2 (R + 1)) :=
    ⟨fun t => ⟨t.1, t.2.2⟩, fun h => h⟩
  exact hconn_y.map hom

/-- Infinite-horizon exterior primal arm event from side `i` of `box 2 m`. -/
def primalSideInf (m : ℕ) (i : Fin 4) : Set (ConfigSpace (Sym2 (Site 2))) :=
  ⋂ k : ℕ, primalSideExit m (m + 1 + k) i

private lemma measurableSet_primalSideInf (m : ℕ) (i : Fin 4) :
    MeasurableSet (primalSideInf m i) :=
  MeasurableSet.iInter fun k =>
    measurableSet_of_dependsOn_finset (primalSideExit_dependsOn m (m + 1 + k) i)

private lemma primalSideInf_clearBox (m : ℕ) (i : Fin 4) (ω : ConfigSpace (Sym2 (Site 2))) :
    clearBox m ω ∈ primalSideInf m i ↔ ω ∈ primalSideInf m i := by
  simp only [primalSideInf, Set.mem_iInter, primalSideExit_clearBox]

/-- If `ω ∈ primalSideInf m i`, then some site on `primalSide m i` has an infinite open cluster in
`clearBox m ω`. -/
private lemma exists_infinite_cluster_of_primalSideInf {m : ℕ} {i : Fin 4}
    {ω : ConfigSpace (Sym2 (Site 2))} (h : ω ∈ primalSideInf m i) :
    ∃ u ∈ primalSide m i, (cluster 2 (clearBox m ω) u).Infinite := by
  by_contra hno
  push Not at hno
  have hfin_side : (primalSide m i).Finite := (box_finite 2 m).subset (primalSide_subset_box m i)
  have hfin_union : (⋃ u ∈ primalSide m i, cluster 2 (clearBox m ω) u).Finite :=
    hfin_side.biUnion fun u hu => hno u hu
  let F : Finset (Site 2) := hfin_union.toFinset
  let K : ℕ := F.sup (fun x => max (x 0).natAbs (x 1).natAbs)
  have hK : ∀ x ∈ ⋃ u ∈ primalSide m i, cluster 2 (clearBox m ω) u, x ∈ box 2 K := by
    intro x hx j
    have hxF : x ∈ F := hfin_union.mem_toFinset.mpr hx
    have hle : max (x 0).natAbs (x 1).natAbs ≤ K := Finset.le_sup (f := fun z =>
      max (z 0).natAbs (z 1).natAbs) hxF
    fin_cases j
    · exact (le_max_left _ _).trans hle
    · exact (le_max_right _ _).trans hle
  obtain ⟨u, hu, _, v, _, hvOut, hconn⟩ := Set.mem_iInter.mp h K
  let hom : openSubgraphInduce 2 (clearBox m ω) (box 2 (m + 1 + K + 1)) →g
      openSubgraph 2 (clearBox m ω) := ⟨Subtype.val, fun h => h⟩
  have hv_cl : v ∈ cluster 2 (clearBox m ω) u := mem_cluster.mpr (hconn.map hom)
  have hv_box : v ∈ box 2 K := hK v (Set.mem_biUnion hu hv_cl)
  exact hvOut (box_mono_le (by omega) hv_box)

/-! ### C2. Four-fold dual exit events around `dualBox m` -/

/-- Counterclockwise 90° rotation `(a, b) ↦ (-b - 1, a)` about `(-1/2, -1/2)`, preserving
`dualBox k = [-k, k - 1]²` for every `k : ℕ`. -/
def rotFaceSite : Site 2 ≃ Site 2 where
  toFun p := ![-p 1 - 1, p 0]
  invFun q := ![q 1, -q 0 - 1]
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv q := by ext i; fin_cases i <;> simp

private lemma rotFaceSite_adj (p q : Site 2) :
    (hypercubicLattice 2).Adj (rotFaceSite p) (rotFaceSite q) ↔
      (hypercubicLattice 2).Adj p q := by
  simp only [hypercubicLattice_adj, Fin.sum_univ_two, rotFaceSite, Equiv.coe_fn_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

private lemma rotFaceSite_mem_dualBox (k : ℕ) (p : Site 2) :
    rotFaceSite p ∈ dualBox k ↔ p ∈ dualBox k := by
  simp only [mem_dualBox, rotFaceSite, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

/-- Edge permutation induced by `rotFaceSite`. -/
def rotFaceEdge : Sym2 (Site 2) ≃ Sym2 (Site 2) where
  toFun := Sym2.map rotFaceSite
  invFun := Sym2.map rotFaceSite.symm
  left_inv e := by induction e using Sym2.inductionOn with | _ x y => simp
  right_inv e := by induction e using Sym2.inductionOn with | _ x y => simp

/-- Configuration pullback under `rotFaceSite`. -/
def rotFaceConfig (η : ConfigSpace (Sym2 (Site 2))) : ConfigSpace (Sym2 (Site 2)) :=
  fun e => η (rotFaceEdge.symm e)

private lemma rotFaceConfig_measurePreserving :
    MeasurePreserving rotFaceConfig halfMeasure halfMeasure := by
  have heq : rotFaceConfig = Equiv.piCongrLeft (fun _ => Bool) rotFaceEdge := by
    funext η e; simp [rotFaceConfig, Equiv.piCongrLeft_apply]
  rw [heq]
  refine ⟨(MeasurableEquiv.piCongrLeft (fun _ => Bool) rotFaceEdge).measurable, ?_⟩
  unfold halfMeasure bernoulliProductMeasure
  exact Measure.infinitePi_map_piCongrLeft
    (fun _ : Sym2 (Site 2) => bernoulliMeasure (2⁻¹ : ℝ≥0) half_le_one) rotFaceEdge

/-- The four exterior boundary face layers immediately outside `dualBox m` in counterclockwise
order: `0` = top (`y = m`), `1` = left (`x = -m - 1`), `2` = bottom (`y = -m - 1`),
`3` = right (`x = m`). -/
def dualSide (m : ℕ) : Fin 4 → Set (Site 2)
  | 0 => {f | -(m : ℤ) ≤ f 0 ∧ f 0 ≤ (m : ℤ) - 1 ∧ f 1 = (m : ℤ)}
  | 1 => {f | f 0 = -(m : ℤ) - 1 ∧ -(m : ℤ) ≤ f 1 ∧ f 1 ≤ (m : ℤ) - 1}
  | 2 => {f | -(m : ℤ) ≤ f 0 ∧ f 0 ≤ (m : ℤ) - 1 ∧ f 1 = -(m : ℤ) - 1}
  | 3 => {f | f 0 = (m : ℤ) ∧ -(m : ℤ) ≤ f 1 ∧ f 1 ≤ (m : ℤ) - 1}

private lemma rotFaceSite_mem_dualSide (m : ℕ) (i : Fin 4) (f : Site 2) :
    rotFaceSite f ∈ dualSide m (i + 1) ↔ f ∈ dualSide m i := by
  fin_cases i
  · change (rotFaceSite f) 0 = -(m : ℤ) - 1 ∧ -(m : ℤ) ≤ (rotFaceSite f) 1 ∧
        (rotFaceSite f) 1 ≤ (m : ℤ) - 1 ↔
      -(m : ℤ) ≤ f 0 ∧ f 0 ≤ (m : ℤ) - 1 ∧ f 1 = (m : ℤ)
    simp only [rotFaceSite, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one]; omega
  · change -(m : ℤ) ≤ (rotFaceSite f) 0 ∧ (rotFaceSite f) 0 ≤ (m : ℤ) - 1 ∧
        (rotFaceSite f) 1 = -(m : ℤ) - 1 ↔
      f 0 = -(m : ℤ) - 1 ∧ -(m : ℤ) ≤ f 1 ∧ f 1 ≤ (m : ℤ) - 1
    simp only [rotFaceSite, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one]; omega
  · change (rotFaceSite f) 0 = (m : ℤ) ∧ -(m : ℤ) ≤ (rotFaceSite f) 1 ∧
        (rotFaceSite f) 1 ≤ (m : ℤ) - 1 ↔
      -(m : ℤ) ≤ f 0 ∧ f 0 ≤ (m : ℤ) - 1 ∧ f 1 = -(m : ℤ) - 1
    simp only [rotFaceSite, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one]; omega
  · change -(m : ℤ) ≤ (rotFaceSite f) 0 ∧ (rotFaceSite f) 0 ≤ (m : ℤ) - 1 ∧
        (rotFaceSite f) 1 = (m : ℤ) ↔
      f 0 = (m : ℤ) ∧ -(m : ℤ) ≤ f 1 ∧ f 1 ≤ (m : ℤ) - 1
    simp only [rotFaceSite, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one]; omega

private lemma dualSide_subset_diff {m R : ℕ} (hmR : m < R) (i : Fin 4) :
    dualSide m i ⊆ dualBox (R + 1) \ dualBox m := by
  fin_cases i <;> intro f hf <;>
    (simp only [dualSide, Set.mem_sdiff, mem_dualBox, Set.mem_ofPred_eq] at hf ⊢;
     exact ⟨by omega, by omega⟩)

private lemma dualSide_subset_dualBox {m R : ℕ} (hmR : m < R) (i : Fin 4) :
    dualSide m i ⊆ dualBox R := by
  fin_cases i <;> intro f hf <;>
    (simp only [dualSide, mem_dualBox, Set.mem_ofPred_eq] at hf ⊢; omega)

private lemma dualSide_cover_exit {m : ℕ} {u v : Site 2} (hu : u ∈ dualBox m)
    (hv : v ∉ dualBox m) (hadj : (hypercubicLattice 2).Adj u v) :
    ∃ i : Fin 4, v ∈ dualSide m i := by
  rw [mem_dualBox] at hu hv
  rw [hypercubicLattice_adj, Fin.sum_univ_two] at hadj
  by_cases hT : v 1 = (m : ℤ)
  · exact ⟨0, by simp only [dualSide, Set.mem_ofPred_eq]; omega⟩
  · by_cases hL : v 0 = -(m : ℤ) - 1
    · exact ⟨1, by simp only [dualSide, Set.mem_ofPred_eq]; omega⟩
    · by_cases hB : v 1 = -(m : ℤ) - 1
      · exact ⟨2, by simp only [dualSide, Set.mem_ofPred_eq]; omega⟩
      · by_cases hR : v 0 = (m : ℤ)
        · exact ⟨3, by simp only [dualSide, Set.mem_ofPred_eq]; omega⟩
        · exfalso; apply hv; omega

/-- Finite-horizon exterior exit event from `dualSide m i` to `dualBox (R + 1) \ dualBox R` inside
`dualBox (R + 1) \ dualBox m` (stated directly on a configuration `η`, to be pulled back later by
`fci_faceDualConfig`). -/
def dualSideExit (m R : ℕ) (i : Fin 4) : Set (ConfigSpace (Sym2 (Site 2))) :=
  {η | ∃ (f : Site 2) (_ : f ∈ dualSide m i) (hfA : f ∈ dualBox (R + 1) \ dualBox m)
      (g : Site 2) (hgA : g ∈ dualBox (R + 1) \ dualBox m), g ∉ dualBox R ∧
      ConnectedWithin 2 η (dualBox (R + 1) \ dualBox m) ⟨f, hfA⟩ ⟨g, hgA⟩}

private lemma dualSideExit_dependsOn (m R : ℕ) (i : Fin 4) :
    StatMech.DependsOn (dualSideExit m R i) (boxEdgesFinset (R + 1) : Set (Sym2 (Site 2))) := by
  intro η₁ η₂ hagree
  have hgraph : openSubgraphInduce 2 η₁ (dualBox (R + 1) \ dualBox m) =
      openSubgraphInduce 2 η₂ (dualBox (R + 1) \ dualBox m) := by
    ext a b
    rw [openSubgraphInduce_adj, openSubgraphInduce_adj, openSubgraph_adj, openSubgraph_adj]
    have hmem : s(a.1, b.1) ∈ boxEdgesFinset (R + 1) :=
      mem_boxEdgesFinset_mk.mpr ⟨dualBox_subset_box (R + 1) a.2.1,
        dualBox_subset_box (R + 1) b.2.1⟩
    rw [hagree s(a.1, b.1) hmem]
  simp only [dualSideExit, Set.mem_ofPred_eq, ConnectedWithin, hgraph]

private lemma dualSideExit_isIncreasing (m R : ℕ) (i : Fin 4) :
    IsIncreasing (dualSideExit m R i) := by
  intro η₁ η₂ hle ⟨f, hf, hfA, g, hgA, hgOut, hconn⟩
  refine ⟨f, hf, hfA, g, hgA, hgOut, ?_⟩
  let hom : openSubgraphInduce 2 η₁ (dualBox (R + 1) \ dualBox m) →g
      openSubgraphInduce 2 η₂ (dualBox (R + 1) \ dualBox m) :=
    ⟨id, fun {a b} hab => by
      rw [openSubgraphInduce_adj] at hab ⊢
      refine ⟨hab.1, ?_⟩
      have h1 := hle s(a.1, b.1)
      rw [hab.2] at h1
      cases h2 : η₂ s(a.1, b.1) with
      | true => exact h2
      | false =>
        rw [h2] at h1
        have htf : ¬ (true ≤ false) := by decide
        exact absurd h1 htf⟩
  exact hconn.map hom

private lemma dualSideExit_preimage_rot (m R : ℕ) (i : Fin 4) :
    rotFaceConfig ⁻¹' dualSideExit m R (i + 1) = dualSideExit m R i := by
  ext η
  simp only [Set.mem_preimage, dualSideExit, Set.mem_ofPred_eq]
  have hmem : ∀ f : Site 2, rotFaceSite f ∈ dualBox (R + 1) \ dualBox m ↔
      f ∈ dualBox (R + 1) \ dualBox m := fun f => by
    simp only [Set.mem_sdiff, rotFaceSite_mem_dualBox]
  let hiso : openSubgraphInduce 2 η (dualBox (R + 1) \ dualBox m) ≃g
      openSubgraphInduce 2 (rotFaceConfig η) (dualBox (R + 1) \ dualBox m) :=
    { toFun := fun x => ⟨rotFaceSite x.1, (hmem x.1).mpr x.2⟩
      invFun := fun y => ⟨rotFaceSite.symm y.1, (hmem _).mp (by simp [y.2])⟩
      left_inv := fun x => Subtype.ext (rotFaceSite.left_inv x.1)
      right_inv := fun y => Subtype.ext (rotFaceSite.right_inv y.1)
      map_rel_iff' := by
        intro x y
        change ((hypercubicLattice 2).Adj (rotFaceSite x.1) (rotFaceSite y.1) ∧
          η s(rotFaceSite.symm (rotFaceSite x.1),
            rotFaceSite.symm (rotFaceSite y.1)) = true) ↔
          ((hypercubicLattice 2).Adj x.1 y.1 ∧ η s(x.1, y.1) = true)
        rw [rotFaceSite_adj, Equiv.symm_apply_apply, Equiv.symm_apply_apply] }
  constructor
  · rintro ⟨f, hf, hfA, g, hgA, hgOut, hconn⟩
    refine ⟨rotFaceSite.symm f, (rotFaceSite_mem_dualSide m i _).mp (by simp [hf]),
      (hmem _).mp (by simp [hfA]),
      rotFaceSite.symm g, (hmem _).mp (by simp [hgA]),
      fun h => hgOut (by
        have h' := (rotFaceSite_mem_dualBox R (rotFaceSite.symm g)).mpr h
        simpa using h'),
      hconn.map hiso.symm.toHom⟩
  · rintro ⟨f, hf, hfA, g, hgA, hgOut, hconn⟩
    refine ⟨rotFaceSite f, (rotFaceSite_mem_dualSide m i f).mpr hf,
      (hmem f).mpr hfA,
      rotFaceSite g, (hmem g).mpr hgA,
      fun h => hgOut ((rotFaceSite_mem_dualBox R g).mp h),
      hconn.map hiso.toHom⟩

private lemma dualSideExit_symm_prob (m R : ℕ) (i : Fin 4) :
    halfMeasure.real (dualSideExit m R i) = halfMeasure.real (dualSideExit m R 0) := by
  have hstep : ∀ j : Fin 4,
      halfMeasure.real (dualSideExit m R (j + 1)) = halfMeasure.real (dualSideExit m R j) := by
    intro j
    have hm : MeasurableSet (dualSideExit m R (j + 1)) :=
      measurableSet_of_dependsOn_finset (dualSideExit_dependsOn m R (j + 1))
    rw [← dualSideExit_preimage_rot m R j]
    exact (rotFaceConfig_measurePreserving.measureReal_preimage hm.nullMeasurableSet).symm
  fin_cases i
  · rfl
  · exact hstep 0
  · exact (hstep 1).trans (hstep 0)
  · exact (hstep 2).trans ((hstep 1).trans (hstep 0))

private lemma dualSideExit_antitone {m R₁ R₂ : ℕ} (hmR : m < R₁) (hR : R₁ ≤ R₂) (i : Fin 4) :
    dualSideExit m R₂ i ⊆ dualSideExit m R₁ i := by
  intro η ⟨f, hf, hfA, g, hgA, hgOut, ⟨w⟩⟩
  have hstep : ∀ x y : Site 2, x ∈ dualBox R₁ → (hypercubicLattice 2).Adj x y →
      y ∈ dualBox (R₁ + 1) := by
    intro x y hx hadj
    rw [mem_dualBox] at hx ⊢
    rw [hypercubicLattice_adj, Fin.sum_univ_two] at hadj
    omega
  have hfR₁ : f ∈ dualBox R₁ := dualSide_subset_dualBox hmR i hf
  have hgR₁ : g ∉ dualBox R₁ := fun h => hgOut (dualBox_mono hR h)
  obtain ⟨y, hyA, hyR₁', hyR₁, hconn⟩ :=
    exists_first_exit_walk (dualBox_mono (Nat.le_succ R₁)) hstep w hfR₁ hgR₁
  refine ⟨f, hf, dualSide_subset_diff hmR i hf, y, ⟨hyR₁', hyA.2⟩, hyR₁, ?_⟩
  let hom : openSubgraphInduce 2 η ((dualBox (R₂ + 1) \ dualBox m) ∩ dualBox (R₁ + 1)) →g
      openSubgraphInduce 2 η (dualBox (R₁ + 1) \ dualBox m) :=
    ⟨fun t => ⟨t.1, t.2.2, t.2.1.2⟩, fun h => h⟩
  exact hconn.map hom

private lemma infinite_in_dualBox_subset_iUnion_dualSideExit {m R : ℕ} (hmR : m < R) :
    {η | ∃ f ∈ dualBox m, (cluster 2 η f).Infinite} ⊆ ⋃ i : Fin 4, dualSideExit m R i := by
  intro η ⟨f, hfD, hinf⟩
  have hfin_R : (dualBox R).Finite := (box_finite 2 R).subset (dualBox_subset_box R)
  have hnot_sub : ¬ (cluster 2 η f ⊆ dualBox R) := fun hsub => hinf (hfin_R.subset hsub)
  rw [Set.not_subset] at hnot_sub
  obtain ⟨z, hzcl, hzOut⟩ := hnot_sub
  obtain ⟨w⟩ := mem_cluster.mp hzcl
  have hzNotM : z ∉ dualBox m := fun h => hzOut (dualBox_mono (by omega) h)
  obtain ⟨u, v, hvNotM, huD, huv, ⟨w_ext⟩⟩ := exists_last_visit_walk w hfD hzNotM
  obtain ⟨i, hvi⟩ := dualSide_cover_exit huD hvNotM huv.1
  rw [Set.mem_iUnion]
  refine ⟨i, ?_⟩
  have hstep : ∀ x y : Site 2, x ∈ dualBox R → (hypercubicLattice 2).Adj x y →
      y ∈ dualBox (R + 1) := by
    intro x y hx hadj
    rw [mem_dualBox] at hx ⊢
    rw [hypercubicLattice_adj, Fin.sum_univ_two] at hadj
    omega
  obtain ⟨y, hyNotM, hyR', hyOut, hconn⟩ :=
    exists_first_exit_walk (dualBox_mono (Nat.le_succ R)) hstep w_ext
      (dualSide_subset_dualBox hmR i hvi) hzOut
  refine ⟨v, hvi, dualSide_subset_diff hmR i hvi, y, ⟨hyR', hyNotM⟩, hyOut, ?_⟩
  let hom : openSubgraphInduce 2 η ((dualBox m)ᶜ ∩ dualBox (R + 1)) →g
      openSubgraphInduce 2 η (dualBox (R + 1) \ dualBox m) :=
    ⟨fun t => ⟨t.1, t.2.2, t.2.1⟩, fun h => h⟩
  exact hconn.map hom

/-- Infinite-horizon exterior dual arm event from `dualSide m i`. -/
def dualSideInf (m : ℕ) (i : Fin 4) : Set (ConfigSpace (Sym2 (Site 2))) :=
  ⋂ k : ℕ, dualSideExit m (m + 1 + k) i

private lemma measurableSet_dualSideInf (m : ℕ) (i : Fin 4) :
    MeasurableSet (dualSideInf m i) :=
  MeasurableSet.iInter fun k =>
    measurableSet_of_dependsOn_finset (dualSideExit_dependsOn m (m + 1 + k) i)

private lemma dualSideInf_preimage_clearBox {m : ℕ} (hm : 2 ≤ m) (i : Fin 4)
    (ω : ConfigSpace (Sym2 (Site 2))) :
    clearBox m ω ∈ fci_faceDualConfig ⁻¹' dualSideInf m i ↔
      ω ∈ fci_faceDualConfig ⁻¹' dualSideInf m i := by
  simp only [Set.mem_preimage, dualSideInf, Set.mem_iInter, dualSideExit, Set.mem_ofPred_eq,
    ConnectedWithin]
  refine forall_congr' fun k => ?_
  have hdisj : ∀ f ∈ dualBox (m + 1 + k + 1) \ dualBox m, f ∉ dualBox m := fun _ hf => hf.2
  rw [faceDual_induce_clearBox_eq hm hdisj ω]

/-! ### C3. Harris–FKG square-root probability bound on the monotone limits -/

private lemma fkg_four_limit_ge {E : ℕ → Fin 4 → Set (ConfigSpace (Sym2 (Site 2)))}
    (hdep : ∀ k i, ∃ F : Finset (Sym2 (Site 2)),
      StatMech.DependsOn (E k i) (F : Set (Sym2 (Site 2))))
    (hinc : ∀ k i, IsIncreasing (E k i))
    (hsym : ∀ k i, halfMeasure.real (E k i) = halfMeasure.real (E k 0))
    (hanti : ∀ i, Antitone (fun k => E k i))
    (hcov : ∀ k, 1 - (1 / 10 : ℝ) ^ 4 < halfMeasure.real (⋃ i : Fin 4, E k i)) :
    ∀ i : Fin 4, (9 / 10 : ℝ) ≤ halfMeasure.real (⋂ k : ℕ, E k i) := by
  intro i
  have hge_k : ∀ k : ℕ, (9 / 10 : ℝ) ≤ halfMeasure.real (E k i) := by
    intro k
    classical
    choose F hF using hdep k
    let Fall : Finset (Sym2 (Site 2)) := Finset.univ.biUnion F
    have hdep_all : ∀ j : Fin 4,
        StatMech.DependsOn (E k j) (Fall : Set (Sym2 (Site 2))) := by
      intro j ω₁ ω₂ hagree
      exact hF j ω₁ ω₂ fun e he =>
        hagree e (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, he⟩)
    have hsqrt := fkg_sqrt_trick (E := Sym2 (Site 2)) (ι := Fin 4) (p := (2⁻¹ : ℝ≥0))
      half_le_one Fall (E k) (halfMeasure.real (E k 0)) hdep_all (hinc k) (hsym k)
    change (1 - halfMeasure.real (E k 0)) ^ Fintype.card (Fin 4) ≤
      1 - halfMeasure.real (⋃ j : Fin 4, E k j) at hsqrt
    rw [Fintype.card_fin] at hsqrt
    have hpow_lt : (1 - halfMeasure.real (E k 0)) ^ 4 < (1 / 10 : ℝ) ^ 4 := by
      linarith [hcov k]
    have hnonneg : 0 ≤ 1 - halfMeasure.real (E k 0) := by
      have : halfMeasure.real (E k 0) ≤ 1 := measureReal_le_one
      linarith
    have hlt : 1 - halfMeasure.real (E k 0) < 1 / 10 := by
      by_contra hge
      push Not at hge
      have : (1 / 10 : ℝ) ^ 4 ≤ (1 - halfMeasure.real (E k 0)) ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hge 4
      linarith
    rw [hsym k i]
    linarith
  have hmeas : ∀ k, MeasurableSet (E k i) := fun k => by
    obtain ⟨F, hF⟩ := hdep k i
    exact measurableSet_of_dependsOn_finset hF
  have htend : Tendsto (fun k => halfMeasure (E k i)) atTop (𝓝 (halfMeasure (⋂ k, E k i))) :=
    tendsto_measure_iInter_atTop (fun k => (hmeas k).nullMeasurableSet) (hanti i)
      ⟨0, measure_ne_top _ _⟩
  have htend_real : Tendsto (fun k => halfMeasure.real (E k i)) atTop
      (𝓝 (halfMeasure.real (⋂ k, E k i))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp htend
  exact ge_of_tendsto' htend_real hge_k

end SymmetricExitEvents

/-! ## D. Harris's theorem (`θ_2(1/2) = 0`) and Kesten's theorem (`p_c(ℤ²) = 1/2`) -/

section HarrisAndKesten

/-- **Harris's theorem (1960):** critical Bernoulli bond percolation on `ℤ²` has no infinite open
cluster at `p = 1/2`, i.e. `θ_2(1/2) = 0`. -/
theorem theta_two_half_eq_zero : theta 2 (1 / 2 : ℝ≥0) (by norm_num) = 0 := by
  have hhalf_eq : (1 / 2 : ℝ≥0) = (2⁻¹ : ℝ≥0) := by norm_num
  have hge0 : 0 ≤ theta 2 (1 / 2 : ℝ≥0) (by norm_num) := theta_nonneg 2 _ _
  by_contra hne
  have hpos : 0 < theta 2 (2⁻¹ : ℝ≥0) half_le_one := by
    have : 0 < theta 2 (1 / 2 : ℝ≥0) (by norm_num) := lt_of_le_of_ne hge0 (Ne.symm hne)
    simpa only [hhalf_eq] using this
  have hae_uniq : ∀ᵐ ω ∂halfMeasure, numInfiniteClusters 2 ω = 1 :=
    numInfiniteClusters_eq_one_ae_of_theta_pos (d := 2) (by omega) half_le_one hpos
  let E_ex : Set (ConfigSpace (Sym2 (Site 2))) := {ω | ∃ x : Site 2, (cluster 2 ω x).Infinite}
  have hsub_ex : {ω | numInfiniteClusters 2 ω = 1} ⊆ E_ex := by
    intro ω h1
    have hne_inf : (infiniteClusters 2 ω).Nonempty := by
      rw [← Set.encard_pos]
      change 0 < numInfiniteClusters 2 ω
      rw [h1]
      exact zero_lt_one
    rcases hne_inf with ⟨C, hCinf, x, rfl⟩
    exact ⟨x, hCinf⟩
  have hprob_ex : halfMeasure E_ex = 1 := by
    have h1 : halfMeasure {ω | numInfiniteClusters 2 ω = 1} = 1 := by
      have hm : MeasurableSet {ω | numInfiniteClusters 2 ω = 1} :=
        measurable_numInfiniteClusters (d := 2) (measurableSet_singleton (1 : ℕ∞))
      exact (mem_ae_iff_prob_eq_one hm).mp hae_uniq
    exact le_antisymm prob_le_one (h1 ▸ measure_mono hsub_ex)
  -- Exhaust `E_ex` by both `box 2 m` and `dualBox m`.
  let S_primal : ℕ → Set (ConfigSpace (Sym2 (Site 2))) :=
    fun m => {ω | ∃ x ∈ box 2 m, (cluster 2 ω x).Infinite}
  let S_dual : ℕ → Set (ConfigSpace (Sym2 (Site 2))) :=
    fun m => {ω | ∃ f ∈ dualBox m, (cluster 2 ω f).Infinite}
  have hUnion_p : (⋃ m : ℕ, S_primal m) = E_ex := by
    ext ω; simp only [Set.mem_iUnion, S_primal, E_ex, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, x, _, hinf⟩; exact ⟨x, hinf⟩
    · rintro ⟨x, hinf⟩
      refine ⟨max (x 0).natAbs (x 1).natAbs, x, ?_, hinf⟩
      intro i; fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
  have hUnion_d : (⋃ m : ℕ, S_dual m) = E_ex := by
    ext ω; simp only [Set.mem_iUnion, S_dual, E_ex, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, f, _, hinf⟩; exact ⟨f, hinf⟩
    · rintro ⟨f, hinf⟩
      refine ⟨max (f 0).natAbs (f 1).natAbs + 1, f, ?_, hinf⟩
      rw [mem_dualBox]
      have h0 : (f 0).natAbs ≤ max (f 0).natAbs (f 1).natAbs := le_max_left _ _
      have h1 : (f 1).natAbs ≤ max (f 0).natAbs (f 1).natAbs := le_max_right _ _
      omega
  have hmono_p : Monotone S_primal := fun m₁ m₂ h ω ⟨x, hx, hi⟩ => ⟨x, box_mono_le h hx, hi⟩
  have hmono_d : Monotone S_dual := fun m₁ m₂ h ω ⟨f, hf, hi⟩ => ⟨f, dualBox_mono h hf, hi⟩
  have htend_p : Tendsto (fun m => halfMeasure.real (S_primal m)) atTop (𝓝 1) := by
    have h1 := tendsto_measure_iUnion_atTop (μ := halfMeasure) hmono_p
    rw [hUnion_p, hprob_ex] at h1
    have ht := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h1
    simpa [Measure.real, Function.comp_def] using ht
  have htend_d : Tendsto (fun m => halfMeasure.real (S_dual m)) atTop (𝓝 1) := by
    have h1 := tendsto_measure_iUnion_atTop (μ := halfMeasure) hmono_d
    rw [hUnion_d, hprob_ex] at h1
    have ht := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h1
    simpa [Measure.real, Function.comp_def] using ht
  have hlt1 : (1 - (1 / 10 : ℝ) ^ 4) < 1 := by norm_num
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp (htend_p.eventually (eventually_gt_nhds hlt1))
  obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.mp (htend_d.eventually (eventually_gt_nhds hlt1))
  let m : ℕ := max 2 (max M₁ M₂)
  have hm2 : 2 ≤ m := le_max_left _ _
  have hm_p : 1 - (1 / 10 : ℝ) ^ 4 < halfMeasure.real (S_primal m) :=
    hM₁ m ((le_max_left _ _).trans (le_max_right _ _))
  have hm_d : 1 - (1 / 10 : ℝ) ^ 4 < halfMeasure.real (S_dual m) :=
    hM₂ m ((le_max_right _ _).trans (le_max_right _ _))
  -- Apply the 4-fold Harris–FKG limit bound to primal and dual exterior arm events.
  have hP_ge : ∀ i : Fin 4, (9 / 10 : ℝ) ≤ halfMeasure.real (primalSideInf m i) :=
    fkg_four_limit_ge (E := fun k i => primalSideExit m (m + 1 + k) i)
      (fun k i => ⟨boxEdgesFinset (m + 1 + k + 1), primalSideExit_dependsOn m (m + 1 + k) i⟩)
      (fun k i => primalSideExit_isIncreasing m (m + 1 + k) i)
      (fun k i => primalSideExit_symm_prob m (m + 1 + k) i)
      (fun i k₁ k₂ hk => primalSideExit_antitone (by omega) (by omega) i)
      (fun k => hm_p.trans_le (measureReal_mono
        (infinite_in_box_subset_iUnion_primalSideExit (by omega))))
  have hD_ge : ∀ i : Fin 4, (9 / 10 : ℝ) ≤ halfMeasure.real (dualSideInf m i) :=
    fkg_four_limit_ge (E := fun k i => dualSideExit m (m + 1 + k) i)
      (fun k i => ⟨boxEdgesFinset (m + 1 + k + 1), dualSideExit_dependsOn m (m + 1 + k) i⟩)
      (fun k i => dualSideExit_isIncreasing m (m + 1 + k) i)
      (fun k i => dualSideExit_symm_prob m (m + 1 + k) i)
      (fun i k₁ k₂ hk => dualSideExit_antitone (by omega) (by omega) i)
      (fun k => hm_d.trans_le (measureReal_mono
        (infinite_in_dualBox_subset_iUnion_dualSideExit (by omega))))
  -- Intersect primal left/right arms and face-dual top/bottom arms.
  let A₁ := primalSideInf m 0
  let A₂ := primalSideInf m 2
  let A₃ := fci_faceDualConfig ⁻¹' dualSideInf m 0
  let A₄ := fci_faceDualConfig ⁻¹' dualSideInf m 2
  let A := A₁ ∩ A₂ ∩ A₃ ∩ A₄
  have hm₁ : MeasurableSet A₁ := measurableSet_primalSideInf m 0
  have hm₂ : MeasurableSet A₂ := measurableSet_primalSideInf m 2
  have hm₃ : MeasurableSet A₃ :=
    (measurableSet_dualSideInf m 0).preimage fci_faceDualConfig_measurePreserving.measurable
  have hm₄ : MeasurableSet A₄ :=
    (measurableSet_dualSideInf m 2).preimage fci_faceDualConfig_measurePreserving.measurable
  have hmA : MeasurableSet A := ((hm₁.inter hm₂).inter hm₃).inter hm₄
  have hA₁ : (9 / 10 : ℝ) ≤ halfMeasure.real A₁ := hP_ge 0
  have hA₂ : (9 / 10 : ℝ) ≤ halfMeasure.real A₂ := hP_ge 2
  have hA₃ : (9 / 10 : ℝ) ≤ halfMeasure.real A₃ := by
    dsimp only [A₃, halfMeasure]
    rw [fci_faceDualConfig_measurePreserving.measureReal_preimage
      (measurableSet_dualSideInf m 0).nullMeasurableSet]
    exact hD_ge 0
  have hA₄ : (9 / 10 : ℝ) ≤ halfMeasure.real A₄ := by
    dsimp only [A₄, halfMeasure]
    rw [fci_faceDualConfig_measurePreserving.measureReal_preimage
      (measurableSet_dualSideInf m 2).nullMeasurableSet]
    exact hD_ge 2
  have hA_pos : 0 < halfMeasure.real A := by
    have hcompl_eq : Aᶜ = A₁ᶜ ∪ A₂ᶜ ∪ A₃ᶜ ∪ A₄ᶜ := by ext ω; simp [A]
    have h1 := measureReal_union_le (μ := halfMeasure) A₁ᶜ A₂ᶜ
    have h2 := measureReal_union_le (μ := halfMeasure) (A₁ᶜ ∪ A₂ᶜ) A₃ᶜ
    have h3 := measureReal_union_le (μ := halfMeasure) (A₁ᶜ ∪ A₂ᶜ ∪ A₃ᶜ) A₄ᶜ
    have hcompl_le : halfMeasure.real Aᶜ ≤
        halfMeasure.real A₁ᶜ + halfMeasure.real A₂ᶜ +
        halfMeasure.real A₃ᶜ + halfMeasure.real A₄ᶜ := by
      rw [hcompl_eq]; linarith
    rw [measureReal_compl hmA, measureReal_compl hm₁, measureReal_compl hm₂,
      measureReal_compl hm₃, measureReal_compl hm₄, probReal_univ] at hcompl_le
    linarith
  have hA_ne_zero : halfMeasure A ≠ 0 := by
    intro h0; rw [Measure.real, h0, ENNReal.toReal_zero] at hA_pos; linarith
  -- Close `boxEdgesFinset m` via `map_setPattern_absolutelyContinuous`.
  let allClosed : Set (ConfigSpace (Sym2 (Site 2))) :=
    {ω | ∀ e ∈ boxEdgesFinset m, ω e = false}
  have hmClosed : MeasurableSet allClosed := by
    have heq : allClosed = ⋂ e ∈ boxEdgesFinset m, {ω | ω e = false} := by ext ω; simp [allClosed]
    rw [heq]
    exact MeasurableSet.biInter (Finset.countable_toSet _) fun e _ =>
      show MeasurableSet ((fun ω : ConfigSpace (Sym2 (Site 2)) => ω e) ⁻¹' {false}) from
        (measurable_pi_apply e) (measurableSet_singleton false)
  have hpre_clear : clearBox m ⁻¹' (A ∩ allClosed) = A := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_inter_iff, A, A₁, A₂, A₃, A₄,
      primalSideInf_clearBox, dualSideInf_preimage_clearBox hm2]
    constructor
    · exact fun h => h.1
    · intro hA
      refine ⟨hA, fun e he => ?_⟩
      exact setPattern_of_mem (fun _ => false) he ω
  have hAC_ne_zero : halfMeasure (A ∩ allClosed) ≠ 0 := by
    intro h0
    have hac := map_setPattern_absolutelyContinuous (d := 2) (p := (2⁻¹ : ℝ≥0))
      (by norm_num) (by norm_num) (boxEdgesFinset m) (fun _ => false)
    have hmap0 : (halfMeasure.map (setPattern (boxEdgesFinset m) (fun _ => false)))
        (A ∩ allClosed) = 0 := hac h0
    rw [Measure.map_apply (measurable_setPattern _ _) (hmA.inter hmClosed)] at hmap0
    change halfMeasure (clearBox m ⁻¹' (A ∩ allClosed)) = 0 at hmap0
    rw [hpre_clear] at hmap0
    exact hA_ne_zero hmap0
  -- Intersect with the full-measure uniqueness event `numInfiniteClusters 2 ω = 1`.
  let U : Set (ConfigSpace (Sym2 (Site 2))) := {ω | numInfiniteClusters 2 ω = 1}
  have hU_compl0 : halfMeasure Uᶜ = 0 := ae_iff.mp hae_uniq
  have hACU_ne_zero : halfMeasure ((A ∩ allClosed) ∩ U) ≠ 0 := by
    intro h0
    have hsub : A ∩ allClosed ⊆ ((A ∩ allClosed) ∩ U) ∪ Uᶜ := fun ω h => by
      by_cases hU : ω ∈ U
      · exact Or.inl ⟨h, hU⟩
      · exact Or.inr hU
    have hle := (measure_mono (μ := halfMeasure) hsub).trans (measure_union_le _ _)
    rw [h0, hU_compl0, add_zero] at hle
    exact hAC_ne_zero (le_antisymm hle bot_le)
  have hnonempty : ((A ∩ allClosed) ∩ U).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measure_empty] at hACU_ne_zero
    exact hACU_ne_zero rfl
  obtain ⟨ω, ⟨⟨⟨⟨hL, hR⟩, hDT⟩, hDB⟩, hcl⟩, hU⟩ := hnonempty
  -- Extract infinite clusters on the left and right sides of `box 2 m` in `ω`.
  have hclear_eq : clearBox m ω = ω := clearBox_eq_self_of_allClosed hcl
  obtain ⟨uL, huL, hinfL⟩ := exists_infinite_cluster_of_primalSideInf hL
  obtain ⟨uR, huR, hinfR⟩ := exists_infinite_cluster_of_primalSideInf hR
  rw [hclear_eq] at hinfL hinfR
  -- By uniqueness of the infinite cluster (`numInfiniteClusters 2 ω = 1`), `uL` and `uR` connect.
  have hconnLR : Connected 2 ω uL uR := by
    have hsub : (infiniteClusters 2 ω).Subsingleton :=
      Set.encard_le_one_iff_subsingleton.mp (by change numInfiniteClusters 2 ω ≤ 1; rw [hU])
    have heq := hsub (show cluster 2 ω uL ∈ infiniteClusters 2 ω from ⟨hinfL, uL, rfl⟩)
      (show cluster 2 ω uR ∈ infiniteClusters 2 ω from ⟨hinfR, uR, rfl⟩)
    exact mem_cluster.mp (heq ▸ self_mem_cluster ω uR : uR ∈ cluster 2 ω uL)
  obtain ⟨γ₀⟩ := hconnLR
  set yL : ℤ := uL 1
  set yR : ℤ := uR 1
  have huL_eq : uL = ![-(m : ℤ), yL] := by rw [site2_eta' uL, huL.2]
  have huR_eq : uR = ![(m : ℤ), yR] := by rw [site2_eta' uR, huR.2]
  have hyL_abs : yL.natAbs ≤ m := huL.1 1
  have hyR_abs : yR.natAbs ≤ m := huR.1 1
  let γ : (openSubgraph 2 ω).Walk ![-(m : ℤ), yL] ![(m : ℤ), yR] :=
    γ₀.copy huL_eq huR_eq
  -- Choose `R > m` large enough so `(γ.mapLe _).support ⊆ box 2 (R - 1)`.
  let K : ℕ := (γ.mapLe (openSubgraph_le ω)).support.toFinset.sup
    (fun v => max (v 0).natAbs (v 1).natAbs)
  let R : ℕ := m + 1 + K
  have hγ_box : ∀ v ∈ (γ.mapLe (openSubgraph_le ω)).support, v ∈ box 2 (R - 1) := by
    intro v hv j
    have hle : max (v 0).natAbs (v 1).natAbs ≤ K :=
      Finset.le_sup (f := fun z => max (z 0).natAbs (z 1).natAbs) (List.mem_toFinset.mpr hv)
    fin_cases j
    · exact ((le_max_left _ _).trans hle).trans (by omega)
    · exact ((le_max_right _ _).trans hle).trans (by omega)
  -- Extract top and bottom dual escape walks at scale `R = m + 1 + K`.
  obtain ⟨fT, hfT, hfTA, gT, hgTA, hgT_outR, hconnT⟩ := Set.mem_iInter.mp hDT K
  obtain ⟨fB, hfB, hfBA, gB, hgBA, hgB_outR, hconnB⟩ := Set.mem_iInter.mp hDB K
  set aTop : ℤ := fT 0
  set aBot : ℤ := fB 0
  have hfT_eq : fT = ![aTop, (m : ℤ)] := by rw [site2_eta' fT, hfT.2.2]
  have hfB_eq : fB = ![aBot, -(m : ℤ) - 1] := by rw [site2_eta' fB, hfB.2.2]
  let liftT : openSubgraphInduce 2 (fci_faceDualConfig ω) (dualBox (R + 1) \ dualBox m) →g
      openSubgraphInduce 2 (fci_faceDualConfig ω) (dualBox m)ᶜ :=
    ⟨fun x => ⟨x.1, x.2.2⟩, fun h => h⟩
  obtain ⟨Dtop₀⟩ := hconnT.map liftT
  obtain ⟨Dbot₀⟩ := hconnB.map liftT
  have hT_out : (![aTop, (m : ℤ)] : Site 2) ∉ dualBox m := by rw [← hfT_eq]; exact hfTA.2
  have hB_out : (![aBot, -(m : ℤ) - 1] : Site 2) ∉ dualBox m := by rw [← hfB_eq]; exact hfBA.2
  let Dtop : (openSubgraphInduce 2 (fci_faceDualConfig ω) (dualBox m)ᶜ).Walk
      ⟨![aTop, (m : ℤ)], hT_out⟩ ⟨gT, hgTA.2⟩ :=
    Dtop₀.copy (Subtype.ext hfT_eq) rfl
  let Dbot : (openSubgraphInduce 2 (fci_faceDualConfig ω) (dualBox m)ᶜ).Walk
      ⟨![aBot, -(m : ℤ) - 1], hB_out⟩ ⟨gB, hgBA.2⟩ :=
    Dbot₀.copy (Subtype.ext hfB_eq) rfl
  exact no_primal_bridge_and_dual_arms hm2 hcl (by omega) (by omega) (by omega) (by omega)
    γ (by omega) hγ_box hfT.1 hfT.2.1 hfB.1 hfB.2.1 hgT_outR hgB_outR hT_out hB_out
    hgTA.2 hgBA.2 Dtop Dbot

/-- **Lower half of Kesten's theorem:** `1 / 2 ≤ p_c(ℤ²)`. -/
theorem half_le_pc_two : (1 / 2 : ℝ≥0) ≤ pc 2 := by
  have hbdd : BddAbove (subcriticalSet 2) := ⟨1, fun _ ⟨hp, _⟩ => hp⟩
  exact le_csSup hbdd ⟨by norm_num, theta_two_half_eq_zero⟩

/-- **Kesten's theorem (1980):** the critical probability of Bernoulli bond percolation on the
square lattice `ℤ²` is exactly `1 / 2`. -/
theorem pc_two_eq_half : pc 2 = 1 / 2 :=
  le_antisymm pc_two_le_half half_le_pc_two

end HarrisAndKesten

end TwoDim
end StatMech
