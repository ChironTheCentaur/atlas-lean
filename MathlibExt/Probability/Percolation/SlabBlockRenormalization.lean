/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.OrientedFiniteRange
public import MathlibExt.Probability.Percolation.ConnectionsInsideSet
public import MathlibExt.Probability.Percolation.TranslationInvariance
public import MathlibExt.Probability.Percolation.BurtonKeane.FiniteModification

/-!
# Static finite-box block renormalization in slabs `S(d, K)` (`d ≥ 3`)

This module connects the unconditional 2D finite-range oriented percolation theorem
(`StatMech.Percolation.orientedPercolation_prob_ge_three_fourths`) to concrete finite-box
events inside the thickness-`K` slab `S(d, K) = {x ∈ ℤ^d : 0 ≤ x_{d-1} ≤ K}` for every `d ≥ 3`.

At each tilted-lattice node `v = (m, n) ∈ ℤ × ℤ`, we place a shifted finite core `slabCore v`,
outer core `slabOuterCore v`, and block `slabBlock v ⊆ S(d, K)` along the horizontal `(0, 1)`
plane (leaving the slab coordinate `d - 1` untouched). The static finite-edge event
`slabBlockGood v` asks that inside `slabBlock v`:
1. `slabCore v` connects to both forward child cores `slabCore (m + 1, n ± 1)`; and
2. any two vertices in `slabCore v` that reach the boundary of `slabOuterCore v` inside
   `slabOuterCore v` are connected to each other inside `slabBlock v` (local gluing).

Any infinite oriented cluster of good blocks deterministically splices into an infinite open
cluster inside `S(d, K)` intersecting `slabCore (0, 0)` (zero planar topology required — only a
10-line walk-exit induction). Combining horizontal translation invariance, exact overlap degree
`Δ = (2 * (2H / L) + 1)^2` (`Δ = 81` when `H = 2L`), finite-energy origin lifting, and
finite-cylinder continuity (`exists_lt_cylinder_prob_gt`) yields a concrete, quantitative
finite-box sufficient condition for `p_c(S(d, K)) < p₀`.

## Main results

* `StatMech.Percolation.slabBlock_overlap_card_le`: exact bounded overlap degree
  `Δ = (2 * (2H / L) + 1)^2` (`Δ = 81` for `H = 2L`, independent of `d, K, r, L`).
* `StatMech.Percolation.infinite_core_cluster_of_infinite_orientedCluster`: deterministic path
  splicing from an infinite oriented cluster of good blocks to an infinite open cluster in
  `S(d, K)` meeting `slabCore (0, 0)`.
* `StatMech.Percolation.thetaSlab_pos_of_slabBlockGood_prob`: concrete finite-box criterion
  for `0 < θ_{S(d, K)}(p)` and `p_c(S(d, K)) ≤ p`.
* `StatMech.Percolation.exists_lt_thetaSlab_pos_of_slabBlockGood_prob`: strict critical drop
  `∃ p < p₀, 0 < θ_{S(d, K)}(p)` and `p_c(S(d, K)) < p₀` whenever
  `ℙ_{p₀}(slabBlockGood (0, 0)) > 1 - (1 / 8)^(4 * Δ)`.

## References

* G. R. Grimmett and J. M. Marstrand, *The supercritical phase of percolation is well behaved*,
  Proc. Roy. Soc. London Ser. A 430 (1990), 439–457.
* D. J. Barsky, G. R. Grimmett, and C. M. Newman, *Percolation in half-spaces*, Probab. Theory
  Relat. Fields 90 (1991), 111–148.
* A. Pisztora, *Surface order large deviations for Ising, Potts and percolation models*,
  Probab. Theory Relat. Fields 104 (1996), 427–466.
-/

@[expose] public section

open MeasureTheory Set Finset
open scoped NNReal ENNReal

namespace StatMech
namespace Percolation

open StatMech.Lattice StatMech.ConfigSpace
open MathlibExt.Probability.Percolation.BurtonKeaneWanted

/-! ## A. Horizontal shifts and finite slab boxes (`d ≥ 3`) -/

/-- Horizontal translation vector `(L * v.1, L * v.2, 0, ..., 0)` in `ℤ^d` (`d ≥ 3`),
which preserves the slab coordinate `d - 1`. -/
def slabShift {d : ℕ} (_hd : 3 ≤ d) (L : ℕ) (v : ℤ × ℤ) : Site d :=
  fun i => if i.1 = 0 then (L : ℤ) * v.1 else if i.1 = 1 then (L : ℤ) * v.2 else 0

lemma slabShift_zero {d : ℕ} (hd : 3 ≤ d) (L : ℕ) :
    slabShift hd L (0, 0) = 0 := by
  funext i
  simp [slabShift]

lemma slabShift_coord0 {d : ℕ} (hd : 3 ≤ d) (L : ℕ) (v : ℤ × ℤ) :
    slabShift hd L v ⟨0, by omega⟩ = (L : ℤ) * v.1 := by
  simp [slabShift]

lemma slabShift_coord1 {d : ℕ} (hd : 3 ≤ d) (L : ℕ) (v : ℤ × ℤ) :
    slabShift hd L v ⟨1, by omega⟩ = (L : ℤ) * v.2 := by
  simp [slabShift]

lemma slabShift_last {d : ℕ} (hd : 3 ≤ d) (L : ℕ) (v : ℤ × ℤ) :
    slabShift hd L v ⟨d - 1, by omega⟩ = 0 := by
  have h0 : d - 1 ≠ 0 := by omega
  have h1 : d - 1 ≠ 1 := by omega
  simp [slabShift, h0, h1]

lemma slabShift_add_mem_slabVerts_iff {d K L : ℕ} (hd : 3 ≤ d) (v : ℤ × ℤ) (x : Site d) :
    x + slabShift hd L v ∈ slabVerts d K ↔ x ∈ slabVerts d K := by
  simp only [slabVerts, Set.mem_ofPred_eq, Pi.add_apply, slabShift_last hd L v, add_zero]

/-- The finite slab box `[-R, R]^d ∩ S(d, K)`. -/
noncomputable def slabBoxFinset (d K R : ℕ) : Finset (Site d) :=
  (boxFinset d R).filter fun x =>
    ∀ h : 0 < d, 0 ≤ x ⟨d - 1, by omega⟩ ∧ x ⟨d - 1, by omega⟩ ≤ (K : ℤ)

lemma mem_slabBoxFinset {d K R : ℕ} {x : Site d} :
    x ∈ slabBoxFinset d K R ↔ x ∈ box d R ∧ x ∈ slabVerts d K := by
  simp only [slabBoxFinset, Finset.mem_filter, mem_boxFinset, slabVerts, Set.mem_ofPred_eq]

lemma origin_mem_slabBoxFinset (d K R : ℕ) : origin d ∈ slabBoxFinset d K R := by
  rw [mem_slabBoxFinset]
  refine ⟨fun _ => by simp [origin], fun _ => ⟨le_rfl, by simp [origin]⟩⟩

lemma slabBoxFinset_mono {d K R₁ R₂ : ℕ} (h : R₁ ≤ R₂) :
    slabBoxFinset d K R₁ ⊆ slabBoxFinset d K R₂ := by
  intro x hx
  rw [mem_slabBoxFinset] at hx ⊢
  exact ⟨fun i => (hx.1 i).trans h, hx.2⟩

/-- Core box `[-r, r]^d ∩ S(d, K)` shifted to node `v`. -/
noncomputable def slabCore {d : ℕ} (hd : 3 ≤ d) (K r L : ℕ) (v : ℤ × ℤ) : Finset (Site d) :=
  (slabBoxFinset d K r).image (· + slabShift hd L v)

/-- Outer core `[-2r, 2r]^d ∩ S(d, K)` shifted to node `v`. -/
noncomputable def slabOuterCore {d : ℕ} (hd : 3 ≤ d) (K r L : ℕ) (v : ℤ × ℤ) : Finset (Site d) :=
  (slabBoxFinset d K (2 * r)).image (· + slabShift hd L v)

/-- Full renormalization block `[-H, H]^d ∩ S(d, K)` shifted to node `v`. -/
noncomputable def slabBlock {d : ℕ} (hd : 3 ≤ d) (K L H : ℕ) (v : ℤ × ℤ) : Finset (Site d) :=
  (slabBoxFinset d K H).image (· + slabShift hd L v)

/-- Inner boundary of `slabOuterCore v`: vertices of `slabOuterCore v` having a lattice neighbor
outside `slabOuterCore v`. -/
noncomputable def slabShellBoundary {d : ℕ} (hd : 3 ≤ d) (K r L : ℕ) (v : ℤ × ℤ) :
    Finset (Site d) :=
  (slabOuterCore hd K r L v).filter fun u =>
    ∃ (i : Fin d) (b : Bool), coordShift u i (stepSign b) ∉ slabOuterCore hd K r L v

lemma mem_slabImage_iff {d K R L : ℕ} {hd : 3 ≤ d} {v : ℤ × ℤ} {x : Site d} :
    x ∈ (slabBoxFinset d K R).image (· + slabShift hd L v) ↔
      (x - slabShift hd L v) ∈ box d R ∧ x ∈ slabVerts d K := by
  simp only [Finset.mem_image, mem_slabBoxFinset]
  constructor
  · rintro ⟨y, ⟨hybox, hyslab⟩, rfl⟩
    refine ⟨by simpa using hybox, (slabShift_add_mem_slabVerts_iff hd v y).mpr hyslab⟩
  · rintro ⟨hbox, hslab⟩
    refine ⟨x - slabShift hd L v, ⟨hbox, ?_⟩, sub_add_cancel x _⟩
    have h := (slabShift_add_mem_slabVerts_iff (K := K) (L := L) hd v (x - slabShift hd L v)).mp
    rw [sub_add_cancel] at h
    exact h hslab

lemma slabCore_subset_slabOuterCore {d K r L : ℕ} (hd : 3 ≤ d) (v : ℤ × ℤ) :
    slabCore hd K r L v ⊆ slabOuterCore hd K r L v :=
  Finset.image_subset_image (slabBoxFinset_mono (by omega))

lemma slabOuterCore_subset_slabBlock {d K r L H : ℕ} (hd : 3 ≤ d) (hH : 2 * r ≤ H) (v : ℤ × ℤ) :
    slabOuterCore hd K r L v ⊆ slabBlock hd K L H v :=
  Finset.image_subset_image (slabBoxFinset_mono hH)

lemma slabBlock_subset_slabVerts {d K L H : ℕ} (hd : 3 ≤ d) (v : ℤ × ℤ) :
    (slabBlock hd K L H v : Set (Site d)) ⊆ slabVerts d K := by
  intro x hx
  exact (mem_slabImage_iff.mp (Finset.mem_coe.mp hx)).2

lemma slabOuterCore_subset_slabVerts {d K r L : ℕ} (hd : 3 ≤ d) (v : ℤ × ℤ) :
    (slabOuterCore hd K r L v : Set (Site d)) ⊆ slabVerts d K := by
  intro x hx
  exact (mem_slabImage_iff.mp (Finset.mem_coe.mp hx)).2

lemma slabCore_subset_slabVerts {d K r L : ℕ} (hd : 3 ≤ d) (v : ℤ × ℤ) :
    (slabCore hd K r L v : Set (Site d)) ⊆ slabVerts d K :=
  (Finset.coe_subset.mpr (slabCore_subset_slabOuterCore hd v)).trans
    (slabOuterCore_subset_slabVerts hd v)

lemma slabCore_zero_eq {d K r L : ℕ} (hd : 3 ≤ d) :
    slabCore hd K r L (0, 0) = slabBoxFinset d K r := by
  simp [slabCore, slabShift_zero]

/-- If `3r + 1 ≤ L` and `v ≠ w`, then `slabOuterCore v` and `slabCore w` are disjoint. -/
lemma disjoint_slabOuterCore_slabCore {d K r L : ℕ} (hd : 3 ≤ d) (hL : 3 * r + 1 ≤ L)
    {v w : ℤ × ℤ} (hvw : v ≠ w) :
    Disjoint (slabOuterCore hd K r L v) (slabCore hd K r L w) := by
  rw [Finset.disjoint_left]
  intro x hxv hxw
  have hv := (mem_slabImage_iff.mp hxv).1
  have hw := (mem_slabImage_iff.mp hxw).1
  have h0v : (x ⟨0, by omega⟩ - (L : ℤ) * v.1).natAbs ≤ 2 * r := by
    simpa [slabShift_coord0] using hv ⟨0, by omega⟩
  have h0w : (x ⟨0, by omega⟩ - (L : ℤ) * w.1).natAbs ≤ r := by
    simpa [slabShift_coord0] using hw ⟨0, by omega⟩
  have h1v : (x ⟨1, by omega⟩ - (L : ℤ) * v.2).natAbs ≤ 2 * r := by
    simpa [slabShift_coord1] using hv ⟨1, by omega⟩
  have h1w : (x ⟨1, by omega⟩ - (L : ℤ) * w.2).natAbs ≤ r := by
    simpa [slabShift_coord1] using hw ⟨1, by omega⟩
  have hdiff0 : (L : ℤ) * (v.1 - w.1) =
      (x ⟨0, by omega⟩ - (L : ℤ) * w.1) - (x ⟨0, by omega⟩ - (L : ℤ) * v.1) := by ring
  have hdiff1 : (L : ℤ) * (v.2 - w.2) =
      (x ⟨1, by omega⟩ - (L : ℤ) * w.2) - (x ⟨1, by omega⟩ - (L : ℤ) * v.2) := by ring
  by_cases hfst : v.1 = w.1
  · have hsnd : v.2 ≠ w.2 := fun h => hvw (Prod.ext hfst h)
    have hge1 : 1 ≤ (v.2 - w.2).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hsnd)
    have hmul : L ≤ ((L : ℤ) * (v.2 - w.2)).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_right L hge1
    have htri : ((L : ℤ) * (v.2 - w.2)).natAbs ≤ 3 * r := by
      rw [hdiff1]
      omega
    omega
  · have hge1 : 1 ≤ (v.1 - w.1).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hfst)
    have hmul : L ≤ ((L : ℤ) * (v.1 - w.1)).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_right L hge1
    have htri : ((L : ℤ) * (v.1 - w.1)).natAbs ≤ 3 * r := by
      rw [hdiff0]
      omega
    omega

/-- Distinct nodes have disjoint cores when `3r + 1 ≤ L`. -/
lemma disjoint_slabCore {d K r L : ℕ} (hd : 3 ≤ d) (hL : 3 * r + 1 ≤ L)
    {v w : ℤ × ℤ} (hvw : v ≠ w) :
    Disjoint (slabCore hd K r L v) (slabCore hd K r L w) :=
  (disjoint_slabOuterCore_slabCore hd hL hvw).mono_left (slabCore_subset_slabOuterCore hd v)

/-! ## B. Zero-topology walk-exit lemma -/

private lemma exists_coordShift_of_adj {d : ℕ} {x y : Site d}
    (hadj : (hypercubicLattice d).Adj x y) :
    ∃ (i : Fin d) (b : Bool), y = coordShift x i (stepSign b) := by
  rw [hypercubicLattice_adj] at hadj
  have hne0 : (∑ i : Fin d, (x i - y i).natAbs) ≠ 0 := by omega
  obtain ⟨i, _, hi0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
  have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin d => (x j - y j).natAbs)
    (Finset.mem_univ i)
  rw [hadj] at hsplit
  have hi1 : (x i - y i).natAbs = 1 := by omega
  have hrest0 : ∑ j ∈ Finset.univ.erase i, (x j - y j).natAbs = 0 := by omega
  have hrest : ∀ j, j ≠ i → y j = x j := by
    intro j hji
    have hj := Finset.sum_eq_zero_iff.mp hrest0 j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩)
    omega
  have hcases : y i - x i = 1 ∨ y i - x i = -1 := by omega
  rcases hcases with hpos | hneg
  · refine ⟨i, true, ?_⟩
    funext j
    by_cases hj : j = i
    · subst hj; simp [coordShift, stepSign]; omega
    · simp [coordShift, hj, hrest j hj]
  · refine ⟨i, false, ?_⟩
    funext j
    by_cases hj : j = i
    · subst hj; simp [coordShift, stepSign]; omega
    · simp [coordShift, hj, hrest j hj]

/-- **Walk-exit lemma:** any open walk in `A ⊆ ℤ^d` from a vertex `x ∈ U` to a vertex `y ∉ U`
contains a prefix inside `U` ending at a vertex `u ∈ U` adjacent to a site outside `U`. -/
lemma exists_exit_of_walk {d : ℕ} {A : Set (Site d)} {U : Finset (Site d)}
    {ω : ConfigSpace (Sym2 (Site d))} :
    ∀ {x y : A}, (openSubgraphInduce d ω A).Walk x y →
      x.1 ∈ U → y.1 ∉ U →
      ∃ u ∈ U, (∃ (i : Fin d) (b : Bool), coordShift u i (stepSign b) ∉ U) ∧
        ω ∈ withinConnEvent d (U : Set (Site d)) x.1 u
  | _, _, .nil, hxU, hyU => absurd hxU hyU
  | x, z, .cons (v := y) hxy p, hxU, hzU => by
    by_cases hyU : y.1 ∈ U
    · obtain ⟨u, huU, hexit, hx', hu', hconn⟩ := exists_exit_of_walk p hyU hzU
      refine ⟨u, huU, hexit, Finset.mem_coe.mpr hxU, hu', ?_⟩
      have hadj : (openSubgraphInduce d ω (U : Set (Site d))).Adj
          ⟨x.1, Finset.mem_coe.mpr hxU⟩ ⟨y.1, hx'⟩ := hxy
      exact (SimpleGraph.Adj.reachable hadj).trans hconn
    · rw [openSubgraphInduce_adj] at hxy
      obtain ⟨i, b, hy_eq⟩ := exists_coordShift_of_adj hxy.1
      refine ⟨x.1, hxU, ⟨i, b, by rwa [← hy_eq]⟩,
        Finset.mem_coe.mpr hxU, Finset.mem_coe.mpr hxU, connectedWithin_refl ω _ _⟩

/-! ## C. Static finite-edge block event `slabBlockGood` -/

/-- Forward-up bridge event: `slabCore v` connects to `slabCore (v.1 + 1, v.2 + 1)` inside
`slabBlock v`. -/
def slabBridgeUpEvent {d : ℕ} (hd : 3 ≤ d) (K r L H : ℕ) (v : ℤ × ℤ) :
    Set (ConfigSpace (Sym2 (Site d))) :=
  {ω | ∃ a ∈ slabCore hd K r L v, ∃ b ∈ slabCore hd K r L (v.1 + 1, v.2 + 1),
    ω ∈ withinConnEvent d (slabBlock hd K L H v : Set (Site d)) a b}

/-- Forward-down bridge event: `slabCore v` connects to `slabCore (v.1 + 1, v.2 - 1)` inside
`slabBlock v`. -/
def slabBridgeDownEvent {d : ℕ} (hd : 3 ≤ d) (K r L H : ℕ) (v : ℤ × ℤ) :
    Set (ConfigSpace (Sym2 (Site d))) :=
  {ω | ∃ a ∈ slabCore hd K r L v, ∃ b ∈ slabCore hd K r L (v.1 + 1, v.2 - 1),
    ω ∈ withinConnEvent d (slabBlock hd K L H v : Set (Site d)) a b}

/-- Local shell-gluing event: any two vertices in `slabCore v` that reach `slabShellBoundary v`
inside `slabOuterCore v` are connected to each other inside `slabBlock v`. -/
def slabShellGlueEvent {d : ℕ} (hd : 3 ≤ d) (K r L H : ℕ) (v : ℤ × ℤ) :
    Set (ConfigSpace (Sym2 (Site d))) :=
  {ω | ∀ x ∈ slabCore hd K r L v, ∀ y ∈ slabCore hd K r L v,
    (∃ u ∈ slabShellBoundary hd K r L v,
      ω ∈ withinConnEvent d (slabOuterCore hd K r L v : Set (Site d)) x u) →
    (∃ u' ∈ slabShellBoundary hd K r L v,
      ω ∈ withinConnEvent d (slabOuterCore hd K r L v : Set (Site d)) y u') →
    ω ∈ withinConnEvent d (slabBlock hd K L H v : Set (Site d)) x y}

/-- Static finite-edge renormalization block event at tilted node `v`. -/
def slabBlockGood {d : ℕ} (hd : 3 ≤ d) (K r L H : ℕ) (v : ℤ × ℤ) :
    Set (ConfigSpace (Sym2 (Site d))) :=
  slabBridgeUpEvent hd K r L H v ∩
    slabBridgeDownEvent hd K r L H v ∩
    slabShellGlueEvent hd K r L H v

/-- `slabBlockGood v` depends only on the finite edge set `edgesWithinFinset (slabBlock v)`. -/
theorem slabBlockGood_dependsOn {d K r L H : ℕ} (hd : 3 ≤ d) (hH : 2 * r ≤ H) (v : ℤ × ℤ) :
    DependsOn ((slabBlockGood hd K r L H v).indicator (fun _ => (1 : ℝ)))
      (edgesWithinFinset (slabBlock hd K L H v) : Set (Sym2 (Site d))) := by
  have hsubE : edgesWithinFinset (slabOuterCore hd K r L v) ⊆
      edgesWithinFinset (slabBlock hd K L H v) := by
    intro e he
    rcases mem_edgesWithinFinset.mp he with ⟨x, hx, y, hy, rfl⟩
    exact mem_edgesWithinFinset.mpr
      ⟨x, slabOuterCore_subset_slabBlock hd hH v hx,
       y, slabOuterCore_subset_slabBlock hd hH v hy, rfl⟩
  have hiff : ∀ {ω ω' : ConfigSpace (Sym2 (Site d))},
      (∀ e ∈ (edgesWithinFinset (slabBlock hd K L H v) : Set (Sym2 (Site d))), ω e = ω' e) →
      (ω ∈ slabBlockGood hd K r L H v ↔ ω' ∈ slabBlockGood hd K r L H v) := by
    intro ω ω' hagree
    have hB := fun a b => withinConn_congr (slabBlock hd K L H v) a b hagree
    have hO := fun a b => withinConn_congr (slabOuterCore hd K r L v) a b
      (fun e he => hagree e (Finset.mem_coe.mpr (hsubE (Finset.mem_coe.mp he))))
    simp only [slabBlockGood, slabBridgeUpEvent, slabBridgeDownEvent, slabShellGlueEvent,
      Set.mem_inter_iff, Set.mem_ofPred_eq, hB, hO]
  intro ω ω' hagree
  have h := hiff (fun e he => hagree e he)
  by_cases hm : ω ∈ slabBlockGood hd K r L H v
  · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (h.mp hm)]
  · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (fun hm' => hm (h.mpr hm'))]

/-! ## D. Horizontal translation invariance of `slabBlockGood` -/

private lemma connectedWithin_add_shift {d : ℕ} (c : Site d)
    (A : Finset (Site d)) (ω : ConfigSpace (Sym2 (Site d))) (x y : Site d) :
    shift (Multiplicative.ofAdd (-c)) ω ∈ withinConnEvent d (A : Set (Site d)) x y ↔
      ω ∈ withinConnEvent d ((A.image (· + c) : Finset (Site d)) : Set (Site d))
        (x + c) (y + c) := by
  let g : Multiplicative (Site d) := Multiplicative.ofAdd (-c)
  have hadd_mem : ∀ z : Site d, z + c ∈ (A.image (· + c) : Finset (Site d)) ↔ z ∈ A := by
    intro z
    simp only [Finset.mem_image, add_left_inj, exists_eq_right]
  have hshift_adj : ∀ a b : Site d,
      (openSubgraph d (shift g ω)).Adj a b ↔ (openSubgraph d ω).Adj (a + c) (b + c) := by
    intro a b
    have h1 : (hypercubicLattice d).Adj a b ↔ (hypercubicLattice d).Adj (a + c) (b + c) := by
      simp only [hypercubicLattice_adj, Pi.add_apply]
      have hsub : ∀ i, a i + c i - (b i + c i) = a i - b i := fun i => by ring
      simp_rw [hsub]
    have h2 : shift g ω s(a, b) = ω s(a + c, b + c) := by
      rw [shift_apply]
      congr 1
      change g⁻¹ • s(a, b) = s(a + c, b + c)
      rw [smul_sym2_mk]
      have hinv : g⁻¹ = Multiplicative.ofAdd c := by
        simp [g, ← ofAdd_neg]
      have hsm : ∀ z : Site d, g⁻¹ • z = z + c := by
        intro z; funext i
        rw [hinv, smul_site_apply]
        change c i + z i = z i + c i
        ring
      rw [hsm, hsm]
    simp only [openSubgraph_adj, h1, h2]
  constructor
  · rintro ⟨hx, hy, ⟨p⟩⟩
    refine ⟨Finset.mem_coe.mpr ((hadd_mem x).mpr (Finset.mem_coe.mp hx)),
      Finset.mem_coe.mpr ((hadd_mem y).mpr (Finset.mem_coe.mp hy)), ?_⟩
    let f : openSubgraphInduce d (shift g ω) (A : Set (Site d)) →g
        openSubgraphInduce d ω ((A.image (· + c) : Finset (Site d)) : Set (Site d)) :=
      { toFun := fun u => ⟨u.1 + c, Finset.mem_coe.mpr ((hadd_mem u.1).mpr (Finset.mem_coe.mp u.2))⟩
        map_rel' := fun {u v} huv => by
          rw [openSubgraphInduce_adj] at huv ⊢
          exact (hshift_adj u.1 v.1).mp huv }
    exact ⟨p.map f⟩
  · rintro ⟨hx, hy, ⟨p⟩⟩
    have hxA : x ∈ A := (hadd_mem x).mp (Finset.mem_coe.mp hx)
    have hyA : y ∈ A := (hadd_mem y).mp (Finset.mem_coe.mp hy)
    refine ⟨Finset.mem_coe.mpr hxA, Finset.mem_coe.mpr hyA, ?_⟩
    let f : openSubgraphInduce d ω ((A.image (· + c) : Finset (Site d)) : Set (Site d)) →g
        openSubgraphInduce d (shift g ω) (A : Set (Site d)) :=
      { toFun := fun u => ⟨u.1 - c, Finset.mem_coe.mpr (by
          have hu := Finset.mem_coe.mp u.2
          rw [← hadd_mem (u.1 - c), sub_add_cancel]
          exact hu)⟩
        map_rel' := fun {u v} huv => by
          rw [openSubgraphInduce_adj] at huv ⊢
          exact (hshift_adj (u.1 - c) (v.1 - c)).mpr (by
            simpa only [sub_add_cancel] using huv) }
    have hpath := p.map f
    have hx' : f ⟨x + c, hx⟩ = ⟨x, Finset.mem_coe.mpr hxA⟩ := by ext; simp [f]
    have hy' : f ⟨y + c, hy⟩ = ⟨y, Finset.mem_coe.mpr hyA⟩ := by ext; simp [f]
    rw [hx', hy'] at hpath
    exact ⟨hpath⟩

private lemma slabShift_add {d L : ℕ} (hd : 3 ≤ d) (v w : ℤ × ℤ) :
    slabShift hd L (v.1 + w.1, v.2 + w.2) = slabShift hd L v + slabShift hd L w := by
  funext i
  simp only [slabShift, Pi.add_apply]
  split_ifs <;> ring

private lemma slabShift_sub {d L : ℕ} (hd : 3 ≤ d) (v : ℤ × ℤ) :
    slabShift hd L (v.1 + 1, v.2 - 1) = slabShift hd L (1, -1) + slabShift hd L v := by
  funext i
  simp only [slabShift, Pi.add_apply]
  split_ifs <;> ring

private lemma slabCore_eq_image_zero {d K r L : ℕ} (hd : 3 ≤ d) (v : ℤ × ℤ) :
    slabCore hd K r L v = (slabCore hd K r L (0, 0)).image (· + slabShift hd L v) := by
  rw [slabCore_zero_eq]; rfl

private lemma slabOuterCore_eq_image_zero {d K r L : ℕ} (hd : 3 ≤ d) (v : ℤ × ℤ) :
    slabOuterCore hd K r L v = (slabOuterCore hd K r L (0, 0)).image (· + slabShift hd L v) := by
  simp [slabOuterCore, slabShift_zero]

private lemma slabBlock_eq_image_zero {d K L H : ℕ} (hd : 3 ≤ d) (v : ℤ × ℤ) :
    slabBlock hd K L H v = (slabBlock hd K L H (0, 0)).image (· + slabShift hd L v) := by
  simp [slabBlock, slabShift_zero]

private lemma slabCore_childUp_eq_image {d K r L : ℕ} (hd : 3 ≤ d) (v : ℤ × ℤ) :
    slabCore hd K r L (v.1 + 1, v.2 + 1) =
      (slabCore hd K r L (1, 1)).image (· + slabShift hd L v) := by
  unfold slabCore
  rw [Finset.image_image]
  congr 1
  funext x
  change x + slabShift hd L (v.1 + 1, v.2 + 1) = x + slabShift hd L (1, 1) + slabShift hd L v
  have h : slabShift hd L (v.1 + 1, v.2 + 1) = slabShift hd L (1, 1) + slabShift hd L v := by
    have := slabShift_add (L := L) hd (1, 1) v
    simpa [add_comm] using this
  rw [h, add_assoc]

private lemma slabCore_childDown_eq_image {d K r L : ℕ} (hd : 3 ≤ d) (v : ℤ × ℤ) :
    slabCore hd K r L (v.1 + 1, v.2 - 1) =
      (slabCore hd K r L (1, -1)).image (· + slabShift hd L v) := by
  unfold slabCore
  rw [Finset.image_image]
  congr 1
  funext x
  change x + slabShift hd L (v.1 + 1, v.2 - 1) = x + slabShift hd L (1, -1) + slabShift hd L v
  rw [slabShift_sub, add_assoc]

private lemma slabShellBoundary_eq_image_zero {d K r L : ℕ} (hd : 3 ≤ d) (v : ℤ × ℤ) :
    slabShellBoundary hd K r L v =
      (slabShellBoundary hd K r L (0, 0)).image (· + slabShift hd L v) := by
  let c := slabShift hd L v
  have hO := slabOuterCore_eq_image_zero (K := K) (r := r) (L := L) hd v
  have hcoord : ∀ (u : Site d) (i : Fin d) (s : ℤ),
      coordShift (u + c) i s = coordShift u i s + c := by
    intro u i s; funext j; by_cases hj : j = i <;> simp [coordShift, hj]; ring
  have hmemO : ∀ z : Site d,
      z + c ∈ slabOuterCore hd K r L v ↔ z ∈ slabOuterCore hd K r L (0, 0) := by
    intro z
    rw [hO]
    dsimp only [c]
    simp only [Finset.mem_image, add_left_inj, exists_eq_right]
  ext w
  simp only [slabShellBoundary, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hwO, i, b, hnot⟩
    rw [hO] at hwO
    rcases Finset.mem_image.mp hwO with ⟨u, huO, rfl⟩
    refine ⟨u, ⟨huO, i, b, ?_⟩, rfl⟩
    intro hmem
    apply hnot
    rw [hcoord, hmemO]
    exact hmem
  · rintro ⟨u, ⟨huO, i, b, hnot⟩, rfl⟩
    refine ⟨(hmemO u).mpr huO, i, b, ?_⟩
    rw [hcoord, hmemO]
    exact hnot

/-- Shifting by `-(slabShift hd L v)` pulls back `slabBlockGood (0, 0)` onto `slabBlockGood v`. -/
lemma slabBlockGood_eq_preimage {d K r L H : ℕ} (hd : 3 ≤ d) (v : ℤ × ℤ) :
    slabBlockGood hd K r L H v =
      (shift (Multiplicative.ofAdd (-(slabShift hd L v))) :
        ConfigSpace (Sym2 (Site d)) → _) ⁻¹' slabBlockGood hd K r L H (0, 0) := by
  let c := slabShift hd L v
  let g : Multiplicative (Site d) := Multiplicative.ofAdd (-c)
  ext ω
  simp only [Set.mem_preimage, slabBlockGood, Set.mem_inter_iff,
    slabBridgeUpEvent, slabBridgeDownEvent, slabShellGlueEvent, Set.mem_ofPred_eq]
  have hC0 := slabCore_eq_image_zero (K := K) (r := r) (L := L) hd v
  have hCU := slabCore_childUp_eq_image (K := K) (r := r) (L := L) hd v
  have hCD := slabCore_childDown_eq_image (K := K) (r := r) (L := L) hd v
  have hO := slabOuterCore_eq_image_zero (K := K) (r := r) (L := L) hd v
  have hB := slabBlock_eq_image_zero (K := K) (L := L) (H := H) hd v
  have hSB := slabShellBoundary_eq_image_zero (K := K) (r := r) (L := L) hd v
  have hUp :
      (∃ a ∈ slabCore hd K r L v, ∃ b ∈ slabCore hd K r L (v.1 + 1, v.2 + 1),
        ω ∈ withinConnEvent d (slabBlock hd K L H v : Set (Site d)) a b) ↔
      (∃ a ∈ slabCore hd K r L (0, 0), ∃ b ∈ slabCore hd K r L (1, 1),
        shift g ω ∈ withinConnEvent d (slabBlock hd K L H (0, 0) : Set (Site d)) a b) := by
    rw [hC0, hCU, hB]
    constructor
    · rintro ⟨a, ha, b, hb, hconn⟩
      rcases Finset.mem_image.mp ha with ⟨a₀, ha₀, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨b₀, hb₀, rfl⟩
      exact ⟨a₀, ha₀, b₀, hb₀, (connectedWithin_add_shift c _ ω a₀ b₀).mpr hconn⟩
    · rintro ⟨a₀, ha₀, b₀, hb₀, hconn⟩
      exact ⟨a₀ + c, Finset.mem_image_of_mem _ ha₀, b₀ + c, Finset.mem_image_of_mem _ hb₀,
        (connectedWithin_add_shift c _ ω a₀ b₀).mp hconn⟩
  have hDown :
      (∃ a ∈ slabCore hd K r L v, ∃ b ∈ slabCore hd K r L (v.1 + 1, v.2 - 1),
        ω ∈ withinConnEvent d (slabBlock hd K L H v : Set (Site d)) a b) ↔
      (∃ a ∈ slabCore hd K r L (0, 0), ∃ b ∈ slabCore hd K r L (1, -1),
        shift g ω ∈ withinConnEvent d (slabBlock hd K L H (0, 0) : Set (Site d)) a b) := by
    rw [hC0, hCD, hB]
    constructor
    · rintro ⟨a, ha, b, hb, hconn⟩
      rcases Finset.mem_image.mp ha with ⟨a₀, ha₀, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨b₀, hb₀, rfl⟩
      exact ⟨a₀, ha₀, b₀, hb₀, (connectedWithin_add_shift c _ ω a₀ b₀).mpr hconn⟩
    · rintro ⟨a₀, ha₀, b₀, hb₀, hconn⟩
      exact ⟨a₀ + c, Finset.mem_image_of_mem _ ha₀, b₀ + c, Finset.mem_image_of_mem _ hb₀,
        (connectedWithin_add_shift c _ ω a₀ b₀).mp hconn⟩
  have hGlue :
      (∀ x ∈ slabCore hd K r L v, ∀ y ∈ slabCore hd K r L v,
        (∃ u ∈ slabShellBoundary hd K r L v,
          ω ∈ withinConnEvent d (slabOuterCore hd K r L v : Set (Site d)) x u) →
        (∃ u' ∈ slabShellBoundary hd K r L v,
          ω ∈ withinConnEvent d (slabOuterCore hd K r L v : Set (Site d)) y u') →
        ω ∈ withinConnEvent d (slabBlock hd K L H v : Set (Site d)) x y) ↔
      (∀ x ∈ slabCore hd K r L (0, 0), ∀ y ∈ slabCore hd K r L (0, 0),
        (∃ u ∈ slabShellBoundary hd K r L (0, 0),
          shift g ω ∈ withinConnEvent d (slabOuterCore hd K r L (0, 0) : Set (Site d)) x u) →
        (∃ u' ∈ slabShellBoundary hd K r L (0, 0),
          shift g ω ∈ withinConnEvent d (slabOuterCore hd K r L (0, 0) : Set (Site d)) y u') →
        shift g ω ∈ withinConnEvent d (slabBlock hd K L H (0, 0) : Set (Site d)) x y) := by
    rw [hC0, hO, hB, hSB]
    constructor
    · intro h x hx y hy ⟨u, hu, hxu⟩ ⟨u', hu', hyu'⟩
      have hres := h (x + c) (Finset.mem_image_of_mem _ hx) (y + c) (Finset.mem_image_of_mem _ hy)
        ⟨u + c, Finset.mem_image_of_mem _ hu, (connectedWithin_add_shift c _ ω x u).mp hxu⟩
        ⟨u' + c, Finset.mem_image_of_mem _ hu', (connectedWithin_add_shift c _ ω y u').mp hyu'⟩
      exact (connectedWithin_add_shift c _ ω x y).mpr hres
    · intro h x hx y hy ⟨u, hu, hxu⟩ ⟨u', hu', hyu'⟩
      rcases Finset.mem_image.mp hx with ⟨x₀, hx₀, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨y₀, hy₀, rfl⟩
      rcases Finset.mem_image.mp hu with ⟨u₀, hu₀, rfl⟩
      rcases Finset.mem_image.mp hu' with ⟨u₀', hu₀', rfl⟩
      have hres := h x₀ hx₀ y₀ hy₀
        ⟨u₀, hu₀, (connectedWithin_add_shift c _ ω x₀ u₀).mpr hxu⟩
        ⟨u₀', hu₀', (connectedWithin_add_shift c _ ω y₀ u₀').mpr hyu'⟩
      exact (connectedWithin_add_shift c _ ω x₀ y₀).mp hres
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨hUp.mp h1, hDown.mp h2⟩, hGlue.mp h3⟩,
    fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨hUp.mpr h1, hDown.mpr h2⟩, hGlue.mpr h3⟩⟩

/-- Translation invariance of the failure probability of `slabBlockGood v`. -/
theorem slabBlockGood_compl_prob_eq {d K r L H : ℕ} (hd : 3 ≤ d) (hH : 2 * r ≤ H)
    (p : ℝ≥0) (hp : p ≤ 1) (v : ℤ × ℤ) :
    (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real (slabBlockGood hd K r L H v)ᶜ =
      (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        (slabBlockGood hd K r L H (0, 0))ᶜ := by
  let μ := bernoulliProductMeasure (E := Sym2 (Site d)) p hp
  let g : Multiplicative (Site d) := Multiplicative.ofAdd (-(slabShift hd L v))
  have hti := bernoulli_translationInvariant (E := Sym2 (Site d)) (G := Multiplicative (Site d))
    p hp g
  have hmeas0 : MeasurableSet (slabBlockGood hd K r L H (0, 0)) := by
    rw [eq_cylinder_restrict_image _ _ (slabBlockGood_dependsOn hd hH (0, 0))]
    exact (measurable_pi_iff.mpr fun e => measurable_pi_apply e.1) MeasurableSet.of_discrete
  have hcompl : (slabBlockGood hd K r L H v)ᶜ =
      (shift g) ⁻¹' (slabBlockGood hd K r L H (0, 0))ᶜ := by
    rw [slabBlockGood_eq_preimage hd v, Set.preimage_compl]
  rw [Measure.real, Measure.real, hcompl, ← Measure.map_apply hti.1 hmeas0.compl, hti.2]

/-! ## E. Exact overlap degree bound `Δ = (2 * (2H / L) + 1)^2` -/

/-- Exact upper bound on the number of blocks overlapping any fixed block (`81` when `H = 2L`). -/
def slabOverlapBound (L H : ℕ) : ℕ :=
  (2 * (2 * H / L) + 1) ^ 2

lemma one_le_slabOverlapBound (L H : ℕ) : 1 ≤ slabOverlapBound L H := by
  unfold slabOverlapBound
  have : 1 ≤ 2 * (2 * H / L) + 1 := by omega
  nlinarith

lemma slabOverlapBound_double {L : ℕ} (hL : 1 ≤ L) :
    slabOverlapBound L (2 * L) = 81 := by
  unfold slabOverlapBound
  have hdiv : 2 * (2 * L) / L = 4 := by
    rw [show 2 * (2 * L) = 4 * L by ring, Nat.mul_div_cancel _ (by omega)]
  rw [hdiv]
  norm_num

/-- Exact overlap degree bound for the finite edge supports `edgesWithinFinset (slabBlock v)`. -/
theorem slabBlock_overlap_card_le {d K L H : ℕ} (hd : 3 ≤ d) (hL : 1 ≤ L)
    (S : Finset (ℤ × ℤ)) (v : ℤ × ℤ) :
    (S.filter fun w =>
      ¬ Disjoint (edgesWithinFinset (slabBlock hd K L H v))
          (edgesWithinFinset (slabBlock hd K L H w)) ∨ w = v).card ≤
      slabOverlapBound L H := by
  set qN : ℕ := 2 * H / L with hqN_def
  let q : ℤ := (qN : ℤ)
  let N : Finset (ℤ × ℤ) :=
    (Finset.Icc (v.1 - q) (v.1 + q)) ×ˢ (Finset.Icc (v.2 - q) (v.2 + q))
  have hsub :
      (S.filter fun w =>
        ¬ Disjoint (edgesWithinFinset (slabBlock hd K L H v))
            (edgesWithinFinset (slabBlock hd K L H w)) ∨ w = v) ⊆ N := by
    intro w hw
    have hcond := (Finset.mem_filter.mp hw).2
    rcases hcond with hnot | rfl
    · rw [Finset.not_disjoint_iff] at hnot
      rcases hnot with ⟨e, hev, hew⟩
      rcases mem_edgesWithinFinset.mp hev with ⟨x, hxv, y, hyv, rfl⟩
      rcases mem_edgesWithinFinset.mp hew with ⟨x', hx'w, y', hy'w, heq⟩
      have hx_in_w : x ∈ slabBlock hd K L H w := by
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hxvB := (mem_slabImage_iff.mp hxv).1
      have hxwB := (mem_slabImage_iff.mp hx_in_w).1
      have h0v : (x ⟨0, by omega⟩ - (L : ℤ) * v.1).natAbs ≤ H := by
        simpa [slabShift_coord0] using hxvB ⟨0, by omega⟩
      have h0w : (x ⟨0, by omega⟩ - (L : ℤ) * w.1).natAbs ≤ H := by
        simpa [slabShift_coord0] using hxwB ⟨0, by omega⟩
      have h1v : (x ⟨1, by omega⟩ - (L : ℤ) * v.2).natAbs ≤ H := by
        simpa [slabShift_coord1] using hxvB ⟨1, by omega⟩
      have h1w : (x ⟨1, by omega⟩ - (L : ℤ) * w.2).natAbs ≤ H := by
        simpa [slabShift_coord1] using hxwB ⟨1, by omega⟩
      have hbd0 : (w.1 - v.1).natAbs ≤ qN := by
        have hmul : L * (w.1 - v.1).natAbs ≤ 2 * H := by
          have heq0 : (L : ℤ) * (w.1 - v.1) =
              (x ⟨0, by omega⟩ - (L : ℤ) * v.1) - (x ⟨0, by omega⟩ - (L : ℤ) * w.1) := by ring
          have h1 : ((L : ℤ) * (w.1 - v.1)).natAbs = L * (w.1 - v.1).natAbs := by
            rw [Int.natAbs_mul, Int.natAbs_natCast]
          rw [← h1, heq0]
          omega
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hmul)
      have hbd1 : (w.2 - v.2).natAbs ≤ qN := by
        have hmul : L * (w.2 - v.2).natAbs ≤ 2 * H := by
          have heq1 : (L : ℤ) * (w.2 - v.2) =
              (x ⟨1, by omega⟩ - (L : ℤ) * v.2) - (x ⟨1, by omega⟩ - (L : ℤ) * w.2) := by ring
          have h1 : ((L : ℤ) * (w.2 - v.2)).natAbs = L * (w.2 - v.2).natAbs := by
            rw [Int.natAbs_mul, Int.natAbs_natCast]
          rw [← h1, heq1]
          omega
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hmul)
      simp only [N, Finset.mem_product, Finset.mem_Icc, q]
      omega
    · simp only [N, Finset.mem_product, Finset.mem_Icc, q]
      have hq0 : (0 : ℤ) ≤ (qN : ℤ) := Int.natCast_nonneg qN
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hNcard : N.card = slabOverlapBound L H := by
    simp only [N, Finset.card_product, Int.card_Icc, slabOverlapBound, q]
    have h1 : (v.1 + (qN : ℤ) + 1 - (v.1 - (qN : ℤ))) = ((2 * qN + 1 : ℕ) : ℤ) := by
      push_cast; ring
    have h2 : (v.2 + (qN : ℤ) + 1 - (v.2 - (qN : ℤ))) = ((2 * qN + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rw [h1, h2, Int.toNat_natCast, hqN_def, sq]
  exact (Finset.card_le_card hsub).trans hNcard.le

/-! ## F. Deterministic path splicing from an infinite oriented cluster -/

private lemma withinConnEvent_mono {d : ℕ} {A B : Set (Site d)} (hAB : A ⊆ B)
    {ω : ConfigSpace (Sym2 (Site d))} {x y : Site d}
    (h : ω ∈ withinConnEvent d A x y) : ω ∈ withinConnEvent d B x y := by
  rcases h with ⟨hx, hy, ⟨p⟩⟩
  let f : openSubgraphInduce d ω A →g openSubgraphInduce d ω B :=
    { toFun := fun u => ⟨u.1, hAB u.2⟩
      map_rel' := fun huv => huv }
  exact ⟨hAB hx, hAB hy, ⟨p.map f⟩⟩

private lemma withinConnEvent_symm {d : ℕ} {A : Set (Site d)} {ω : ConfigSpace (Sym2 (Site d))}
    {x y : Site d} (h : ω ∈ withinConnEvent d A x y) : ω ∈ withinConnEvent d A y x := by
  rcases h with ⟨hx, hy, hconn⟩
  exact ⟨hy, hx, hconn.symm⟩

private lemma withinConnEvent_trans {d : ℕ} {A : Set (Site d)} {ω : ConfigSpace (Sym2 (Site d))}
    {x y z : Site d} (h1 : ω ∈ withinConnEvent d A x y) (h2 : ω ∈ withinConnEvent d A y z) :
    ω ∈ withinConnEvent d A x z := by
  rcases h1 with ⟨hx, hy, c1⟩
  rcases h2 with ⟨_, hz, c2⟩
  exact ⟨hx, hz, c1.trans c2⟩

/-- **Deterministic splicing theorem:** if the oriented cluster of `(0, 0)` for the good-block
events `slabBlockGood v` is infinite, then some vertex `a₀ ∈ slabCore (0, 0)` has an infinite
open cluster inside the slab `S(d, K)`. -/
theorem infinite_core_cluster_of_infinite_orientedCluster {d K r L H : ℕ}
    (hd : 3 ≤ d) (hL : 3 * r + 1 ≤ L) (ω : ConfigSpace (Sym2 (Site d)))
    (hinf : (orientedCluster (fun v => ω ∈ slabBlockGood hd K r L H v)).Infinite) :
    ∃ a₀ ∈ slabCore hd K r L (0, 0), (clusterInSet d (slabVerts d K) ω a₀).Infinite := by
  have hne01 : ((0 : ℤ), (0 : ℤ)) ≠ ((0 : ℤ) + 1, (0 : ℤ) + 1) := by decide
  have hne : (orientedCluster (fun v => ω ∈ slabBlockGood hd K r L H v)).Nonempty :=
    hinf.nonempty
  obtain ⟨v₀, hv₀⟩ := hne
  have h0good : ω ∈ slabBlockGood hd K r L H (0, 0) := by
    induction hv₀ with
    | base h => exact h
    | stepUp _ _ ih => exact ih
    | stepDown _ _ ih => exact ih
  obtain ⟨a₀, ha₀C, b₁, hb₁C, ha₀b₁⟩ := h0good.1.1
  have hreach : ∀ v, OrientedReachable (fun u => ω ∈ slabBlockGood hd K r L H u) v →
      ∃ b ∈ slabCore hd K r L v, ω ∈ withinConnEvent d (slabVerts d K) a₀ b := by
    intro v hv
    induction hv with
    | base _ =>
      have ha₀S : a₀ ∈ slabVerts d K :=
        slabCore_subset_slabVerts hd (0, 0) (Finset.mem_coe.mpr ha₀C)
      exact ⟨a₀, ha₀C, ha₀S, ha₀S, connectedWithin_refl ω _ _⟩
    | @stepUp m n hr _ ih =>
      have hmn_good : ω ∈ slabBlockGood hd K r L H (m, n) := by
        cases hr with
        | base h => exact h
        | stepUp _ h => exact h
        | stepDown _ h => exact h
      rcases ih with ⟨b, hbC, ha₀b⟩
      obtain ⟨a, haC, b', hb'C, hab'⟩ := hmn_good.1.1
      have ha_exit : ∃ u ∈ slabShellBoundary hd K r L (m, n),
          ω ∈ withinConnEvent d (slabOuterCore hd K r L (m, n) : Set (Site d)) a u := by
        rcases withinConnEvent_mono (slabBlock_subset_slabVerts hd (m, n)) hab' with ⟨_, _, ⟨p⟩⟩
        have haO := slabCore_subset_slabOuterCore hd (m, n) haC
        have hne_up : (m, n) ≠ (m + 1, n + 1) := by intro h; have := congrArg Prod.fst h; omega
        have hb'notO : b' ∉ slabOuterCore hd K r L (m, n) := fun hmem =>
          Finset.disjoint_left.mp (disjoint_slabOuterCore_slabCore hd hL hne_up) hmem hb'C
        obtain ⟨u, huO, hexit, hconnO⟩ := exists_exit_of_walk p haO hb'notO
        exact ⟨u, Finset.mem_filter.mpr ⟨huO, hexit⟩, hconnO⟩
      have hb_exit : ∃ u ∈ slabShellBoundary hd K r L (m, n),
          ω ∈ withinConnEvent d (slabOuterCore hd K r L (m, n) : Set (Site d)) b u := by
        by_cases hmn0 : (m, n) = (0, 0)
        · rcases Prod.mk.inj hmn0 with ⟨rfl, rfl⟩
          have hbb1 : ω ∈ withinConnEvent d (slabVerts d K) b b₁ :=
            withinConnEvent_trans (withinConnEvent_symm ha₀b)
              (withinConnEvent_mono (slabBlock_subset_slabVerts hd (0, 0)) ha₀b₁)
          rcases hbb1 with ⟨_, _, ⟨p⟩⟩
          have hbO := slabCore_subset_slabOuterCore hd (0, 0) hbC
          have hb₁notO : b₁ ∉ slabOuterCore hd K r L (0, 0) := fun hmem =>
            Finset.disjoint_left.mp (disjoint_slabOuterCore_slabCore hd hL hne01) hmem hb₁C
          obtain ⟨u, huO, hexit, hconnO⟩ := exists_exit_of_walk p hbO hb₁notO
          exact ⟨u, Finset.mem_filter.mpr ⟨huO, hexit⟩, hconnO⟩
        · rcases withinConnEvent_symm ha₀b with ⟨_, _, ⟨p⟩⟩
          have hbO := slabCore_subset_slabOuterCore hd (m, n) hbC
          have ha₀notO : a₀ ∉ slabOuterCore hd K r L (m, n) := fun hmem =>
            Finset.disjoint_left.mp (disjoint_slabOuterCore_slabCore hd hL hmn0) hmem ha₀C
          obtain ⟨u, huO, hexit, hconnO⟩ := exists_exit_of_walk p hbO ha₀notO
          exact ⟨u, Finset.mem_filter.mpr ⟨huO, hexit⟩, hconnO⟩
      have hba : ω ∈ withinConnEvent d (slabVerts d K) b a :=
        withinConnEvent_mono (slabBlock_subset_slabVerts hd (m, n))
          (hmn_good.2 b hbC a haC hb_exit ha_exit)
      exact ⟨b', hb'C, withinConnEvent_trans (withinConnEvent_trans ha₀b hba)
        (withinConnEvent_mono (slabBlock_subset_slabVerts hd (m, n)) hab')⟩
    | @stepDown m n hr _ ih =>
      have hmn_good : ω ∈ slabBlockGood hd K r L H (m, n) := by
        cases hr with
        | base h => exact h
        | stepUp _ h => exact h
        | stepDown _ h => exact h
      rcases ih with ⟨b, hbC, ha₀b⟩
      obtain ⟨a, haC, b', hb'C, hab'⟩ := hmn_good.1.2
      have ha_exit : ∃ u ∈ slabShellBoundary hd K r L (m, n),
          ω ∈ withinConnEvent d (slabOuterCore hd K r L (m, n) : Set (Site d)) a u := by
        rcases withinConnEvent_mono (slabBlock_subset_slabVerts hd (m, n)) hab' with ⟨_, _, ⟨p⟩⟩
        have haO := slabCore_subset_slabOuterCore hd (m, n) haC
        have hne_dn : (m, n) ≠ (m + 1, n - 1) := by intro h; have := congrArg Prod.fst h; omega
        have hb'notO : b' ∉ slabOuterCore hd K r L (m, n) := fun hmem =>
          Finset.disjoint_left.mp (disjoint_slabOuterCore_slabCore hd hL hne_dn) hmem hb'C
        obtain ⟨u, huO, hexit, hconnO⟩ := exists_exit_of_walk p haO hb'notO
        exact ⟨u, Finset.mem_filter.mpr ⟨huO, hexit⟩, hconnO⟩
      have hb_exit : ∃ u ∈ slabShellBoundary hd K r L (m, n),
          ω ∈ withinConnEvent d (slabOuterCore hd K r L (m, n) : Set (Site d)) b u := by
        by_cases hmn0 : (m, n) = (0, 0)
        · rcases Prod.mk.inj hmn0 with ⟨rfl, rfl⟩
          have hbb1 : ω ∈ withinConnEvent d (slabVerts d K) b b₁ :=
            withinConnEvent_trans (withinConnEvent_symm ha₀b)
              (withinConnEvent_mono (slabBlock_subset_slabVerts hd (0, 0)) ha₀b₁)
          rcases hbb1 with ⟨_, _, ⟨p⟩⟩
          have hbO := slabCore_subset_slabOuterCore hd (0, 0) hbC
          have hb₁notO : b₁ ∉ slabOuterCore hd K r L (0, 0) := fun hmem =>
            Finset.disjoint_left.mp (disjoint_slabOuterCore_slabCore hd hL hne01) hmem hb₁C
          obtain ⟨u, huO, hexit, hconnO⟩ := exists_exit_of_walk p hbO hb₁notO
          exact ⟨u, Finset.mem_filter.mpr ⟨huO, hexit⟩, hconnO⟩
        · rcases withinConnEvent_symm ha₀b with ⟨_, _, ⟨p⟩⟩
          have hbO := slabCore_subset_slabOuterCore hd (m, n) hbC
          have ha₀notO : a₀ ∉ slabOuterCore hd K r L (m, n) := fun hmem =>
            Finset.disjoint_left.mp (disjoint_slabOuterCore_slabCore hd hL hmn0) hmem ha₀C
          obtain ⟨u, huO, hexit, hconnO⟩ := exists_exit_of_walk p hbO ha₀notO
          exact ⟨u, Finset.mem_filter.mpr ⟨huO, hexit⟩, hconnO⟩
      have hba : ω ∈ withinConnEvent d (slabVerts d K) b a :=
        withinConnEvent_mono (slabBlock_subset_slabVerts hd (m, n))
          (hmn_good.2 b hbC a haC hb_exit ha_exit)
      exact ⟨b', hb'C, withinConnEvent_trans (withinConnEvent_trans ha₀b hba)
        (withinConnEvent_mono (slabBlock_subset_slabVerts hd (m, n)) hab')⟩
  refine ⟨a₀, ha₀C, ?_⟩
  classical
  let pick : orientedCluster (fun v => ω ∈ slabBlockGood hd K r L H v) → Site d :=
    fun v => (hreach v.1 v.2).choose
  have hpick_core : ∀ v, pick v ∈ slabCore hd K r L v.1 := fun v => (hreach v.1 v.2).choose_spec.1
  have hpick_cl : ∀ v, pick v ∈ clusterInSet d (slabVerts d K) ω a₀ := fun v =>
    (hreach v.1 v.2).choose_spec.2
  have hpick_inj : Function.Injective pick := by
    intro v w hvw
    by_contra hne_vw
    have hdisj := disjoint_slabCore (K := K) (r := r) (L := L) hd hL
      (fun h => hne_vw (Subtype.ext h))
    exact Finset.disjoint_left.mp hdisj (hpick_core v) (hvw ▸ hpick_core w)
  have : Infinite (orientedCluster (fun v => ω ∈ slabBlockGood hd K r L H v)) :=
    Set.infinite_coe_iff.mpr hinf
  have hrange_inf : (Set.range pick).Infinite := Set.infinite_range_of_injective hpick_inj
  refine hrange_inf.mono ?_
  rintro _ ⟨v, rfl⟩
  exact hpick_cl v

/-! ## G. Origin lifting inside `S(d, K)` via finite energy -/

/-- The finite slab box `slabBoxFinset d K r` induces a preconnected subgraph of `ℤ^d`. -/
lemma slabBoxFinset_preconnected (d K r : ℕ) :
    ((hypercubicLattice d).induce (slabBoxFinset d K r : Set (Site d))).Preconnected := by
  classical
  intro x y
  let mix (s : Finset (Fin d)) : Site d := fun i => if i ∈ s then y.1 i else x.1 i
  have hbox (s : Finset (Fin d)) : mix s ∈ (slabBoxFinset d K r : Set (Site d)) := by
    rw [Finset.mem_coe, mem_slabBoxFinset]
    have hx := mem_slabBoxFinset.mp (Finset.mem_coe.mp x.2)
    have hy := mem_slabBoxFinset.mp (Finset.mem_coe.mp y.2)
    refine ⟨fun i => ?_, fun h => ?_⟩
    · by_cases hi : i ∈ s <;> simp only [mix, hi, ite_true, ite_false]
      · exact hy.1 i
      · exact hx.1 i
    · by_cases hi : (⟨d - 1, by omega⟩ : Fin d) ∈ s <;> simp only [mix, hi, ite_true, ite_false]
      · exact hy.2 h
      · exact hx.2 h
  have hreach (s : Finset (Fin d)) :
      ((hypercubicLattice d).induce (slabBoxFinset d K r : Set (Site d))).Reachable
        x ⟨mix s, hbox s⟩ := by
    induction s using Finset.induction_on with
    | empty => simp [mix]
    | insert j s hj ih =>
      have heq : Function.update (mix s) j (y.1 j) = mix (insert j s) := by
        ext i
        by_cases hi : i = j <;> simp [mix, hi, Function.update]
      have hseg (z : ℤ) (hz : min (mix s j) (y.1 j) ≤ z ∧ z ≤ max (mix s j) (y.1 j)) :
          Function.update (mix s) j z ∈ (slabBoxFinset d K r : Set (Site d)) := by
        rw [Finset.mem_coe, mem_slabBoxFinset]
        have hs := mem_slabBoxFinset.mp (Finset.mem_coe.mp (hbox s))
        have hy := mem_slabBoxFinset.mp (Finset.mem_coe.mp y.2)
        refine ⟨fun i => ?_, fun h => ?_⟩
        · by_cases hi : i = j
          · subst i; rw [Function.update_self]; have h1 := hs.1 j; have h2 := hy.1 j; omega
          · rw [Function.update_of_ne hi]; exact hs.1 i
        · by_cases hi : (⟨d - 1, by omega⟩ : Fin d) = j
          · rw [hi, Function.update_self]
            have h1 := hs.2 h; have h2 := hy.2 h
            rw [hi] at h1 h2; omega
          · rw [Function.update_of_ne hi]; exact hs.2 h
      have hr := segment_gen (slabBoxFinset d K r : Set (Site d)) j (mix s) (y.1 j)
        (hbox s) (heq ▸ hbox _) hseg
      exact ih.trans (by simpa only [heq] using hr)
  simpa [mix] using hreach Finset.univ

/-- If `0 < p` and the event that some site in `slabBoxFinset d K r` percolates in `S(d, K)` has
positive probability, then `0 < θ_{S(d, K)}(p)`. -/
theorem thetaSlab_pos_of_box_percolation_pos {d K r : ℕ} {p : ℝ≥0} (hp : p ≤ 1) (hp0 : 0 < p)
    {E : Set (ConfigSpace (Sym2 (Site d)))}
    (hEsub : ∀ ω ∈ E, ∃ a ∈ slabBoxFinset d K r, (clusterInSet d (slabVerts d K) ω a).Infinite)
    (hEpos : 0 < (bernoulliProductMeasure (E := Sym2 (Site d)) p hp) E) :
    0 < thetaSlab d K p hp := by
  let μ := bernoulliProductMeasure (E := Sym2 (Site d)) p hp
  let F : Finset (Sym2 (Site d)) := edgesWithinFinset (slabBoxFinset d K r)
  have hforce : ∀ ω ∈ E, forceOpenFinset F ω ∈ slabPercolationEvent d K := by
    intro ω hω
    obtain ⟨a, haB, hainf⟩ := hEsub ω hω
    -- `origin d` connects to `a` inside `slabBoxFinset d K r` once `F` is forced open
    have h0a : ConnectedWithin d (forceOpenFinset F ω) (slabVerts d K)
        ⟨origin d, (mem_slabBoxFinset.mp (origin_mem_slabBoxFinset d K r)).2⟩
        ⟨a, (mem_slabBoxFinset.mp haB).2⟩ := by
      let f : (hypercubicLattice d).induce (slabBoxFinset d K r : Set (Site d)) →g
          openSubgraphInduce d (forceOpenFinset F ω) (slabVerts d K) :=
        { toFun := fun u => ⟨u.1, (mem_slabBoxFinset.mp (Finset.mem_coe.mp u.2)).2⟩
          map_rel' := fun {u v} huv =>
            ⟨huv, forceOpenFinset_of_mem
              (mem_edgesWithinFinset.mpr ⟨u.1, Finset.mem_coe.mp u.2,
                v.1, Finset.mem_coe.mp v.2, rfl⟩) ω⟩ }
      exact (slabBoxFinset_preconnected d K r
        ⟨origin d, Finset.mem_coe.mpr (origin_mem_slabBoxFinset d K r)⟩
        ⟨a, Finset.mem_coe.mpr haB⟩).map f
    -- Every vertex of `clusterInSet ω a` belongs to `clusterInSet (forceOpenFinset F ω) (origin d)`
    refine hainf.mono ?_
    intro y hy
    rcases hy with ⟨haS, hyS, ⟨q⟩⟩
    let g : openSubgraphInduce d ω (slabVerts d K) →g
        openSubgraphInduce d (forceOpenFinset F ω) (slabVerts d K) :=
      { toFun := id
        map_rel' := fun {u v} huv => by
          simp only [openSubgraphInduce_adj, openSubgraph_adj, id_eq] at huv ⊢
          refine ⟨huv.1, ?_⟩
          unfold forceOpenFinset
          by_cases he : s(u.1, v.1) ∈ F <;> simp [he, huv.2] }
    exact ⟨(mem_slabBoxFinset.mp (origin_mem_slabBoxFinset d K r)).2, hyS,
      h0a.trans ⟨q.map g⟩⟩
  have hmeas_slab : MeasurableSet (slabPercolationEvent d K) :=
    measurableSet_percolationEventInSet d (slabVerts d K)
  have hmeas_force : Measurable (forceOpenFinset (d := d) F) := by
    rw [measurable_pi_iff]
    intro e
    unfold forceOpenFinset
    by_cases he : e ∈ F
    · simp only [he, ite_true]; exact measurable_const
    · simp only [he, ite_false]; exact measurable_pi_apply e
  have hpos_slab : 0 < μ (slabPercolationEvent d K) := by
    by_contra hzero
    push Not at hzero
    have h0 : μ (slabPercolationEvent d K) = 0 := le_antisymm hzero bot_le
    have hac := bernoulli_finiteEnergyMerge (d := d) p hp hp0 F
    have hmap0 : (μ.map (forceOpenFinset F)) (slabPercolationEvent d K) = 0 := hac h0
    rw [Measure.map_apply hmeas_force hmeas_slab] at hmap0
    have hsubE : E ⊆ (forceOpenFinset F) ⁻¹' (slabPercolationEvent d K) := fun ω hω => hforce ω hω
    have hE0 : μ E = 0 := le_antisymm ((measure_mono hsubE).trans hmap0.le) bot_le
    exact hEpos.ne' hE0
  change 0 < μ.real (slabPercolationEvent d K)
  rw [Measure.real]
  exact ENNReal.toReal_pos hpos_slab.ne' (measure_ne_top μ _)

/-! ## H. Concrete finite-box renormalization criteria for slab percolation -/

/-- **Concrete slab percolation theorem from a single finite-box event:**
if `d ≥ 3`, `3r + 1 ≤ L`, `2r ≤ H`, `0 < p ≤ 1`, and the single block event `slabBlockGood (0, 0)`
fails with probability at most `(1 / 8) ^ (4 * slabOverlapBound L H)`, then
`0 < θ_{S(d, K)}(p)` and `p_c(S(d, K)) ≤ p`. -/
theorem thetaSlab_pos_of_slabBlockGood_prob {d K r L H : ℕ}
    (hd : 3 ≤ d) (hL : 3 * r + 1 ≤ L) (hH : 2 * r ≤ H)
    {p : ℝ≥0} (hp : p ≤ 1) (hp0 : 0 < p)
    (hfail : (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        (slabBlockGood hd K r L H (0, 0))ᶜ ≤
      ((1 : ℝ) / 8) ^ (4 * slabOverlapBound L H)) :
    0 < thetaSlab d K p hp ∧ pcSlab d K ≤ p := by
  let μ := bernoulliProductMeasure (E := Sym2 (Site d)) p hp
  have h34 : (3 : ℝ) / 4 ≤
      μ.real {ω | (orientedCluster (fun v => ω ∈ slabBlockGood hd K r L H v)).Infinite} :=
    orientedPercolation_prob_ge_three_fourths p hp
      (fun v => edgesWithinFinset (slabBlock hd K L H v))
      (fun v => slabBlockGood hd K r L H v)
      (slabOverlapBound L H)
      (one_le_slabOverlapBound L H)
      (fun v => slabBlockGood_dependsOn hd hH v)
      (fun S v _ => slabBlock_overlap_card_le hd (by omega) S v)
      (fun v => by rw [slabBlockGood_compl_prob_eq hd hH p hp v]; exact hfail)
  have hEpos :
      0 < μ {ω | (orientedCluster (fun v => ω ∈ slabBlockGood hd K r L H v)).Infinite} := by
    by_contra h0
    push Not at h0
    have heq0 :
        μ {ω | (orientedCluster (fun v => ω ∈ slabBlockGood hd K r L H v)).Infinite} = 0 :=
      le_antisymm h0 bot_le
    rw [Measure.real, heq0, ENNReal.toReal_zero] at h34
    linarith
  have htheta : 0 < thetaSlab d K p hp :=
    thetaSlab_pos_of_box_percolation_pos hp hp0
      (fun ω hω => by
        obtain ⟨a₀, ha₀, hinf⟩ := infinite_core_cluster_of_infinite_orientedCluster hd hL ω hω
        rw [slabCore_zero_eq] at ha₀
        exact ⟨a₀, ha₀, hinf⟩)
      hEpos
  exact ⟨htheta, pcInSet_le_of_thetaInSet_pos hp htheta⟩

private lemma exists_pos_lt_cylinder_prob_gt {E : Type*} [Countable E]
    (A : Set (ConfigSpace E)) (F : Finset E)
    (hdep : DependsOn (A.indicator (fun _ => (1 : ℝ))) (F : Set E))
    (p₀ : ℝ≥0) (hp₀ : p₀ ≤ 1) (hp₀_pos : 0 < p₀) (c : ℝ)
    (hgt : c < (bernoulliProductMeasure (E := E) p₀ hp₀).real A) :
    ∃ (q : ℝ≥0) (hq : q ≤ 1), 0 < q ∧ q < p₀ ∧
      c < (bernoulliProductMeasure (E := E) q hq).real A := by
  classical
  let g : ℝ → ℝ := fun q => prob q (F.restrict '' A)
  have hg_cont : Continuous g := (differentiable_realProb_cylinder A F).continuous
  have hg_p₀ : c < g (p₀ : ℝ) := by
    dsimp only [g]
    rwa [← realProb_cylinder_eq_prob p₀ hp₀ A F hdep]
  have hev : ∀ᶠ q in nhds (p₀ : ℝ), c < g q :=
    hg_cont.continuousAt.eventually (eventually_gt_nhds hg_p₀)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδpos, hδ⟩ := hev
  have hp₀R : (0 : ℝ) < (p₀ : ℝ) := by exact_mod_cast hp₀_pos
  set t : ℝ := max ((p₀ : ℝ) / 2) ((p₀ : ℝ) - δ / 2)
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have ht_lt : t < (p₀ : ℝ) := max_lt (by linarith) (by linarith)
  have ht_dist : dist t (p₀ : ℝ) < δ := by
    rw [Real.dist_eq, abs_lt]
    have hge : (p₀ : ℝ) - δ / 2 ≤ t := le_max_right _ _
    constructor <;> linarith
  let q : ℝ≥0 := ⟨t, ht_pos.le⟩
  have hq_pos : 0 < q := by exact_mod_cast ht_pos
  have hq_lt : q < p₀ := by exact_mod_cast ht_lt
  have hq1 : q ≤ 1 := hq_lt.le.trans hp₀
  refine ⟨q, hq1, hq_pos, hq_lt, ?_⟩
  rw [realProb_cylinder_eq_prob q hq1 A F hdep]
  exact hδ ht_dist

/-- **Strict slab critical-point drop from a single finite-box event:**
if at `p₀ ∈ (0, 1]` the static finite-box event `slabBlockGood (0, 0)` has probability strictly
greater than `1 - (1 / 8) ^ (4 * slabOverlapBound L H)`, then by polynomial continuity of cylinder
events there exists `p < p₀` with `0 < θ_{S(d, K)}(p)` and hence `p_c(S(d, K)) < p₀`. -/
theorem exists_lt_thetaSlab_pos_of_slabBlockGood_prob {d K r L H : ℕ}
    (hd : 3 ≤ d) (hL : 3 * r + 1 ≤ L) (hH : 2 * r ≤ H)
    {p₀ : ℝ≥0} (hp₀ : p₀ ≤ 1) (hp₀_pos : 0 < p₀)
    (hgood : 1 - ((1 : ℝ) / 8) ^ (4 * slabOverlapBound L H) <
      (bernoulliProductMeasure (E := Sym2 (Site d)) p₀ hp₀).real
        (slabBlockGood hd K r L H (0, 0))) :
    (∃ (p : ℝ≥0) (hp : p ≤ 1), p < p₀ ∧ 0 < thetaSlab d K p hp) ∧ pcSlab d K < p₀ := by
  obtain ⟨q, hq1, hq_pos, hq_lt, hqgood⟩ :=
    exists_pos_lt_cylinder_prob_gt
      (slabBlockGood hd K r L H (0, 0))
      (edgesWithinFinset (slabBlock hd K L H (0, 0)))
      (slabBlockGood_dependsOn hd hH (0, 0))
      p₀ hp₀ hp₀_pos (1 - ((1 : ℝ) / 8) ^ (4 * slabOverlapBound L H)) hgood
  have hmeas0 : MeasurableSet (slabBlockGood hd K r L H (0, 0)) := by
    rw [eq_cylinder_restrict_image _ _ (slabBlockGood_dependsOn hd hH (0, 0))]
    exact (measurable_pi_iff.mpr fun e => measurable_pi_apply e.1) MeasurableSet.of_discrete
  have hqfail :
      (bernoulliProductMeasure (E := Sym2 (Site d)) q hq1).real
          (slabBlockGood hd K r L H (0, 0))ᶜ ≤
        ((1 : ℝ) / 8) ^ (4 * slabOverlapBound L H) := by
    have hcompl := prob_compl_eq_one_sub (μ := bernoulliProductMeasure (E := Sym2 (Site d)) q hq1)
      hmeas0
    have hreal : (bernoulliProductMeasure (E := Sym2 (Site d)) q hq1).real
        (slabBlockGood hd K r L H (0, 0))ᶜ =
        1 - (bernoulliProductMeasure (E := Sym2 (Site d)) q hq1).real
          (slabBlockGood hd K r L H (0, 0)) := by
      rw [Measure.real, Measure.real, hcompl,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    rw [hreal]
    linarith
  have ⟨htheta, hpc⟩ := thetaSlab_pos_of_slabBlockGood_prob hd hL hH hq1 hq_pos hqfail
  exact ⟨⟨q, hq1, hq_lt, htheta⟩, lt_of_le_of_lt hpc hq_lt⟩

/-- **Universal-constant specialization (`H = 2L`, `Δ = 81`):**
whenever `d ≥ 3`, `3r + 1 ≤ L`, and the `[-2L, 2L]^d ∩ S(d, K)` block event `slabBlockGood (0, 0)`
occurs at `p₀ > 0` with probability strictly exceeding the universal constant `1 - (1 / 8) ^ 324`
(independent of `d, K, r, L`), we have `p_c(S(d, K)) < p₀`. -/
theorem exists_lt_thetaSlab_pos_of_slabBlockGood_81 {d K r L : ℕ}
    (hd : 3 ≤ d) (hL : 3 * r + 1 ≤ L)
    {p₀ : ℝ≥0} (hp₀ : p₀ ≤ 1) (hp₀_pos : 0 < p₀)
    (hgood : 1 - ((1 : ℝ) / 8) ^ 324 <
      (bernoulliProductMeasure (E := Sym2 (Site d)) p₀ hp₀).real
        (slabBlockGood hd K r L (2 * L) (0, 0))) :
    (∃ (p : ℝ≥0) (hp : p ≤ 1), p < p₀ ∧ 0 < thetaSlab d K p hp) ∧ pcSlab d K < p₀ := by
  have h81 : 4 * slabOverlapBound L (2 * L) = 324 := by
    rw [slabOverlapBound_double (by omega)]
  rw [← h81] at hgood
  exact exists_lt_thetaSlab_pos_of_slabBlockGood_prob hd hL (by omega) hp₀ hp₀_pos hgood

end Percolation
end StatMech
