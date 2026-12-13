/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.VanDenBergKeane
public import MathlibExt.Probability.Percolation.SlabBlockRenormalization
public import MathlibExt.Probability.CorrelationInequalities.InfiniteHarris

/-!
# Grimmett–Marstrand seed-box face growth and FKG square-root trick

This module proves the seed-box boundary growth theorem of Grimmett and Marstrand (1990)
(Grimmett, *Percolation*, 2nd ed., Lemma 7.89) unconditionally in every dimension `d ≥ 1`:

1. Whenever `θ_d(p) > 0`, the probability that the finite seed box `B(m)` intersects an infinite
   open cluster tends to `1` as `m → ∞` (using `numInfiniteClusters_eq_one_ae_of_theta_pos`).
2. For any fixed seed box `B(m)` and target boundary count `K : ℕ`, the shell-stopping events
   `{B(m) ↔ ∂B(n) in B(n), B(m) ↮ ∂B(n + 1) in B(n + 1)}` are pairwise disjoint, so their
   probabilities tend to `0` as `n → ∞`. By finite-cylinder independence between interior edges
   of `B(n)` and outward edges leaving `∂B(n)`, closing at most `2 d K` outward edges bounds
   `(1 - p)^(2 d K) · ℙ_p(1 ≤ |U_n| < K) ≤ ℙ_p(shellStopEvent d m n) → 0`.
   Crucially, `m` is chosen *before* `K`, avoiding any quantifier loop when `K` depends on `m`.
3. Applying the Harris–FKG inequality (`ih_harris_of_finite_dependsOn`) to the `2 d` symmetric
   faces of `∂B(n)` yields the square-root trick:
   `(1 - ℙ_p(|U_n ∩ F_0^+| ≥ K))^(2 d) ≤ 1 - ℙ_p(|U_n| ≥ 2 d K)`.
4. Combining Steps 1–3 with bounded-degree greedy packing (`exists_independent_subset_ge_div`)
   proves that for every `ε > 0`, there is a seed radius `m` such that for any spacing `s`
   (in particular `s = 2 m + 2`, making adjacent `B(m)` seed boxes pairwise disjoint) and any
   target count `K₁`, for all sufficiently large `n`, with probability `> 1 - ε` the cluster of
   `B(m)` inside `B(n)` reaches at least `K₁` pairwise `> s`-separated sites on the top face
   `{x ∈ B(n) : x_0 = n}`.

## Main results

* `StatMech.Percolation.tendsto_boxInfEvent_one`: `ℙ_p(B(m) ↔ ∞) → 1` when `θ_d(p) > 0`.
* `StatMech.Percolation.pow_one_sub_mul_prob_boxReach_lt_le`: Grimmett–Marstrand exterior-edge
  closing inequality `(1 - p)^(2 d K) · ℙ_p(1 ≤ |U_n| < K) ≤ ℙ_p(shellStopEvent d m n)`.
* `StatMech.Percolation.fkg_sqrt_trick`: Harris–FKG square-root trick for symmetric increasing
  finite-cylinder events.
* `StatMech.Percolation.one_sub_faceReach_pow_le`: `2 d`-face symmetry square-root bound.
* `StatMech.Percolation.grimmett_marstrand_spaced_face_sites`: high-probability extraction of
  arbitrarily many well-separated reached sites on the top face `F_0^+` (Grimmett Lemma 7.89).

## References

* G. R. Grimmett and J. M. Marstrand, *The supercritical phase of percolation is well behaved*,
  Proc. Roy. Soc. London Ser. A 430 (1990), 439–457.
* G. Grimmett, *Percolation*, 2nd ed., Springer, 1999, Section 7.2, Lemma 7.89.
-/

@[expose] public section

open MeasureTheory Set Finset Filter Topology
open scoped NNReal ENNReal

namespace StatMech
namespace Percolation

open StatMech.Lattice StatMech.ConfigSpace

/-! ## A. Seed-box intersection with an infinite open cluster -/

/-- The event that at least one site in the box `B(m) = [-m, m]^d` belongs to an infinite
open cluster. -/
def boxInfEvent (d m : ℕ) : Set (ConfigSpace (Sym2 (Site d))) :=
  {ω | ∃ x ∈ boxFinset d m, (cluster d ω x).Infinite}

lemma boxInfEvent_mono (d : ℕ) : Monotone (boxInfEvent d) := by
  intro m₁ m₂ hm ω ⟨x, hx, hinf⟩
  exact ⟨x, mem_boxFinset.mpr (box_mono d hm (mem_boxFinset.mp hx)), hinf⟩

lemma iUnion_boxInfEvent (d : ℕ) :
    (⋃ m : ℕ, boxInfEvent d m) = {ω | ∃ x : Site d, (cluster d ω x).Infinite} := by
  ext ω
  simp only [Set.mem_iUnion, boxInfEvent, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨m, x, _, hinf⟩
    exact ⟨x, hinf⟩
  · rintro ⟨x, hinf⟩
    obtain ⟨m, hm⟩ := finite_subset_box ({x} : Set (Site d)) (Set.finite_singleton x)
    exact ⟨m, x, mem_boxFinset.mpr (hm (Set.mem_singleton x)), hinf⟩

/-- Whenever `d ≥ 1` and `θ_d(p) > 0`, the probability that the finite box `B(m)` meets an
infinite open cluster converges to `1` as `m → ∞`. -/
theorem tendsto_boxInfEvent_one {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0} (hp : p ≤ 1)
    (hpos : 0 < theta d p hp) :
    Tendsto (fun m => (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real (boxInfEvent d m))
      atTop (nhds 1) := by
  let μ := bernoulliProductMeasure (E := Sym2 (Site d)) p hp
  have hae1 := numInfiniteClusters_eq_one_ae_of_theta_pos hd hp hpos
  have hae_ex : ∀ᵐ ω ∂μ, ∃ x : Site d, (cluster d ω x).Infinite := by
    filter_upwards [hae1] with ω hω
    have hne : (infiniteClusters d ω).Nonempty := by
      rw [← Set.encard_pos]
      change 0 < numInfiniteClusters d ω
      rw [hω]
      exact zero_lt_one
    rcases hne with ⟨_, hCinf, x, rfl⟩
    exact ⟨x, hCinf⟩
  have hUnion_eq : μ (⋃ m : ℕ, boxInfEvent d m) = 1 := by
    rw [iUnion_boxInfEvent]
    have hcompl : μ {ω | ∃ x : Site d, (cluster d ω x).Infinite}ᶜ = 0 := by
      change μ {ω | ¬ ∃ x : Site d, (cluster d ω x).Infinite} = 0
      rw [← ae_iff]
      exact hae_ex
    have h1 : (1 : ℝ≥0∞) ≤ μ {ω | ∃ x : Site d, (cluster d ω x).Infinite} := by
      calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
        _ ≤ μ ({ω | ∃ x : Site d, (cluster d ω x).Infinite} ∪
              {ω | ∃ x : Site d, (cluster d ω x).Infinite}ᶜ) := by
            rw [Set.union_compl_self]
        _ ≤ μ {ω | ∃ x : Site d, (cluster d ω x).Infinite} +
              μ {ω | ∃ x : Site d, (cluster d ω x).Infinite}ᶜ := measure_union_le _ _
        _ = μ {ω | ∃ x : Site d, (cluster d ω x).Infinite} := by rw [hcompl, add_zero]
    exact le_antisymm prob_le_one h1
  have ht := tendsto_measure_iUnion_atTop (μ := μ) (boxInfEvent_mono d)
  rw [hUnion_eq] at ht
  have hreal := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ht
  simpa only [Function.comp_def, ENNReal.toReal_one, Measure.real] using hreal

/-! ## B. Box boundary, faces, and Grimmett–Marstrand shell-closing inequality -/

/-- The `ℓ_∞` boundary `∂B(n) = {x ∈ B(n) : ∃ i, |x_i| = n}` of the box `B(n)`. -/
noncomputable def boxBoundary (d n : ℕ) : Finset (Site d) :=
  (boxFinset d n).filter fun x => ∃ i : Fin d, (x i).natAbs = n

/-- The `(i, b)` face `{x ∈ B(n) : x_i = ±n}` of the box `B(n)`. -/
noncomputable def boxFace (d n : ℕ) (i : Fin d) (b : Bool) : Finset (Site d) :=
  (boxFinset d n).filter fun x => x i = if b then (n : ℤ) else -(n : ℤ)

lemma mem_boxBoundary_iff {d n : ℕ} {x : Site d} :
    x ∈ boxBoundary d n ↔ x ∈ box d n ∧ ∃ i : Fin d, (x i).natAbs = n := by
  simp only [boxBoundary, Finset.mem_filter, mem_boxFinset]

lemma mem_boxFace_iff {d n : ℕ} {i : Fin d} {b : Bool} {x : Site d} :
    x ∈ boxFace d n i b ↔ x ∈ box d n ∧ x i = if b then (n : ℤ) else -(n : ℤ) := by
  simp only [boxFace, Finset.mem_filter, mem_boxFinset]

lemma boxFace_subset_boxBoundary (d n : ℕ) (i : Fin d) (b : Bool) :
    boxFace d n i b ⊆ boxBoundary d n := by
  intro x hx
  rw [mem_boxFace_iff] at hx
  rw [mem_boxBoundary_iff]
  refine ⟨hx.1, i, ?_⟩
  cases b <;> simp [hx.2]

lemma mem_boxBoundary_iff_exists_boxFace {d n : ℕ} {x : Site d} :
    x ∈ boxBoundary d n ↔ ∃ (i : Fin d) (b : Bool), x ∈ boxFace d n i b := by
  constructor
  · intro hx
    rw [mem_boxBoundary_iff] at hx
    rcases hx with ⟨hbox, i, hi⟩
    by_cases hnonneg : 0 ≤ x i
    · refine ⟨i, true, mem_boxFace_iff.mpr ⟨hbox, ?_⟩⟩
      simp only [↓reduceIte]
      omega
    · refine ⟨i, false, mem_boxFace_iff.mpr ⟨hbox, ?_⟩⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
  · rintro ⟨i, b, hx⟩
    exact boxFace_subset_boxBoundary d n i b hx

lemma mem_boxBoundary_of_has_neighbor_outside {d n : ℕ} {x : Site d} (hx : x ∈ box d n)
    {i : Fin d} {b : Bool} (hout : coordShift x i (stepSign b) ∉ box d n) :
    x ∈ boxBoundary d n := by
  rw [mem_boxBoundary_iff]
  refine ⟨hx, i, ?_⟩
  have hnot : ¬ (coordShift x i (stepSign b) i).natAbs ≤ n := by
    intro hle
    apply hout
    intro j
    by_cases hj : j = i
    · subst hj; exact hle
    · simp only [coordShift, Function.update_of_ne hj]; exact hx j
  have hxi : (x i).natAbs ≤ n := hx i
  simp only [coordShift, Function.update_self, stepSign] at hnot
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hnot <;> omega

/-- The finite set of sites on `∂B(n)` connected to `B(m)` by an open path inside `B(n)`. -/
noncomputable def boxReachedBoundary (d m n : ℕ) (ω : ConfigSpace (Sym2 (Site d))) :
    Finset (Site d) :=
  letI := Classical.decPred fun y : Site d =>
    ∃ x ∈ boxFinset d m, ω ∈ withinConnEvent d (box d n) x y
  (boxBoundary d n).filter fun y =>
    ∃ x ∈ boxFinset d m, ω ∈ withinConnEvent d (box d n) x y

lemma mem_boxReachedBoundary_iff {d m n : ℕ} {ω : ConfigSpace (Sym2 (Site d))} {y : Site d} :
    y ∈ boxReachedBoundary d m n ω ↔
      y ∈ boxBoundary d n ∧ ∃ x ∈ boxFinset d m, ω ∈ withinConnEvent d (box d n) x y := by
  classical
  simp only [boxReachedBoundary, Finset.mem_filter]

lemma boxReachedBoundary_congr {d m n : ℕ} {ω₁ ω₂ : ConfigSpace (Sym2 (Site d))}
    (hagree : ∀ e ∈ edgesWithinFinset (boxFinset d n), ω₁ e = ω₂ e) :
    boxReachedBoundary d m n ω₁ = boxReachedBoundary d m n ω₂ := by
  ext y
  simp only [mem_boxReachedBoundary_iff]
  refine and_congr_right fun _ => exists_congr fun x => and_congr_right fun _ => ?_
  have hset : (boxFinset d n : Set (Site d)) = box d n := by
    ext z; simp [mem_boxFinset]
  rw [← hset]
  exact withinConn_congr (boxFinset d n) x y (fun e he => hagree e he)

lemma boxReachedBoundary_mono {d m n : ℕ} {ω₁ ω₂ : ConfigSpace (Sym2 (Site d))}
    (hle : ω₁ ≤ ω₂) : boxReachedBoundary d m n ω₁ ⊆ boxReachedBoundary d m n ω₂ := by
  intro y hy
  rw [mem_boxReachedBoundary_iff] at hy ⊢
  rcases hy with ⟨hyb, x, hx, hxA, hyA, hconn⟩
  refine ⟨hyb, x, hx, hxA, hyA, ?_⟩
  let f : openSubgraphInduce d ω₁ (box d n) →g openSubgraphInduce d ω₂ (box d n) :=
    { toFun := id
      map_rel' := fun {a b} hab => by
        rw [openSubgraphInduce_adj] at hab ⊢
        refine ⟨hab.1, ?_⟩
        have hb := hle s(a.1, b.1)
        rw [hab.2] at hb
        cases hc : ω₂ s(a.1, b.1)
        · rw [hc] at hb; exact (Bool.false_ne_true (le_antisymm (Bool.false_le true) hb)).elim
        · change ω₂ s(a.1, b.1) = true; exact hc }
  exact hconn.map f

/-- Event that `B(m)` connects inside `B(n)` to at least one site of `∂B(n)`. -/
def boxReachEvent (d m n : ℕ) : Set (ConfigSpace (Sym2 (Site d))) :=
  {ω | (boxReachedBoundary d m n ω).Nonempty}

/-- Event that `B(m)` connects inside `B(n)` to at least `K` sites of `∂B(n)`. -/
def boxReachCountEvent (d m n K : ℕ) : Set (ConfigSpace (Sym2 (Site d))) :=
  {ω | K ≤ (boxReachedBoundary d m n ω).card}

/-- Event that `B(m)` connects inside `B(n)` to at least `K` sites on the face `(i, b)` of
`∂B(n)`. -/
def boxFaceReachCountEvent (d m n : ℕ) (i : Fin d) (b : Bool) (K : ℕ) :
    Set (ConfigSpace (Sym2 (Site d))) :=
  {ω | K ≤ ((boxReachedBoundary d m n ω).filter (· ∈ boxFace d n i b)).card}

/-- The shell-stopping event: `B(m)` reaches `∂B(n)` inside `B(n)` but fails to reach `∂B(n + 1)`
inside `B(n + 1)`. -/
def shellStopEvent (d m n : ℕ) : Set (ConfigSpace (Sym2 (Site d))) :=
  boxReachEvent d m n \ boxReachEvent d m (n + 1)

lemma boxReachCountEvent_dependsOn (d m n K : ℕ) :
    StatMech.DependsOn (boxReachCountEvent d m n K) (edgesWithinFinset (boxFinset d n) : Set _) :=
  fun _ _ h => by
    simp only [boxReachCountEvent, Set.mem_ofPred_eq,
      boxReachedBoundary_congr (d := d) (m := m) (n := n) (fun e he => h e he)]

lemma boxFaceReachCountEvent_dependsOn (d m n : ℕ) (i : Fin d) (b : Bool) (K : ℕ) :
    StatMech.DependsOn (boxFaceReachCountEvent d m n i b K)
      (edgesWithinFinset (boxFinset d n) : Set _) :=
  fun _ _ h => by
    simp only [boxFaceReachCountEvent, Set.mem_ofPred_eq,
      boxReachedBoundary_congr (d := d) (m := m) (n := n) (fun e he => h e he)]

lemma boxReachCountEvent_isIncreasing (d m n K : ℕ) :
    IsIncreasing (boxReachCountEvent d m n K) := fun _ _ hle hmem =>
  le_trans hmem (Finset.card_le_card (boxReachedBoundary_mono hle))

lemma boxFaceReachCountEvent_isIncreasing (d m n : ℕ) (i : Fin d) (b : Bool) (K : ℕ) :
    IsIncreasing (boxFaceReachCountEvent d m n i b K) := fun _ _ hle hmem =>
  le_trans hmem (Finset.card_le_card (Finset.filter_subset_filter _ (boxReachedBoundary_mono hle)))

lemma boxReachEvent_anti_right {d m n₁ n₂ : ℕ} (hmn : m ≤ n₁) (hn : n₁ ≤ n₂) :
    boxReachEvent d m n₂ ⊆ boxReachEvent d m n₁ := by
  intro ω ⟨y, hy⟩
  rw [mem_boxReachedBoundary_iff] at hy
  rcases hy with ⟨hyb, x, hx, hxA, hyA, ⟨γ⟩⟩
  by_cases hy1 : y ∈ boxFinset d n₁
  · have hEq : n₁ = n₂ := by
      rcases (mem_boxBoundary_iff.mp hyb).2 with ⟨i, hi⟩
      have hle : (y i).natAbs ≤ n₁ := (mem_boxFinset.mp hy1) i
      omega
    subst hEq
    exact ⟨y, mem_boxReachedBoundary_iff.mpr ⟨hyb, x, hx, hxA, hyA, ⟨γ⟩⟩⟩
  · have hx1 : x ∈ boxFinset d n₁ := mem_boxFinset.mpr (box_mono d hmn (mem_boxFinset.mp hx))
    obtain ⟨u, hu1, ⟨i, b, hout⟩, huconn⟩ := exists_exit_of_walk γ hx1 hy1
    have hub : u ∈ boxBoundary d n₁ :=
      mem_boxBoundary_of_has_neighbor_outside (mem_boxFinset.mp hu1)
        (fun h => hout (mem_boxFinset.mpr h))
    have hset : (boxFinset d n₁ : Set (Site d)) = box d n₁ := by ext z; simp [mem_boxFinset]
    rw [hset] at huconn
    exact ⟨u, mem_boxReachedBoundary_iff.mpr ⟨hub, x, hx, huconn⟩⟩

lemma boxInfEvent_subset_boxReachEvent {d m n : ℕ} (hmn : m ≤ n) :
    boxInfEvent d m ⊆ boxReachEvent d m n := by
  intro ω ⟨x, hx, hinf⟩
  have hfin : (boxFinset d n : Set (Site d)).Finite := (boxFinset d n).finite_toSet
  have hdiff : (cluster d ω x \ (boxFinset d n : Set (Site d))).Nonempty :=
    (hinf.sdiff hfin).nonempty
  rcases hdiff with ⟨y, hycl, hynot⟩
  have hconn : ConnectedWithin d ω Set.univ ⟨x, trivial⟩ ⟨y, trivial⟩ := by
    have h := mem_cluster.mp hycl
    let f : openSubgraph d ω →g openSubgraphInduce d ω Set.univ :=
      { toFun := fun z => ⟨z, trivial⟩
        map_rel' := fun hab => hab }
    exact h.map f
  rcases hconn with ⟨γ⟩
  have hx1 : x ∈ boxFinset d n := mem_boxFinset.mpr (box_mono d hmn (mem_boxFinset.mp hx))
  obtain ⟨u, hu1, ⟨i, b, hout⟩, huconn⟩ := exists_exit_of_walk γ hx1 hynot
  have hub : u ∈ boxBoundary d n :=
    mem_boxBoundary_of_has_neighbor_outside (mem_boxFinset.mp hu1)
      (fun h => hout (mem_boxFinset.mpr h))
  have hset : (boxFinset d n : Set (Site d)) = box d n := by ext z; simp [mem_boxFinset]
  rw [hset] at huconn
  exact ⟨u, mem_boxReachedBoundary_iff.mpr ⟨hub, x, hx, huconn⟩⟩

lemma measurableSet_of_dependsOn_finset {E : Type*} [Countable E]
    {A : Set (ConfigSpace E)} {F : Finset E} (hA : StatMech.DependsOn A (F : Set E)) :
    MeasurableSet A := by
  classical
  rw [ih_eq_cylinder_of_dependsOn F hA]
  exact (measurable_pi_iff.mpr fun e => measurable_pi_apply e.1) MeasurableSet.of_discrete

lemma measurableSet_boxReachEvent (d m n : ℕ) : MeasurableSet (boxReachEvent d m n) := by
  have heq : boxReachEvent d m n = boxReachCountEvent d m n 1 := by
    ext ω
    simp [boxReachEvent, boxReachCountEvent, Finset.one_le_card]
  rw [heq]
  exact measurableSet_of_dependsOn_finset (boxReachCountEvent_dependsOn d m n 1)

lemma pairwise_disjoint_shellStopEvent (d m : ℕ) :
    Set.Pairwise (Set.Ici m) fun n₁ n₂ =>
      Disjoint (shellStopEvent d m n₁) (shellStopEvent d m n₂) := by
  intro n₁ hn₁ n₂ hn₂ hne
  have hm1 : m ≤ n₁ := hn₁
  have hm2 : m ≤ n₂ := hn₂
  rw [Set.disjoint_left]
  intro ω h1 h2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : boxReachEvent d m n₂ ⊆ boxReachEvent d m (n₁ + 1) :=
      boxReachEvent_anti_right (by omega) (by omega)
    exact h1.2 (hsub h2.1)
  · have hsub : boxReachEvent d m n₁ ⊆ boxReachEvent d m (n₂ + 1) :=
      boxReachEvent_anti_right (by omega) (by omega)
    exact h2.2 (hsub h1.1)

/-- The shell-stopping probabilities `ℙ_p(shellStopEvent d m n)` tend to `0` as `n → ∞`. -/
theorem tendsto_shellStopEvent_zero (d m : ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    Tendsto (fun n => (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
      (shellStopEvent d m n)) atTop (nhds 0) := by
  let μ := bernoulliProductMeasure (E := Sym2 (Site d)) p hp
  have hdisj : Pairwise fun k₁ k₂ : ℕ =>
      Disjoint (shellStopEvent d m (m + k₁)) (shellStopEvent d m (m + k₂)) := by
    intro k₁ k₂ hne
    exact pairwise_disjoint_shellStopEvent d m (by simp) (by simp) (by omega)
  have hmeas : ∀ k : ℕ, MeasurableSet (shellStopEvent d m (m + k)) := fun k =>
    (measurableSet_boxReachEvent d m (m + k)).diff
      (measurableSet_boxReachEvent d m (m + k + 1))
  have hsum_le : ∀ N : ℕ, (∑ k ∈ Finset.range N, μ.real (shellStopEvent d m (m + k))) ≤ 1 := by
    intro N
    have hdisjF : Set.PairwiseDisjoint (Finset.range N : Set ℕ)
        (fun k => shellStopEvent d m (m + k)) :=
      fun a _ b _ hab => hdisj hab
    have hUnion := measureReal_biUnion_finset (μ := μ) hdisjF (fun k _ => hmeas k)
    rw [← hUnion]
    exact measureReal_le_one
  have hsumm : Summable fun k : ℕ => μ.real (shellStopEvent d m (m + k)) :=
    summable_of_sum_range_le (fun _ => measureReal_nonneg) hsum_le
  have ht0 := hsumm.tendsto_atTop_zero
  exact (Filter.tendsto_add_atTop_iff_nat m).mp (by simpa [Nat.add_comm] using ht0)

/-- The finite set of outward lattice edges leaving a set `U ⊆ B(n)` to sites outside `B(n)`. -/
noncomputable def outwardEdgesFrom (d n : ℕ) (U : Finset (Site d)) : Finset (Sym2 (Site d)) :=
  (U.biUnion fun u => (Finset.univ : Finset (Fin d × Bool)).image fun dir =>
    (u, coordShift u dir.1 (stepSign dir.2))).filter
    (fun pair => pair.2 ∉ boxFinset d n) |>.image fun pair => s(pair.1, pair.2)

lemma outwardEdgesFrom_disjoint (d n : ℕ) (U : Finset (Site d)) :
    Disjoint (edgesWithinFinset (boxFinset d n)) (outwardEdgesFrom d n U) := by
  rw [Finset.disjoint_left]
  intro e he_in he_out
  rw [outwardEdgesFrom, Finset.mem_image] at he_out
  rcases he_out with ⟨⟨u, v⟩, hp, rfl⟩
  have hv_out : v ∉ boxFinset d n := (Finset.mem_filter.mp hp).2
  rcases mem_edgesWithinFinset.mp he_in with ⟨x, hx, y, hy, heq⟩
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hv_out hy
  · exact hv_out hx

lemma card_outwardEdgesFrom_le (d n : ℕ) (U : Finset (Site d)) :
    (outwardEdgesFrom d n U).card ≤ 2 * d * U.card := by
  calc (outwardEdgesFrom d n U).card
      ≤ ((U.biUnion fun u => (Finset.univ : Finset (Fin d × Bool)).image fun dir =>
          (u, coordShift u dir.1 (stepSign dir.2))).filter
          (fun pair => pair.2 ∉ boxFinset d n)).card := Finset.card_image_le
    _ ≤ (U.biUnion fun u => (Finset.univ : Finset (Fin d × Bool)).image fun dir =>
          (u, coordShift u dir.1 (stepSign dir.2))).card := Finset.card_filter_le _ _
    _ ≤ ∑ u ∈ U, ((Finset.univ : Finset (Fin d × Bool)).image fun dir =>
          (u, coordShift u dir.1 (stepSign dir.2))).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ U, (Finset.univ : Finset (Fin d × Bool)).card :=
        Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = U.card * (d * 2) := by simp
    _ = 2 * d * U.card := by ring

lemma realProb_allClosed {E : Type*} [Countable E]
    (p : ℝ≥0) (hp : p ≤ 1) (G : Finset E) :
    (bernoulliProductMeasure (E := E) p hp).real {ω | ∀ e ∈ G, ω e = false} =
      (1 - (p : ℝ)) ^ G.card := by
  classical
  let μ := bernoulliProductMeasure (E := E) p hp
  have h1 : ∀ e : E, μ.real {ω | ω e = false} = 1 - (p : ℝ) := by
    intro e
    have hev : μ.map (fun ω => ω e) = bernoulliMeasure p hp := by
      simpa [μ, bernoulliProductMeasure] using
        Measure.infinitePi_map_eval (μ := fun _ : E => bernoulliMeasure p hp) (i := e)
    have hpre : {ω : ConfigSpace E | ω e = false} = (fun ω => ω e) ⁻¹' {false} := by
      ext ω; simp
    rw [Measure.real, hpre, ← Measure.map_apply (measurable_pi_apply e) (measurableSet_singleton _),
      hev, bernoulliMeasure_apply_false, ENNReal.coe_toReal, NNReal.coe_sub hp,
      NNReal.coe_one]
  induction G using Finset.induction_on with
  | empty =>
    simp [Measure.real]
  | @insert a s ha ih =>
    have hsplit : {ω : ConfigSpace E | ∀ e ∈ insert a s, ω e = false} =
        {ω | ω a = false} ∩ {ω | ∀ e ∈ s, ω e = false} := by
      ext ω; simp
    have hdepA : _root_.DependsOn
        (({ω : ConfigSpace E | ω a = false}).indicator (fun _ => (1 : ℝ))) ({a} : Finset E) :=
      ih_indicator_dependsOn_of_event fun ω₁ ω₂ h => by
        simp [h a (Finset.mem_singleton_self a)]
    have hdepS : _root_.DependsOn
        (({ω : ConfigSpace E | ∀ e ∈ s, ω e = false}).indicator (fun _ => (1 : ℝ))) (s : Set E) :=
      ih_indicator_dependsOn_of_event fun ω₁ ω₂ h => by
        simp only [Set.mem_ofPred_eq]
        exact forall₂_congr fun e he => by rw [h e he]
    have hdisj : Disjoint ({a} : Finset E) s := Finset.disjoint_singleton_left.mpr ha
    rw [hsplit, realProb_inter_disjoint p hp hdisj hdepA hdepS, h1 a, ih,
      Finset.card_insert_of_notMem ha, pow_succ']

/-- **Grimmett–Marstrand exterior-edge closing inequality:** closing at most `2 d K` outward
edges leaving `boxReachedBoundary d m n ω` stops the cluster inside `B(n)`, yielding
`(1 - p)^(2 d K) · ℙ_p(1 ≤ |U_n| < K) ≤ ℙ_p(shellStopEvent d m n)`. -/
theorem pow_one_sub_mul_prob_boxReach_lt_le {d m n K : ℕ} (hmn : m ≤ n)
    (p : ℝ≥0) (hp : p ≤ 1) :
    (1 - (p : ℝ)) ^ (2 * d * K) *
        (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (boxReachEvent d m n \ boxReachCountEvent d m n K) ≤
      (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real (shellStopEvent d m n) := by
  classical
  let μ := bernoulliProductMeasure (E := Sym2 (Site d)) p hp
  let F : Finset (Sym2 (Site d)) := edgesWithinFinset (boxFinset d n)
  let A : Set (ConfigSpace (Sym2 (Site d))) := boxReachEvent d m n \ boxReachCountEvent d m n K
  let U_of (η : ConfigSpace F) : Finset (Site d) := boxReachedBoundary d m n (ih_fill F η)
  let Sbad : Finset (ConfigSpace F) :=
    Finset.univ.filter fun η => (U_of η).Nonempty ∧ (U_of η).card < K
  let C (η : ConfigSpace F) : Set (ConfigSpace (Sym2 (Site d))) := {ω | F.restrict ω = η}
  let Z (η : ConfigSpace F) : Set (ConfigSpace (Sym2 (Site d))) :=
    {ω | ∀ e ∈ outwardEdgesFrom d n (U_of η), ω e = false}
  -- `A` partitions cleanly over `η ∈ Sbad`
  have hA_eq : A = ⋃ η ∈ Sbad, C η := by
    ext ω
    simp only [A, Set.mem_sdiff, boxReachEvent, boxReachCountEvent, Set.mem_ofPred_eq, not_le,
      Set.mem_iUnion, Sbad, Finset.mem_filter, Finset.mem_univ, true_and, C]
    have hUeq : boxReachedBoundary d m n ω = U_of (F.restrict ω) := by
      dsimp only [U_of]
      refine boxReachedBoundary_congr fun e he => ?_
      have heF : e ∈ F := he
      simp [ih_fill, heF]
    constructor
    · intro h
      refine ⟨F.restrict ω, ?_, rfl⟩
      rwa [← hUeq]
    · rintro ⟨η, hη, rfl⟩
      rwa [hUeq]
  -- Every `C η ∩ Z η` for `η ∈ Sbad` lands inside `shellStopEvent d m n`
  have hsub_stop : (⋃ η ∈ Sbad, C η ∩ Z η) ⊆ shellStopEvent d m n := by
    intro ω hω
    simp only [Set.mem_iUnion, Set.mem_inter_iff] at hω
    rcases hω with ⟨η, hη, hC, hZ⟩
    have hη' := (Finset.mem_filter.mp hη).2
    have hUeq : boxReachedBoundary d m n ω = U_of η := by
      dsimp only [U_of]
      refine boxReachedBoundary_congr fun e he => ?_
      have heF : e ∈ F := he
      have hres : ω e = η ⟨e, heF⟩ := congrFun hC ⟨e, heF⟩
      simp [ih_fill, heF, hres]
    refine ⟨by change (boxReachedBoundary d m n ω).Nonempty; rw [hUeq]; exact hη'.1, ?_⟩
    -- Show `ω ∉ boxReachEvent d m (n + 1)` via `exists_exit_of_walk`
    rintro ⟨y, hy⟩
    rw [mem_boxReachedBoundary_iff] at hy
    rcases hy with ⟨hyb, x, hx, hxA, hyA, ⟨γ⟩⟩
    have hx_in : x ∈ boxFinset d n := mem_boxFinset.mpr (box_mono d hmn (mem_boxFinset.mp hx))
    have hy_out : y ∉ boxFinset d n := by
      intro hyin
      rcases (mem_boxBoundary_iff.mp hyb).2 with ⟨i, hi⟩
      have hle : (y i).natAbs ≤ n := (mem_boxFinset.mp hyin) i
      omega
    -- Take the first step exiting `boxFinset d n` along `γ`
    have hexit_step : ∀ {a b : (box d (n + 1) : Set (Site d))},
        (openSubgraphInduce d ω (box d (n + 1))).Walk a b →
        a.1 ∈ boxFinset d n → b.1 ∉ boxFinset d n →
        ∃ u ∈ boxFinset d n, ∃ (i : Fin d) (b₀ : Bool),
          coordShift u i (stepSign b₀) ∉ boxFinset d n ∧
          ω s(u, coordShift u i (stepSign b₀)) = true ∧
          ω ∈ withinConnEvent d (box d n) a.1 u := by
      intro a b p
      induction p with
      | nil => intro ha hb; exact absurd ha hb
      | @cons a c b hac p ih =>
        intro ha hb
        by_cases hc : c.1 ∈ boxFinset d n
        · obtain ⟨u, hu, i, b₀, hout, hopen, hcu⟩ := ih hc hb
          refine ⟨u, hu, i, b₀, hout, hopen, mem_boxFinset.mp ha, hcu.2.1, ?_⟩
          have hadj : (openSubgraphInduce d ω (box d n)).Adj
              ⟨a.1, mem_boxFinset.mp ha⟩ ⟨c.1, mem_boxFinset.mp hc⟩ := hac
          exact (SimpleGraph.Adj.reachable hadj).trans hcu.2.2
        · rw [openSubgraphInduce_adj] at hac
          obtain ⟨i, b₀, hceq⟩ := adj_exists_dir hac.1
          refine ⟨a.1, ha, i, b₀, by rwa [← hceq], by rw [← hceq]; exact hac.2,
            mem_boxFinset.mp ha, mem_boxFinset.mp ha, connectedWithin_refl ω _ _⟩
    obtain ⟨u, hu, i, b₀, hout, hopen, hxu⟩ := hexit_step γ hx_in hy_out
    have hub : u ∈ boxBoundary d n :=
      mem_boxBoundary_of_has_neighbor_outside (mem_boxFinset.mp hu)
        (fun h => hout (mem_boxFinset.mpr h))
    have huU : u ∈ U_of η := by
      rw [← hUeq, mem_boxReachedBoundary_iff]
      exact ⟨hub, x, hx, hxu⟩
    have hedge : s(u, coordShift u i (stepSign b₀)) ∈ outwardEdgesFrom d n (U_of η) := by
      rw [outwardEdgesFrom, Finset.mem_image]
      refine ⟨(u, coordShift u i (stepSign b₀)), Finset.mem_filter.mpr ⟨?_, hout⟩, rfl⟩
      rw [Finset.mem_biUnion]
      exact ⟨u, huU, Finset.mem_image.mpr ⟨(i, b₀), Finset.mem_univ _, rfl⟩⟩
    have hclosed : ω s(u, coordShift u i (stepSign b₀)) = false := hZ _ hedge
    rw [hopen] at hclosed
    cases hclosed
  -- Measurability and disjointness of `C η` and `C η ∩ Z η`
  have hC_dep : ∀ η : ConfigSpace F, StatMech.DependsOn (C η) (F : Set _) := fun η ω₁ ω₂ h => by
    simp only [C, Set.mem_ofPred_eq]
    have hres : F.restrict ω₁ = F.restrict ω₂ := by
      funext e; exact (h e.1 e.2).symm
    rw [hres]
  have hZ_dep : ∀ η : ConfigSpace F,
      StatMech.DependsOn (Z η) (outwardEdgesFrom d n (U_of η) : Set _) := fun η ω₁ ω₂ h => by
    simp only [Z, Set.mem_ofPred_eq]
    exact forall₂_congr fun e he => by rw [h e he]
  have hC_meas : ∀ η, MeasurableSet (C η) := fun η =>
    measurableSet_of_dependsOn_finset (hC_dep η)
  have hZ_meas : ∀ η, MeasurableSet (Z η) := fun η =>
    measurableSet_of_dependsOn_finset (hZ_dep η)
  have hdisjC : Set.PairwiseDisjoint (Sbad : Set (ConfigSpace F)) C := fun η₁ _ η₂ _ hne => by
    change Disjoint (C η₁) (C η₂)
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact hne (h1.symm.trans h2)
  have hdisjCZ : Set.PairwiseDisjoint (Sbad : Set (ConfigSpace F)) (fun η => C η ∩ Z η) :=
    fun η₁ h1 η₂ h2 hne => (hdisjC h1 h2 hne).mono Set.inter_subset_left Set.inter_subset_left
  have hprobA : μ.real A = ∑ η ∈ Sbad, μ.real (C η) := by
    rw [hA_eq, measureReal_biUnion_finset (μ := μ) hdisjC (fun η _ => hC_meas η)]
  have hprobCZ : μ.real (⋃ η ∈ Sbad, C η ∩ Z η) = ∑ η ∈ Sbad, μ.real (C η ∩ Z η) :=
    measureReal_biUnion_finset (μ := μ) hdisjCZ (fun η _ => (hC_meas η).inter (hZ_meas η))
  have h1p0 : 0 ≤ 1 - (p : ℝ) := by
    have : (p : ℝ) ≤ 1 := by exact_mod_cast hp
    linarith
  have h1p1 : 1 - (p : ℝ) ≤ 1 := by
    have : (0 : ℝ) ≤ (p : ℝ) := p.coe_nonneg
    linarith
  calc (1 - (p : ℝ)) ^ (2 * d * K) * μ.real A
      = ∑ η ∈ Sbad, (1 - (p : ℝ)) ^ (2 * d * K) * μ.real (C η) := by
          rw [hprobA, Finset.mul_sum]
    _ ≤ ∑ η ∈ Sbad, μ.real (C η ∩ Z η) := by
        apply Finset.sum_le_sum
        intro η hη
        have hcard_lt : (U_of η).card < K := (Finset.mem_filter.mp hη).2.2
        have hcard_out : (outwardEdgesFrom d n (U_of η)).card ≤ 2 * d * K :=
          (card_outwardEdgesFrom_le d n (U_of η)).trans (Nat.mul_le_mul_left _ hcard_lt.le)
        have hpow : (1 - (p : ℝ)) ^ (2 * d * K) ≤
            (1 - (p : ℝ)) ^ (outwardEdgesFrom d n (U_of η)).card :=
          pow_le_pow_of_le_one h1p0 h1p1 hcard_out
        have hind := realProb_inter_disjoint p hp (outwardEdgesFrom_disjoint d n (U_of η))
          (ih_indicator_dependsOn_of_event (hC_dep η))
          (ih_indicator_dependsOn_of_event (hZ_dep η))
        rw [hind, realProb_allClosed p hp (outwardEdgesFrom d n (U_of η)), mul_comm]
        exact mul_le_mul_of_nonneg_left hpow measureReal_nonneg
    _ = μ.real (⋃ η ∈ Sbad, C η ∩ Z η) := hprobCZ.symm
    _ ≤ μ.real (shellStopEvent d m n) := measureReal_mono hsub_stop

/-- For fixed `m` and `K` and any `p < 1`, eventually as `n → ∞`, the probability that `B(m)`
reaches at least `K` sites of `∂B(n)` is within `ε` of `ℙ_p(B(m) ↔ ∞)`. -/
theorem eventually_boxReachCount_ge (d m K : ℕ) {p : ℝ≥0} (hp : p ≤ 1) (hp1 : p < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real (boxInfEvent d m) - ε ≤
        (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real (boxReachCountEvent d m n K) := by
  let μ := bernoulliProductMeasure (E := Sym2 (Site d)) p hp
  have hcpos : 0 < (1 - (p : ℝ)) ^ (2 * d * K) := by
    have hlt : (p : ℝ) < 1 := by exact_mod_cast hp1
    exact pow_pos (by linarith) _
  have hstop := tendsto_shellStopEvent_zero d m p hp
  have hsmall : ∀ᶠ n : ℕ in atTop,
      μ.real (shellStopEvent d m n) < (1 - (p : ℝ)) ^ (2 * d * K) * ε :=
    hstop.eventually (eventually_lt_nhds (mul_pos hcpos hε))
  filter_upwards [hsmall, eventually_ge_atTop m] with n hn hmn
  have hclose := pow_one_sub_mul_prob_boxReach_lt_le (d := d) (K := K) hmn p hp
  have hdiff_lt : μ.real (boxReachEvent d m n \ boxReachCountEvent d m n K) < ε := by
    have hmul : (1 - (p : ℝ)) ^ (2 * d * K) *
        μ.real (boxReachEvent d m n \ boxReachCountEvent d m n K) <
        (1 - (p : ℝ)) ^ (2 * d * K) * ε := lt_of_le_of_lt hclose hn
    exact lt_of_mul_lt_mul_left hmul hcpos.le
  have hsub : boxInfEvent d m ⊆
      boxReachCountEvent d m n K ∪ (boxReachEvent d m n \ boxReachCountEvent d m n K) := by
    intro ω hω
    have hr := boxInfEvent_subset_boxReachEvent hmn hω
    by_cases hc : ω ∈ boxReachCountEvent d m n K
    · exact Or.inl hc
    · exact Or.inr ⟨hr, hc⟩
  have hle : μ.real (boxInfEvent d m) ≤
      μ.real (boxReachCountEvent d m n K) +
        μ.real (boxReachEvent d m n \ boxReachCountEvent d m n K) :=
    (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
  linarith

/-! ## C. Harris–FKG square-root trick and hypercubic face symmetry -/

private lemma realProb_compl_inter_compl_ge {E : Type*} [Countable E]
    {p : ℝ≥0} (hp : p ≤ 1) {A B : Set (ConfigSpace E)} {F : Finset E}
    (hAdep : StatMech.DependsOn A (F : Set E)) (hBdep : StatMech.DependsOn B (F : Set E))
    (hAinc : IsIncreasing A) (hBinc : IsIncreasing B) :
    (bernoulliProductMeasure (E := E) p hp).real Aᶜ *
        (bernoulliProductMeasure (E := E) p hp).real Bᶜ ≤
      (bernoulliProductMeasure (E := E) p hp).real (Aᶜ ∩ Bᶜ) := by
  let μ := bernoulliProductMeasure (E := E) p hp
  have hAm : MeasurableSet A := measurableSet_of_dependsOn_finset hAdep
  have hBm : MeasurableSet B := measurableSet_of_dependsOn_finset hBdep
  have hcompl : ∀ {S : Set (ConfigSpace E)}, MeasurableSet S → μ.real Sᶜ = 1 - μ.real S := by
    intro S hS
    rw [Measure.real, Measure.real, prob_compl_eq_one_sub hS,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  have hAB : μ.real (A ∪ B) + μ.real (A ∩ B) = μ.real A + μ.real B := by
    have h := measure_union_add_inter (μ := μ) A hBm
    have h1 : (μ (A ∪ B) + μ (A ∩ B)).toReal = (μ A + μ B).toReal := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h1
    exact h1
  have hfkg := ih_harris_of_finite_dependsOn hp F hAdep hBdep hAinc hBinc
  rw [← Set.compl_union, hcompl (hAm.union hBm), hcompl hAm, hcompl hBm]
  nlinarith

/-- **Harris–FKG square-root trick:** for any finite family of increasing finite-cylinder events
`A i` depending on `F` that all have the same probability `α`,
`(1 - α)^|ι| ≤ 1 - ℙ_p(⋃ i, A i)`. -/
theorem fkg_sqrt_trick {E ι : Type*} [Countable E] [Fintype ι]
    {p : ℝ≥0} (hp : p ≤ 1) (F : Finset E)
    (A : ι → Set (ConfigSpace E)) (α : ℝ)
    (hdep : ∀ i, StatMech.DependsOn (A i) (F : Set E))
    (hinc : ∀ i, IsIncreasing (A i))
    (hsym : ∀ i, (bernoulliProductMeasure (E := E) p hp).real (A i) = α) :
    (1 - α) ^ (Fintype.card ι) ≤
      1 - (bernoulliProductMeasure (E := E) p hp).real (⋃ i, A i) := by
  classical
  let μ := bernoulliProductMeasure (E := E) p hp
  have hcompl_i : ∀ i, μ.real (A i)ᶜ = 1 - α := fun i => by
    rw [Measure.real, prob_compl_eq_one_sub (measurableSet_of_dependsOn_finset (hdep i)),
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    exact congrArg (1 - ·) (hsym i)
  have hind : ∀ s : Finset ι,
      (1 - α) ^ s.card ≤ μ.real (⋂ i ∈ s, (A i)ᶜ) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp [Measure.real]
    | @insert a s ha ih =>
      rw [Finset.card_insert_of_notMem ha, pow_succ']
      have hset : (⋂ i ∈ insert a s, (A i)ᶜ) = (A a)ᶜ ∩ (⋂ i ∈ s, (A i)ᶜ) := by
        ext ω; simp
      rw [hset]
      have hdepU : StatMech.DependsOn (⋃ i ∈ s, A i) (F : Set E) := by
        refine ih_dependsOn_iUnion fun i => ih_dependsOn_iUnion fun _ => hdep i
      have hincU : IsIncreasing (⋃ i ∈ s, A i) := by
        intro ω₁ ω₂ hle hmem
        simp only [Set.mem_iUnion] at hmem ⊢
        rcases hmem with ⟨i, hi, hAi⟩
        exact ⟨i, hi, hinc i hle hAi⟩
      have hpair := realProb_compl_inter_compl_ge hp (hdep a) hdepU (hinc a) hincU
      have hUcompl : (⋃ i ∈ s, A i)ᶜ = ⋂ i ∈ s, (A i)ᶜ := by ext ω; simp
      rw [hcompl_i a, hUcompl] at hpair
      have h1a : 0 ≤ 1 - α := by
        rw [← hcompl_i a]; exact measureReal_nonneg
      exact (mul_le_mul_of_nonneg_left ih h1a).trans hpair
  have hall := hind Finset.univ
  have hUeq : (⋂ i ∈ (Finset.univ : Finset ι), (A i)ᶜ) = (⋃ i, A i)ᶜ := by ext ω; simp
  have hmeasU : MeasurableSet (⋃ i, A i) :=
    MeasurableSet.iUnion fun i => measurableSet_of_dependsOn_finset (hdep i)
  rw [Finset.card_univ, hUeq, Measure.real, prob_compl_eq_one_sub hmeasU,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one] at hall
  exact hall

/-- Hypercubic lattice automorphism swapping coordinate `0` with `i` and optionally negating
coordinate `i` (mapping the positive `0`-th face `x_0 = n` onto face `(i, b)`). -/
def boxFaceAut {d : ℕ} (hd : 0 < d) (i : Fin d) (b : Bool) : Site d ≃ Site d where
  toFun x j :=
    let y := x (Equiv.swap (⟨0, hd⟩ : Fin d) i j)
    if j = i ∧ b = false then -y else y
  invFun x j :=
    let k := Equiv.swap (⟨0, hd⟩ : Fin d) i j
    if k = i ∧ b = false then -x k else x k
  left_inv x := by
    funext j
    dsimp only
    set k := Equiv.swap (⟨0, hd⟩ : Fin d) i j
    have hkk : Equiv.swap (⟨0, hd⟩ : Fin d) i k = j := Equiv.swap_apply_self _ _ _
    by_cases hki : k = i ∧ b = false
    · rw [ite_eq_left hki, ite_eq_left hki, neg_neg, hkk]
    · rw [ite_eq_right hki, ite_eq_right hki, hkk]
  right_inv x := by
    funext j
    dsimp only
    set k := Equiv.swap (⟨0, hd⟩ : Fin d) i j
    have hkk : Equiv.swap (⟨0, hd⟩ : Fin d) i k = j := Equiv.swap_apply_self _ _ _
    rw [hkk]
    by_cases hji : j = i ∧ b = false
    · rw [ite_eq_left hji, ite_eq_left hji, neg_neg]
    · rw [ite_eq_right hji, ite_eq_right hji]

lemma boxFaceAut_preserves_box {d n : ℕ} (hd : 0 < d) (i : Fin d) (b : Bool) {x : Site d} :
    boxFaceAut hd i b x ∈ box d n ↔ x ∈ box d n := by
  constructor
  · intro hx j
    have h := hx (Equiv.swap (⟨0, hd⟩ : Fin d) i j)
    dsimp only [boxFaceAut, Equiv.coe_fn_mk] at h
    rw [Equiv.swap_apply_self] at h
    split_ifs at h
    · simpa only [Int.natAbs_neg] using h
    · exact h
  · intro hx j
    dsimp only [boxFaceAut, Equiv.coe_fn_mk]
    split_ifs
    · simpa only [Int.natAbs_neg] using hx (Equiv.swap (⟨0, hd⟩ : Fin d) i j)
    · exact hx (Equiv.swap (⟨0, hd⟩ : Fin d) i j)

lemma boxFaceAut_preserves_adj {d : ℕ} (hd : 0 < d) (i : Fin d) (b : Bool) {x y : Site d} :
    (hypercubicLattice d).Adj (boxFaceAut hd i b x) (boxFaceAut hd i b y) ↔
      (hypercubicLattice d).Adj x y := by
  rw [hypercubicLattice_adj, hypercubicLattice_adj]
  have hsum :
      (∑ j : Fin d, (boxFaceAut hd i b x j - boxFaceAut hd i b y j).natAbs) =
        ∑ j : Fin d, (x j - y j).natAbs := by
    have hterm : ∀ j : Fin d,
        (boxFaceAut hd i b x j - boxFaceAut hd i b y j).natAbs =
          (x (Equiv.swap (⟨0, hd⟩ : Fin d) i j) - y (Equiv.swap (⟨0, hd⟩ : Fin d) i j)).natAbs := by
      intro j
      dsimp only [boxFaceAut, Equiv.coe_fn_mk]
      split_ifs
      · rw [show -x (Equiv.swap (⟨0, hd⟩ : Fin d) i j) - -y (Equiv.swap (⟨0, hd⟩ : Fin d) i j) =
            -(x (Equiv.swap (⟨0, hd⟩ : Fin d) i j) - y (Equiv.swap (⟨0, hd⟩ : Fin d) i j)) by ring,
          Int.natAbs_neg]
      · rfl
    simp_rw [hterm]
    exact Equiv.sum_comp (Equiv.swap (⟨0, hd⟩ : Fin d) i) (fun k => (x k - y k).natAbs)
  rw [hsum]

lemma boxFaceAut_maps_face {d n : ℕ} (hd : 0 < d) (i : Fin d) (b : Bool) {x : Site d} :
    boxFaceAut hd i b x ∈ boxFace d n i b ↔ x ∈ boxFace d n ⟨0, hd⟩ true := by
  rw [mem_boxFace_iff, mem_boxFace_iff, boxFaceAut_preserves_box]
  refine and_congr_right fun _ => ?_
  dsimp only [boxFaceAut, Equiv.coe_fn_mk]
  rw [Equiv.swap_apply_right]
  cases b
  · simp
  · simp

/-- By hypercubic lattice symmetry, all `2 d` faces of `∂B(n)` have the exact same probability of
receiving at least `K` reached sites from `B(m)`. -/
theorem realProb_boxFaceReachCountEvent_eq {d m n K : ℕ} (hd : 0 < d)
    (i : Fin d) (b : Bool) (p : ℝ≥0) (hp : p ≤ 1) :
    (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        (boxFaceReachCountEvent d m n i b K) =
      (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        (boxFaceReachCountEvent d m n ⟨0, hd⟩ true K) := by
  let μ := bernoulliProductMeasure (E := Sym2 (Site d)) p hp
  let σ : Site d ≃ Site d := boxFaceAut hd i b
  let eEquiv : Sym2 (Site d) ≃ Sym2 (Site d) :=
    { toFun := Sym2.map σ
      invFun := Sym2.map σ.symm
      left_inv := fun e => by
        rw [Sym2.map_map]
        have : σ.symm ∘ σ = id := funext σ.symm_apply_apply
        rw [this, Sym2.map_id]
        rfl
      right_inv := fun e => by
        rw [Sym2.map_map]
        have : σ ∘ σ.symm = id := funext σ.apply_symm_apply
        rw [this, Sym2.map_id]
        rfl }
  let T : ConfigSpace (Sym2 (Site d)) ≃ᵐ ConfigSpace (Sym2 (Site d)) :=
    MeasurableEquiv.piCongrLeft (fun _ : Sym2 (Site d) => Bool) eEquiv
  have hmp : Measure.map T μ = μ := by
    simpa only [μ, bernoulliProductMeasure, T] using
      Measure.infinitePi_map_piCongrLeft
        (μ := fun _ : Sym2 (Site d) => bernoulliMeasure p hp) eEquiv
  have hT_apply : ∀ ω x y, T ω s(σ x, σ y) = ω s(x, y) := by
    intro ω x y
    change (Equiv.piCongrLeft (fun _ => Bool) eEquiv ω) (eEquiv s(x, y)) = ω s(x, y)
    exact Equiv.piCongrLeft_apply_apply (fun _ => Bool) eEquiv ω s(x, y)
  have hconn : ∀ ω x y,
      T ω ∈ withinConnEvent d (box d n) (σ x) (σ y) ↔ ω ∈ withinConnEvent d (box d n) x y := by
    intro ω x y
    simp only [mem_withinConnEvent]
    constructor
    · rintro ⟨hx, hy, h⟩
      refine ⟨(boxFaceAut_preserves_box hd i b).mp hx, (boxFaceAut_preserves_box hd i b).mp hy, ?_⟩
      let f : openSubgraphInduce d (T ω) (box d n) →g openSubgraphInduce d ω (box d n) :=
        { toFun := fun z =>
            ⟨σ.symm z.1, (boxFaceAut_preserves_box hd i b).mp (by
              have hz : σ (σ.symm z.1) ∈ box d n := by rw [σ.apply_symm_apply]; exact z.2
              exact hz)⟩
          map_rel' := fun {u v} huv => by
            rw [openSubgraphInduce_adj] at huv ⊢
            have huv1 : (hypercubicLattice d).Adj (σ (σ.symm u.1)) (σ (σ.symm v.1)) := by
              rw [σ.apply_symm_apply, σ.apply_symm_apply]
              exact huv.1
            have huv2 : T ω s(σ (σ.symm u.1), σ (σ.symm v.1)) = true := by
              rw [σ.apply_symm_apply, σ.apply_symm_apply]
              exact huv.2
            exact ⟨(boxFaceAut_preserves_adj hd i b).mp huv1,
              (hT_apply ω (σ.symm u.1) (σ.symm v.1)).symm.trans huv2⟩ }
      have hmap := h.map f
      change (openSubgraphInduce d ω (box d n)).Reachable ⟨x, _⟩ ⟨y, _⟩
      simpa [f] using hmap
    · rintro ⟨hx, hy, h⟩
      refine ⟨(boxFaceAut_preserves_box hd i b).mpr hx,
        (boxFaceAut_preserves_box hd i b).mpr hy, ?_⟩
      let f : openSubgraphInduce d ω (box d n) →g openSubgraphInduce d (T ω) (box d n) :=
        { toFun := fun z => ⟨σ z.1, (boxFaceAut_preserves_box hd i b).mpr z.2⟩
          map_rel' := fun {u v} huv => by
            rw [openSubgraphInduce_adj] at huv ⊢
            refine ⟨(boxFaceAut_preserves_adj hd i b).mpr huv.1, ?_⟩
            simpa [hT_apply ω u.1 v.1] using huv.2 }
      exact h.map f
  have hcard : ∀ ω,
      ((boxReachedBoundary d m n (T ω)).filter (· ∈ boxFace d n i b)).card =
        ((boxReachedBoundary d m n ω).filter (· ∈ boxFace d n ⟨0, hd⟩ true)).card := by
    intro ω
    have himage :
        (boxReachedBoundary d m n (T ω)).filter (· ∈ boxFace d n i b) =
          ((boxReachedBoundary d m n ω).filter (· ∈ boxFace d n ⟨0, hd⟩ true)).image σ := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_image, mem_boxReachedBoundary_iff]
      constructor
      · rintro ⟨⟨_, x, hx, hcx⟩, hzf⟩
        refine ⟨σ.symm z, ⟨⟨?_, σ.symm x, ?_, ?_⟩, ?_⟩, σ.apply_symm_apply z⟩
        · exact boxFace_subset_boxBoundary d n ⟨0, hd⟩ true
            ((boxFaceAut_maps_face hd i b).mp (by simpa [σ] using hzf))
        · exact mem_boxFinset.mpr ((boxFaceAut_preserves_box hd i b).mp
            (by simpa [σ] using mem_boxFinset.mp hx))
        · exact (hconn ω (σ.symm x) (σ.symm z)).mp (by simpa using hcx)
        · exact (boxFaceAut_maps_face hd i b).mp (by simpa [σ] using hzf)
      · rintro ⟨y, ⟨⟨_, x, hx, hcx⟩, hyf⟩, rfl⟩
        refine ⟨⟨?_, σ x, ?_, ?_⟩, (boxFaceAut_maps_face hd i b).mpr hyf⟩
        · exact boxFace_subset_boxBoundary d n i b ((boxFaceAut_maps_face hd i b).mpr hyf)
        · exact mem_boxFinset.mpr ((boxFaceAut_preserves_box hd i b).mpr (mem_boxFinset.mp hx))
        · exact (hconn ω x y).mpr hcx
    rw [himage, Finset.card_image_of_injective _ σ.injective]
  have hpre : T ⁻¹' boxFaceReachCountEvent d m n i b K =
      boxFaceReachCountEvent d m n ⟨0, hd⟩ true K := by
    ext ω
    simp only [Set.mem_preimage, boxFaceReachCountEvent, Set.mem_ofPred_eq, hcard ω]
  have hmeas : MeasurableSet (boxFaceReachCountEvent d m n i b K) :=
    measurableSet_of_dependsOn_finset (boxFaceReachCountEvent_dependsOn d m n i b K)
  calc
    μ.real (boxFaceReachCountEvent d m n i b K)
        = (Measure.map T μ).real (boxFaceReachCountEvent d m n i b K) := by rw [hmp]
    _ = μ.real (T ⁻¹' boxFaceReachCountEvent d m n i b K) := by
          rw [Measure.real, Measure.real, Measure.map_apply T.measurable hmeas]
    _ = μ.real (boxFaceReachCountEvent d m n ⟨0, hd⟩ true K) := by rw [hpre]

/-- **2d-face square-root bound:** for every `d ≥ 1`, `m, n, K`,
`(1 - ℙ_p(|U_n ∩ F_0^+| ≥ K))^(2 d) ≤ 1 - ℙ_p(|U_n| ≥ 2 d K)`. -/
theorem one_sub_faceReach_pow_le {d m n K : ℕ} (hd : 0 < d) (p : ℝ≥0) (hp : p ≤ 1) :
    (1 - (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        (boxFaceReachCountEvent d m n ⟨0, hd⟩ true K)) ^ (2 * d) ≤
      1 - (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        (boxReachCountEvent d m n (2 * d * K)) := by
  let μ := bernoulliProductMeasure (E := Sym2 (Site d)) p hp
  let α := μ.real (boxFaceReachCountEvent d m n ⟨0, hd⟩ true K)
  let A : Fin d × Bool → Set (ConfigSpace (Sym2 (Site d))) :=
    fun dir => boxFaceReachCountEvent d m n dir.1 dir.2 K
  have hsqrt := fkg_sqrt_trick hp (edgesWithinFinset (boxFinset d n)) A α
    (fun dir => boxFaceReachCountEvent_dependsOn d m n dir.1 dir.2 K)
    (fun dir => boxFaceReachCountEvent_isIncreasing d m n dir.1 dir.2 K)
    (fun dir => realProb_boxFaceReachCountEvent_eq hd dir.1 dir.2 p hp)
  have hcard : Fintype.card (Fin d × Bool) = 2 * d := by simp [Nat.mul_comm]
  rw [hcard] at hsqrt
  have hsub : boxReachCountEvent d m n (2 * d * K) ⊆ ⋃ dir : Fin d × Bool, A dir := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, A, boxFaceReachCountEvent, Set.mem_ofPred_eq, not_exists,
      not_le] at hnot
    have hcov : boxReachedBoundary d m n ω ⊆
        (Finset.univ : Finset (Fin d × Bool)).biUnion fun dir =>
          (boxReachedBoundary d m n ω).filter (· ∈ boxFace d n dir.1 dir.2) := by
      intro y hy
      rw [Finset.mem_biUnion]
      obtain ⟨i, b, hfb⟩ := mem_boxBoundary_iff_exists_boxFace.mp
        (mem_boxReachedBoundary_iff.mp hy).1
      exact ⟨(i, b), Finset.mem_univ _, Finset.mem_filter.mpr ⟨hy, hfb⟩⟩
    have hle : (boxReachedBoundary d m n ω).card ≤
        ∑ dir : Fin d × Bool,
          ((boxReachedBoundary d m n ω).filter (· ∈ boxFace d n dir.1 dir.2)).card :=
      (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have hlt : ∑ dir : Fin d × Bool,
          ((boxReachedBoundary d m n ω).filter (· ∈ boxFace d n dir.1 dir.2)).card <
        ∑ _dir : Fin d × Bool, K := by
      apply Finset.sum_lt_sum_of_nonempty
      · exact ⟨(⟨0, hd⟩, true), Finset.mem_univ _⟩
      · intro dir _
        exact hnot dir
    have hsumK : (∑ _dir : Fin d × Bool, K) = 2 * d * K := by simp [Nat.mul_comm]
    have hge : 2 * d * K ≤ (boxReachedBoundary d m n ω).card := hω
    omega
  have hmono : μ.real (boxReachCountEvent d m n (2 * d * K)) ≤ μ.real (⋃ dir, A dir) :=
    measureReal_mono hsub
  linarith

/-! ## D. Grimmett–Marstrand (1990) Lemma 7.89 and spaced face-site extraction -/

/-- Two sites in `ℤ^d` are `> s`-separated in `ℓ_∞` distance. -/
def siteSeparated {d : ℕ} (s : ℕ) (x y : Site d) : Prop :=
  ∃ j : Fin d, s < (x j - y j).natAbs

/-- Event that `B(m)` connects inside `B(n)` to at least `K₁` pairwise `> s`-separated sites on
the positive `0`-th face `F_0^+ = {x ∈ B(n) : x_0 = n}`. -/
def boxSpacedFaceEvent {d : ℕ} (hd : 0 < d) (m n s K₁ : ℕ) :
    Set (ConfigSpace (Sym2 (Site d))) :=
  {ω | ∃ I : Finset (Site d),
    I ⊆ (boxReachedBoundary d m n ω).filter (· ∈ boxFace d n ⟨0, hd⟩ true) ∧
    K₁ ≤ I.card ∧ Set.Pairwise (I : Set (Site d)) (siteSeparated s)}

/-- Any finite set `S ⊆ ℤ^d` contains a pairwise `> s`-separated subset `I ⊆ S` with
`S.card ≤ (2 s + 1)^d · I.card`. -/
theorem exists_spaced_subset_ge_div {d : ℕ} (s : ℕ) (S : Finset (Site d)) :
    ∃ I ⊆ S, Set.Pairwise (I : Set (Site d)) (siteSeparated s) ∧
      S.card ≤ (2 * s + 1) ^ d * I.card := by
  classical
  let C : Site d → Site d → Prop := fun x y => ¬ siteSeparated s x y
  have hCsymm : ∀ ⦃x y : Site d⦄, C x y → C y x := by
    intro x y hxy ⟨j, hj⟩
    apply hxy
    refine ⟨j, ?_⟩
    rwa [← Int.natAbs_neg, neg_sub]
  have hdeg : ∀ x ∈ S, (S.filter fun y => C x y ∨ y = x).card ≤ (2 * s + 1) ^ d := by
    intro x _
    have hsub : (S.filter fun y => C x y ∨ y = x) ⊆
        (boxFinset d s).image (fun z => x - z) := by
      intro y hy
      rw [Finset.mem_image]
      refine ⟨x - y, mem_boxFinset.mpr ?_, sub_sub_cancel x y⟩
      intro j
      rcases (Finset.mem_filter.mp hy).2 with hC | rfl
      · by_contra hgt
        exact hC ⟨j, Nat.lt_of_not_ge hgt⟩
      · simp
    calc (S.filter fun y => C x y ∨ y = x).card
        ≤ ((boxFinset d s).image (fun z => x - z)).card := Finset.card_le_card hsub
      _ ≤ (boxFinset d s).card := Finset.card_image_le
      _ = (2 * s + 1) ^ d := by
          have hcard : (boxFinset d s).card = (2 * s + 1) ^ d := by
            have hbi : boxFinset d s =
                Fintype.piFinset fun _ : Fin d => Finset.Icc (-(s : ℤ)) (s : ℤ) := by
              ext z
              simp only [mem_boxFinset, Fintype.mem_piFinset, Finset.mem_Icc]
              refine forall_congr' fun j => ?_
              change (z j).natAbs ≤ s ↔ -(s : ℤ) ≤ z j ∧ z j ≤ (s : ℤ)
              omega
            rw [hbi, Fintype.card_piFinset]
            simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            congr 1
            omega
          exact hcard
  obtain ⟨I, hIsub, hIind, hIcard⟩ := exists_independent_subset_ge_div C hCsymm ((2 * s + 1) ^ d)
    S hdeg
  refine ⟨I, hIsub, fun x hx y hy hxy => not_not.mp (hIind hx hy hxy), hIcard⟩

/-- **Grimmett–Marstrand Lemma 7.89 (1990):** in any dimension `d ≥ 1`, at any density `p < 1`
with `θ_d(p) > 0`, for every `ε > 0` there exists a seed radius `m` (independent of the target
spacing `s` and target count `K₁`) such that for every `s, K₁ : ℕ` and all sufficiently large
`n`, with probability `> 1 - ε` the cluster of `B(m)` inside `B(n)` reaches at least `K₁`
pairwise `> s`-separated sites on the top face `F_0^+ = {x ∈ B(n) : x_0 = n}`. -/
theorem grimmett_marstrand_spaced_face_sites {d : ℕ} (hd : 1 ≤ d)
    {p : ℝ≥0} (hp : p ≤ 1) (hp1 : p < 1) (hpos : 0 < theta d p hp)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ (s K₁ : ℕ), ∀ᶠ n : ℕ in atTop,
      1 - ε < (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        (boxSpacedFaceEvent (by omega : 0 < d) m n s K₁) := by
  let μ := bernoulliProductMeasure (E := Sym2 (Site d)) p hp
  have hd0 : 0 < d := by omega
  let δ : ℝ := (min ε 1) ^ (2 * d) / 2
  have hδpos : 0 < δ := by
    have hm : 0 < min ε 1 := lt_min hε zero_lt_one
    exact div_pos (pow_pos hm (2 * d)) zero_lt_two
  have hbox := tendsto_boxInfEvent_one hd hp hpos
  obtain ⟨m, hm⟩ := (hbox.eventually (eventually_gt_nhds (by linarith : 1 - δ < 1))).exists
  refine ⟨m, fun s K₁ => ?_⟩
  let K : ℕ := (2 * s + 1) ^ d * K₁
  have hev := eventually_boxReachCount_ge d m (2 * d * K) hp hp1 hδpos
  filter_upwards [hev] with n hn
  have hface := one_sub_faceReach_pow_le (d := d) (m := m) (n := n) (K := K) hd0 p hp
  have h1sub_lt : 1 - μ.real (boxReachCountEvent d m n (2 * d * K)) < (min ε 1) ^ (2 * d) := by
    have : 2 * δ = (min ε 1) ^ (2 * d) := by dsimp only [δ]; ring
    linarith
  have hpow_lt :
      (1 - μ.real (boxFaceReachCountEvent d m n ⟨0, hd0⟩ true K)) ^ (2 * d) <
        (min ε 1) ^ (2 * d) := lt_of_le_of_lt hface h1sub_lt
  have hbase_nonneg : 0 ≤ 1 - μ.real (boxFaceReachCountEvent d m n ⟨0, hd0⟩ true K) := by
    have : μ.real (boxFaceReachCountEvent d m n ⟨0, hd0⟩ true K) ≤ 1 := measureReal_le_one
    linarith
  have h1sub_face : 1 - μ.real (boxFaceReachCountEvent d m n ⟨0, hd0⟩ true K) < min ε 1 := by
    by_contra hge
    push Not at hge
    have hpow_ge : (min ε 1) ^ (2 * d) ≤
        (1 - μ.real (boxFaceReachCountEvent d m n ⟨0, hd0⟩ true K)) ^ (2 * d) :=
      pow_le_pow_left₀ (le_of_lt (lt_min hε zero_lt_one)) hge (2 * d)
    linarith
  have hface_gt : 1 - ε < μ.real (boxFaceReachCountEvent d m n ⟨0, hd0⟩ true K) := by
    have : min ε 1 ≤ ε := min_le_left _ _
    linarith
  have hpack : boxFaceReachCountEvent d m n ⟨0, hd0⟩ true K ⊆
      boxSpacedFaceEvent hd0 m n s K₁ := by
    intro ω hω
    obtain ⟨I, hIsub, hIsep, hIcard⟩ := exists_spaced_subset_ge_div s
      ((boxReachedBoundary d m n ω).filter (· ∈ boxFace d n ⟨0, hd0⟩ true))
    have hmul_le : (2 * s + 1) ^ d * K₁ ≤ (2 * s + 1) ^ d * I.card := le_trans hω hIcard
    have hpos_pow : 0 < (2 * s + 1) ^ d := pow_pos (by omega) d
    exact ⟨I, hIsub, Nat.le_of_mul_le_mul_left hmul_le hpos_pow, hIsep⟩
  exact lt_of_lt_of_le hface_gt (measureReal_mono hpack)

end Percolation
end StatMech
