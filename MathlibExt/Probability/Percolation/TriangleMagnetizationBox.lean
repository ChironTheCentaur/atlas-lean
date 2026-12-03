/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.TriangleMagnetization
public import MathlibExt.Probability.Percolation.OffClusterIndep
public import MathlibExt.Probability.Percolation.DifferentialInequality
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Finite-box magnetization and the first Aizenman–Barsky inequality

On the box `Λ_n` of `ℤ^d` this file defines the magnetization
`M_n(t, h) = 𝔼_t[1 - e^{-h |C_{Λ_n}(0)|}]` and its field derivative
`H_n(t, h) = 𝔼_t[|C_{Λ_n}(0)| e^{-h |C_{Λ_n}(0)|}]`, and proves the first Aizenman–Barsky
differential inequality in the form
`(1 - t) ∂M_n/∂t (t, h) ≤ 2d M(t, h) ∂M_n/∂h (t, h)`,
with the infinite-volume magnetization `M` of `TriangleMagnetization` on the right.

## i. Overview

`M_n` is a ghost-weighted sum of the increasing box events `{|C_{Λ_n}(0)| ≥ k + 1}`, so Russo's
formula writes `∂M_n/∂t` as a ghost-weighted sum of pivotal probabilities. An edge `{a, b}` that
is pivotal for `{|C| ≥ j}` separates the closed cluster `K` of the origin from the other endpoint
`y`, and after opening it the cluster lies in `K ∪ C_{Λ_n \ K}(y)` (`tmb_pivotal_tail`). Pivotality
does not see the edge itself, so `(1 - t) ℙ(pivotal) = ℙ(pivotal, edge closed)`; with the edge
closed, the event `{C = K}` depends on the edges touching `K` and the off-cluster size on the edges
of `Λ_n \ K`, which are independent (`exploration_decomposition`), and translation invariance
bounds the off-cluster tail by `ℙ_t(|C(0)| ≥ m)`. Summing the ghost weights gives
`e^{-h|K|} M(t, h)` per cluster and oriented edge (`tmb_inner_le`), and the lattice degree gives
`2d ∑_K |K| e^{-h|K|} ℙ(C = K) = 2d H_n`.

## ii. Key results

- `tmb_pivotal_tail` : the structure of a pivotal edge for `{|C_S(0)| ≥ j}`
- `tmb_tail_translate` : translation invariance of `ℙ_p(|C(y)| ≥ j)`
- `tmb_pivotal_le` : `(1 - t) ℙ(e pivotal) ≤ ∑_{(x,y), K} ℙ(C = K) ℙ(|C(0)| ≥ j - |K|)`
- `tmb_hasDerivAt_magBox` : Russo's formula for `M_n`
- `tmb_deriv_magBox_le` : **`(1 - t) ∂M_n/∂t ≤ 2d M H_n`**, no hypotheses
- `tmb_magBox_eq_cluster`, `tmb_hasDerivAt_magBox_field` : `M_n = 𝔼[1 - e^{-h|C|}]` and
  `∂M_n/∂h = H_n`
- `tmb_magBox_le_mag`, `tmb_tendsto_magBox` : `M_n ≤ M` and `M_n → M` as `n → ∞`

## iii. Table of contents

- A. Clusters inside a finite set
- B. The structure of a pivotal edge
- C. Cluster-size events on a finite set
- D. Conditioning on the cluster
- E. Summing the conditioning bound
- F. The box magnetization and the first Aizenman–Barsky inequality
- G. The box magnetization as an expectation, its field derivative and `M_n ≤ M`
- H. The box limit `M_n → M`

## iv. References

- M. Aizenman, D. J. Barsky, *Sharpness of the phase transition in percolation models*,
  Comm. Math. Phys. 108 (1987) 489–526
- G. Grimmett, *Percolation*, 2nd ed., Springer (1999), Section 5.1
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace StatMech

namespace Percolation

open StatMech.Lattice

variable {d : ℕ}

/-! ## A. Clusters inside a finite set -/

theorem tmb_clusterWithin_subset (ω : ConfigSpace (Sym2 (Site d))) (S : Set (Site d))
    (o : Site d) : clusterWithin d ω S o ⊆ S := fun _ hy => hy.1

/-- The cluster inside `S` grows with the configuration. -/
theorem tmb_clusterWithin_mono {ω ω' : ConfigSpace (Sym2 (Site d))} (hle : ω ≤ ω')
    (S : Set (Site d)) (o : Site d) : clusterWithin d ω S o ⊆ clusterWithin d ω' S o := by
  rintro y ⟨hy, ho, hc⟩
  obtain ⟨ho', hy', hc'⟩ := isIncreasing_withinConnEvent S o y hle ⟨ho, hy, hc⟩
  exact ⟨hy', ho', hc'⟩

/-- The cluster inside a finite set `R` only sees the edges inside `R`. -/
theorem tmb_clusterWithin_congr (R : Finset (Site d)) (o : Site d)
    {ω ω' : ConfigSpace (Sym2 (Site d))}
    (h : ∀ e ∈ (edgesWithinFinset R : Set (Sym2 (Site d))), ω e = ω' e) :
    clusterWithin d ω (R : Set (Site d)) o = clusterWithin d ω' (R : Set (Site d)) o := by
  by_cases hoR : o ∈ (R : Set (Site d))
  · refine (clusterWithin_congr hoR fun e he => ?_).symm
    obtain ⟨x, hx, y, hy, rfl⟩ := he
    refine h _ ?_
    rw [Finset.mem_coe, mem_edgesWithinFinset]
    exact ⟨x, by simpa using hx.1, y, by simpa using hy, rfl⟩
  · have h0 : ∀ η : ConfigSpace (Sym2 (Site d)), clusterWithin d η (R : Set (Site d)) o = ∅ :=
      fun η => Set.eq_empty_of_forall_notMem fun y hy => hoR hy.2.1
    rw [h0, h0]

/-- **A set closed under open edges contains the cluster.** If `T ∋ o` and every open edge from
`T` to `S` ends in `T`, then the cluster of `o` inside `S` lies in `T`. -/
theorem tmb_clusterWithin_subset_of_closed {ω : ConfigSpace (Sym2 (Site d))} {S T : Set (Site d)}
    {o : Site d} (hoT : o ∈ T)
    (hT : ∀ u ∈ T, ∀ v ∈ S, IsOpenEdge d ω u v → v ∈ T) : clusterWithin d ω S o ⊆ T := by
  rintro y ⟨hyS, hoS, ⟨w⟩⟩
  suffices key : ∀ {a b : ↥S} (_ : (openSubgraphInduce d ω S).Walk a b),
      (a : Site d) ∈ T → (b : Site d) ∈ T from key w hoT
  intro a b w
  induction w with
  | nil => exact id
  | @cons u v t hadj p ih =>
    intro hu
    exact ih (hT u hu v v.2 hadj)

/-! ## B. The structure of a pivotal edge -/

/-- An edge other than `e` that is open after opening `e` was open after closing it. -/
theorem tmb_isOpenEdge_of_ne {ω : ConfigSpace (Sym2 (Site d))} {e : Sym2 (Site d)} {u v : Site d}
    (h : IsOpenEdge d (setOpen e ω) u v) (hne : s(u, v) ≠ e) :
    IsOpenEdge d (setClosed e ω) u v :=
  ⟨h.1, by rw [setClosed_of_ne hne]; have h2 := h.2; rwa [setOpen_of_ne hne] at h2⟩

/-- **Opening a non-separating edge does not grow the cluster.** If both or neither endpoint of
`{a, b}` lie in the cluster `K` of `o` inside `S` with `{a, b}` closed, then opening `{a, b}`
leaves the cluster inside `K`. -/
theorem tmb_cluster_setOpen_subset_of_iff {ω : ConfigSpace (Sym2 (Site d))} {S : Set (Site d)}
    {o a b : Site d} (hoS : o ∈ S)
    (hab : a ∈ clusterWithin d (setClosed s(a, b) ω) S o ↔
      b ∈ clusterWithin d (setClosed s(a, b) ω) S o) :
    clusterWithin d (setOpen s(a, b) ω) S o ⊆ clusterWithin d (setClosed s(a, b) ω) S o := by
  set K := clusterWithin d (setClosed s(a, b) ω) S o
  refine tmb_clusterWithin_subset_of_closed ⟨hoS, hoS, connectedWithin_refl _ S ⟨o, hoS⟩⟩ ?_
  intro u hu v hv huv
  by_cases he : s(u, v) = s(a, b)
  · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab.mp hu
    · exact hab.mpr hu
  · exact clusterWithin_closed hu hv (tmb_isOpenEdge_of_ne huv he)

/-- Opening a non-edge of the lattice does not grow the cluster. -/
theorem tmb_cluster_setOpen_subset_of_not_adj {ω : ConfigSpace (Sym2 (Site d))}
    {S : Set (Site d)} {o a b : Site d} (hoS : o ∈ S) (hab : ¬ (hypercubicLattice d).Adj a b) :
    clusterWithin d (setOpen s(a, b) ω) S o ⊆ clusterWithin d (setClosed s(a, b) ω) S o := by
  refine tmb_clusterWithin_subset_of_closed ⟨hoS, hoS, connectedWithin_refl _ S ⟨o, hoS⟩⟩ ?_
  intro u hu v hv huv
  by_cases he : s(u, v) = s(a, b)
  · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd huv.1 hab
    · exact absurd huv.1.symm hab
  · exact clusterWithin_closed hu hv (tmb_isOpenEdge_of_ne huv he)

/-- **Opening a separating edge glues on one off-cluster piece.** If `a ∈ K` and `b ∉ K`, where
`K` is the cluster of `o` inside `S` with `{a, b}` closed, then after opening `{a, b}` the cluster
lies in `K ∪ C_{S \ K}(b)`. -/
theorem tmb_cluster_setOpen_subset_union {ω : ConfigSpace (Sym2 (Site d))} {S : Set (Site d)}
    {o a b : Site d} (hoS : o ∈ S)
    (ha : a ∈ clusterWithin d (setClosed s(a, b) ω) S o)
    (hb : b ∉ clusterWithin d (setClosed s(a, b) ω) S o) :
    clusterWithin d (setOpen s(a, b) ω) S o ⊆
      clusterWithin d (setClosed s(a, b) ω) S o ∪
        clusterWithin d (setClosed s(a, b) ω)
          (S \ clusterWithin d (setClosed s(a, b) ω) S o) b := by
  set K := clusterWithin d (setClosed s(a, b) ω) S o
  refine tmb_clusterWithin_subset_of_closed
    (Or.inl ⟨hoS, hoS, connectedWithin_refl _ S ⟨o, hoS⟩⟩) ?_
  intro u hu v hv huv
  rcases hu with hu | hu
  · by_cases he : s(u, v) = s(a, b)
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hvD : v ∈ S \ K := ⟨hv, hb⟩
        exact Set.mem_union_right _ ⟨hvD, hvD, connectedWithin_refl _ _ ⟨v, hvD⟩⟩
      · exact absurd hu hb
    · exact Or.inl (clusterWithin_closed hu hv (tmb_isOpenEdge_of_ne huv he))
  · by_cases hvK : v ∈ K
    · exact Or.inl hvK
    · have huK : u ∉ K := hu.1.2
      have he : s(u, v) ≠ s(a, b) := by
        intro he
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huK ha
        · exact hvK ha
      exact Or.inr (clusterWithin_closed hu ⟨hv, hvK⟩ (tmb_isOpenEdge_of_ne huv he))

/-- **Pivotal edges separate the cluster.** If opening `{a, b}` grows the cluster of `o` inside
`S`, then `{a, b}` is a lattice edge with one endpoint `x` in the closed cluster `K` and the other
`y` outside it, and the opened cluster lies in `K ∪ C_{S \ K}(y)`. -/
theorem tmb_exists_separating {ω : ConfigSpace (Sym2 (Site d))} {S : Set (Site d)}
    {o a b : Site d} (hoS : o ∈ S)
    (hgrow : ¬ clusterWithin d (setOpen s(a, b) ω) S o ⊆
      clusterWithin d (setClosed s(a, b) ω) S o) :
    ∃ q ∈ ({(a, b), (b, a)} : Finset (Site d × Site d)), (hypercubicLattice d).Adj q.1 q.2 ∧
      q.1 ∈ clusterWithin d (setClosed s(a, b) ω) S o ∧
      q.2 ∉ clusterWithin d (setClosed s(a, b) ω) S o ∧
      clusterWithin d (setOpen s(a, b) ω) S o ⊆
        clusterWithin d (setClosed s(a, b) ω) S o ∪
          clusterWithin d (setClosed s(a, b) ω)
            (S \ clusterWithin d (setClosed s(a, b) ω) S o) q.2 := by
  classical
  set K := clusterWithin d (setClosed s(a, b) ω) S o
  have hadj : (hypercubicLattice d).Adj a b := by
    by_contra h; exact hgrow (tmb_cluster_setOpen_subset_of_not_adj hoS h)
  have hne : ¬ (a ∈ K ↔ b ∈ K) := fun h => hgrow (tmb_cluster_setOpen_subset_of_iff hoS h)
  by_cases ha : a ∈ K
  · have hb : b ∉ K := fun hb => hne ⟨fun _ => hb, fun _ => ha⟩
    exact ⟨(a, b), by simp, hadj, ha, hb, tmb_cluster_setOpen_subset_union hoS ha hb⟩
  · have hb : b ∈ K := by by_contra hb; exact hne ⟨fun h => absurd h ha, fun h => absurd h hb⟩
    have hsw : s(a, b) = s(b, a) := Sym2.eq_swap
    refine ⟨(b, a), by simp, hadj.symm, hb, ha, ?_⟩
    have := tmb_cluster_setOpen_subset_union (ω := ω) hoS (a := b) (b := a)
      (by rw [← hsw]; exact hb) (by rw [← hsw]; exact ha)
    rw [← hsw] at this
    exact this

/-! ## C. Cluster-size events on a finite set -/

/-- The event `{|C_S(0)| ≥ j}` that the cluster of the origin inside `S` has at least `j` sites. -/
def tmb_tailEvent (d : ℕ) (S : Set (Site d)) (j : ℕ) : Set (ConfigSpace (Sym2 (Site d))) :=
  {ω | j ≤ (clusterWithin d ω S (origin d)).ncard}

theorem tmb_clusterWithin_finite (ω : ConfigSpace (Sym2 (Site d))) (S : Finset (Site d))
    (o : Site d) : (clusterWithin d ω (S : Set (Site d)) o).Finite :=
  S.finite_toSet.subset (tmb_clusterWithin_subset _ _ _)

theorem tmb_tailEvent_isIncreasing (S : Finset (Site d)) (j : ℕ) :
    IsIncreasing (tmb_tailEvent d (S : Set (Site d)) j) := by
  intro ω ω' hle hω
  exact le_trans hω (Set.ncard_le_ncard (tmb_clusterWithin_mono hle _ _)
    (tmb_clusterWithin_finite ω' S _))

theorem tmb_tailEvent_congr (S : Finset (Site d)) (j : ℕ) {ω ω' : ConfigSpace (Sym2 (Site d))}
    (h : ∀ e ∈ (edgesWithinFinset S : Set (Sym2 (Site d))), ω e = ω' e) :
    ω ∈ tmb_tailEvent d (S : Set (Site d)) j ↔ ω' ∈ tmb_tailEvent d (S : Set (Site d)) j := by
  simp only [tmb_tailEvent, Set.mem_ofPred_eq, tmb_clusterWithin_congr S _ h]

theorem tmb_tailEvent_dependsOn (S : Finset (Site d)) (j : ℕ) :
    _root_.DependsOn ((tmb_tailEvent d (S : Set (Site d)) j).indicator (fun _ => (1 : ℝ)))
      (edgesWithinFinset S : Set (Sym2 (Site d))) := by
  intro ω ω' h
  have hiff := tmb_tailEvent_congr S j (fun e he => h e he)
  by_cases hω : ω ∈ tmb_tailEvent d (S : Set (Site d)) j
  · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (hiff.mp hω)]
  · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem (fun hc => hω (hiff.mpr hc))]

/-- **A pivotal edge for `{|C| ≥ j}`.** If `{a, b}` is pivotal for `{|C_S(0)| ≥ j}`, then it is a
lattice edge with one endpoint `x` in the closed cluster `K` and the other `y` outside it,
`|K| < j`, and `j ≤ |K| + |C_{S \ K}(y)|`. -/
theorem tmb_pivotal_tail (S : Finset (Site d)) (hoS : origin d ∈ (S : Set (Site d)))
    (a b : Site d) (j : ℕ) {ω : ConfigSpace (Sym2 (Site d))}
    (hpiv : IsPivotal s(a, b) (tmb_tailEvent d (S : Set (Site d)) j) ω) :
    ∃ q ∈ ({(a, b), (b, a)} : Finset (Site d × Site d)), (hypercubicLattice d).Adj q.1 q.2 ∧
      q.1 ∈ clusterWithin d (setClosed s(a, b) ω) S (origin d) ∧
      q.2 ∉ clusterWithin d (setClosed s(a, b) ω) S (origin d) ∧
      (clusterWithin d (setClosed s(a, b) ω) S (origin d)).ncard < j ∧
      j ≤ (clusterWithin d (setClosed s(a, b) ω) S (origin d)).ncard +
        (clusterWithin d (setClosed s(a, b) ω)
          ((S : Set (Site d)) \ clusterWithin d (setClosed s(a, b) ω) S (origin d)) q.2).ncard := by
  set K := clusterWithin d (setClosed s(a, b) ω) S (origin d)
  rw [isPivotal_iff_of_isIncreasing (tmb_tailEvent_isIncreasing S j)] at hpiv
  obtain ⟨hcl, hop⟩ := hpiv
  simp only [tmb_tailEvent, Set.mem_ofPred_eq, not_le] at hcl hop
  have hcl' : K.ncard < j := hcl
  have hgrow : ¬ clusterWithin d (setOpen s(a, b) ω) S (origin d) ⊆ K := by
    intro hsub
    have := Set.ncard_le_ncard hsub (tmb_clusterWithin_finite _ S _)
    omega
  obtain ⟨q, hq, hadj, hq1, hq2, hsub⟩ := tmb_exists_separating hoS hgrow
  refine ⟨q, hq, hadj, hq1, hq2, hcl', ?_⟩
  have hfin : (K ∪ clusterWithin d (setClosed s(a, b) ω) ((S : Set (Site d)) \ K) q.2).Finite :=
    S.finite_toSet.subset (Set.union_subset (tmb_clusterWithin_subset _ _ _)
      ((tmb_clusterWithin_subset _ _ _).trans Set.sdiff_subset))
  exact hop.trans ((Set.ncard_le_ncard hsub hfin).trans (Set.ncard_union_le _ _))

/-! ## D. Conditioning on the cluster -/

/-- **Translation invariance of the cluster-size tail.** -/
theorem tmb_tail_translate (p : ℝ≥0) (hp : p ≤ 1) (y : Site d) (j : ℕ∞) :
    (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real {ω | j ≤ (cluster d ω y).encard} =
      (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        {ω | j ≤ (cluster d ω (origin d)).encard} := by
  set g : Multiplicative (Site d) := Multiplicative.ofAdd (-y)
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) p hp
  have hpres : MeasurePreserving (ConfigSpace.shift g) μ μ :=
    bernoulli_translationInvariant (G := Multiplicative (Site d)) p hp g
  set eqv := MeasurableEquiv.piCongrLeft (fun _ : Sym2 (Site d) => Bool)
    (MulAction.toPerm (β := Sym2 (Site d)) g)
  have hcoe : (eqv : ConfigSpace (Sym2 (Site d)) → ConfigSpace (Sym2 (Site d))) =
      ConfigSpace.shift g := by
    rw [shift_eq_piCongrLeft]; rfl
  have hgy : g • y = origin d := by funext i; change -y i + y i = (0 : ℤ); ring
  have hset : {ω : ConfigSpace (Sym2 (Site d)) | j ≤ (cluster d ω y).encard} =
      ConfigSpace.shift g ⁻¹' {ω | j ≤ (cluster d ω (origin d)).encard} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [← hgy, cluster_shift, (MulAction.injective g).encard_image]
  have hpres' : MeasurePreserving eqv μ μ := hcoe ▸ hpres
  rw [hset, ← hcoe]
  simp only [Measure.real]
  rw [hpres'.measure_preimage_equiv]

/-- **Off-cluster pieces are no larger than full clusters.** For any finite `R`,
`ℙ_t(|C_R(y)| ≥ j) ≤ ℙ_t(|C(0)| ≥ j)`. -/
theorem tmb_offTail_le {t : ℝ} (ht' : t.toNNReal ≤ 1) (R : Finset (Site d)) (y : Site d)
    (j : ℕ) :
    (bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht').real
        {ω | j ≤ (clusterWithin d ω (R : Set (Site d)) y).ncard} ≤ tbd_tail d t j := by
  unfold tbd_tail
  simp only [ht', ↓reduceDIte]
  rw [← tmb_tail_translate _ ht' y]
  refine measureReal_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hsub : clusterWithin d ω (R : Set (Site d)) y ⊆ cluster d ω y := by
    rintro z ⟨hz, hy, hc⟩
    exact hc.connected
  calc (j : ℕ∞) ≤ ((clusterWithin d ω (R : Set (Site d)) y).ncard : ℕ∞) := by exact_mod_cast hω
    _ = (clusterWithin d ω (R : Set (Site d)) y).encard :=
        (tmb_clusterWithin_finite ω R y).cast_ncard_eq
    _ ≤ (cluster d ω y).encard := Set.encard_le_encard hsub

/-- Pivotality of `e` for `{|C_S(0)| ≥ j}` depends only on the edges of `S` other than `e`. -/
theorem tmb_pivotal_dependsOn (S : Finset (Site d)) (j : ℕ) (e : Sym2 (Site d)) :
    _root_.DependsOn ({ω | IsPivotal e (tmb_tailEvent d (S : Set (Site d)) j) ω}.indicator
      (fun _ => (1 : ℝ))) ((((edgesWithinFinset S).erase e : Finset (Sym2 (Site d))) :
        Set (Sym2 (Site d)))) := by
  intro ω ω' h
  have hag : ∀ f : Bool, ∀ e' ∈ (edgesWithinFinset S : Set (Sym2 (Site d))),
      Function.update ω e f e' = Function.update ω' e f e' := by
    intro f e' he'
    by_cases hee : e' = e
    · subst hee; simp
    · rw [Function.update_of_ne hee, Function.update_of_ne hee]
      exact h e' (by simpa [hee] using he')
  have hiff : IsPivotal e (tmb_tailEvent d (S : Set (Site d)) j) ω ↔
      IsPivotal e (tmb_tailEvent d (S : Set (Site d)) j) ω' := by
    unfold IsPivotal setOpen setClosed
    rw [tmb_tailEvent_congr S j (hag true), tmb_tailEvent_congr S j (hag false)]
  by_cases hω : ω ∈ {ω | IsPivotal e (tmb_tailEvent d (S : Set (Site d)) j) ω}
  · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (show ω' ∈ _ from hiff.mp hω)]
  · rw [Set.indicator_of_notMem hω,
      Set.indicator_of_notMem (show ω' ∉ {ω | IsPivotal e _ ω} from fun hc => hω (hiff.mpr hc))]

/-- `(1 - t) ℙ_t(e pivotal) = ℙ_t(e pivotal, e closed)`. -/
theorem tmb_pivotal_closed_factor {t : ℝ} (ht0 : 0 ≤ t) (ht' : t.toNNReal ≤ 1)
    (S : Finset (Site d)) (j : ℕ) (e : Sym2 (Site d)) :
    (1 - t) * (bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht').real
        {ω | IsPivotal e (tmb_tailEvent d (S : Set (Site d)) j) ω} =
      (bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht').real
        ({ω | IsPivotal e (tmb_tailEvent d (S : Set (Site d)) j) ω} ∩ {ω | ω e = false}) := by
  classical
  have hdisj : Disjoint ((edgesWithinFinset S).erase e) ({e} : Finset (Sym2 (Site d))) := by
    rw [Finset.disjoint_singleton_right]; exact Finset.notMem_erase e _
  rw [indep_cylinder_inf _ ht' _ _ ((edgesWithinFinset S).erase e) ({e} : Finset (Sym2 (Site d)))
      hdisj (tmb_pivotal_dependsOn S j e) (by simpa using coord_false_dependsOn e),
    coord_false_prob, Real.coe_toNNReal _ ht0, mul_comm]

open scoped Classical in
/-- **Covering the pivotal event by cluster events.** With `e = {a, b}` closed, pivotality for
`{|C_S(0)| ≥ j}` forces the cluster to be some `K ⊆ S` separating the endpoints, with
`|K| < j` and an off-cluster piece of size `≥ j - |K|` at the outer endpoint. -/
theorem tmb_pivotal_closed_subset (S : Finset (Site d)) (hoS : origin d ∈ (S : Set (Site d)))
    (a b : Site d) (j : ℕ) :
    {ω | IsPivotal s(a, b) (tmb_tailEvent d (S : Set (Site d)) j) ω} ∩ {ω | ω s(a, b) = false} ⊆
      ⋃ q ∈ ({(a, b), (b, a)} : Finset (Site d × Site d)), ⋃ K ∈ S.powerset,
        (if (hypercubicLattice d).Adj q.1 q.2 ∧ q.1 ∈ K ∧ q.2 ∉ K ∧ K.card < j then
          clusterEvent d (S : Set (Site d)) (origin d) (K : Set (Site d)) ∩
            {ω | j - K.card ≤
              (clusterWithin d ω ((S \ K : Finset (Site d)) : Set (Site d)) q.2).ncard}
        else ∅) := by
  rintro ω ⟨hpiv, hcl⟩
  have hω : setClosed s(a, b) ω = ω := Function.update_eq_self_iff.mpr hcl.symm
  obtain ⟨q, hq, hadj, h1, h2, hlt, hle⟩ := tmb_pivotal_tail S hoS a b j hpiv
  rw [hω] at h1 h2 hlt hle
  set K0 := clusterWithin d ω (S : Set (Site d)) (origin d)
  set Kf := S.filter (· ∈ K0)
  have hKf : (Kf : Set (Site d)) = K0 := by
    ext z
    simp only [Kf, Finset.coe_filter, Set.mem_ofPred_eq]
    exact ⟨fun h => h.2, fun h => ⟨tmb_clusterWithin_subset _ _ _ h, h⟩⟩
  have hcard : Kf.card = K0.ncard := by rw [← Set.ncard_coe_finset, hKf]
  simp only [Set.mem_iUnion]
  refine ⟨q, hq, Kf, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
  have hcond : (hypercubicLattice d).Adj q.1 q.2 ∧ q.1 ∈ Kf ∧ q.2 ∉ Kf ∧ Kf.card < j := by
    refine ⟨hadj, ?_, ?_, by rw [hcard]; exact hlt⟩
    · rw [← Finset.mem_coe, hKf]; exact h1
    · rw [← Finset.mem_coe, hKf]; exact h2
  simp only [hcond]
  refine ⟨show clusterWithin d ω (S : Set (Site d)) (origin d) = (Kf : Set (Site d)) from hKf.symm,
    ?_⟩
  simp only [Set.mem_ofPred_eq]
  rw [Finset.coe_sdiff, hKf, hcard]
  omega

/-- Edges inside `S \ K` are not incident to `K`. -/
theorem tmb_disjoint_incident_sdiff (K S : Finset (Site d)) :
    Disjoint (incidentWithinFinset K S) (edgesWithinFinset (S \ K)) := by
  classical
  rw [Finset.disjoint_left]
  intro e he he'
  obtain ⟨x, hx, y, _, rfl⟩ := mem_incidentWithinFinset.mp he
  obtain ⟨u, hu, v, hv, huv⟩ := mem_edgesWithinFinset.mp he'
  rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (Finset.mem_sdiff.mp hu).2 hx
  · exact (Finset.mem_sdiff.mp hv).2 hx

/-- The off-cluster size event depends only on the edges inside `S \ K`. -/
theorem tmb_offTail_dependsOn (R : Finset (Site d)) (y : Site d) (m : ℕ) :
    _root_.DependsOn ({ω | m ≤ (clusterWithin d ω (R : Set (Site d)) y).ncard}.indicator
      (fun _ => (1 : ℝ))) (edgesWithinFinset R : Set (Sym2 (Site d))) := by
  intro ω ω' h
  have hiff : (ω ∈ {ω | m ≤ (clusterWithin d ω (R : Set (Site d)) y).ncard}) ↔
      (ω' ∈ {ω | m ≤ (clusterWithin d ω (R : Set (Site d)) y).ncard}) := by
    simp only [Set.mem_ofPred_eq, tmb_clusterWithin_congr R y (fun e he => h e he)]
  by_cases hω : ω ∈ {ω | m ≤ (clusterWithin d ω (R : Set (Site d)) y).ncard}
  · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (hiff.mp hω)]
  · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem (fun hc => hω (hiff.mpr hc))]

open scoped Classical in
/-- **The conditioning bound for one edge.** For `e = {a, b}`,
`(1 - t) ℙ_t(e pivotal for |C_S(0)| ≥ j) ≤ ∑_{(x,y)} ∑_{K} ℙ_t(C_S(0) = K) ℙ_t(|C(0)| ≥ j - |K|)`,
the sum over orientations `(x, y)` of `e` that are lattice edges and sets `K ⊆ S` with `x ∈ K`,
`y ∉ K`, `|K| < j`. -/
theorem tmb_pivotal_le {t : ℝ} (ht0 : 0 ≤ t) (ht' : t.toNNReal ≤ 1) (S : Finset (Site d))
    (hoS : origin d ∈ (S : Set (Site d))) (a b : Site d) (j : ℕ) :
    (1 - t) * (bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht').real
        {ω | IsPivotal s(a, b) (tmb_tailEvent d (S : Set (Site d)) j) ω} ≤
      ∑ q ∈ ({(a, b), (b, a)} : Finset (Site d × Site d)), ∑ K ∈ S.powerset,
        (if (hypercubicLattice d).Adj q.1 q.2 ∧ q.1 ∈ K ∧ q.2 ∉ K ∧ K.card < j then
          (bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht').real
              (clusterEvent d (S : Set (Site d)) (origin d) (K : Set (Site d))) *
            tbd_tail d t (j - K.card)
        else 0) := by
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht'
  rw [tmb_pivotal_closed_factor ht0 ht' S j]
  refine (measureReal_mono (tmb_pivotal_closed_subset S hoS a b j) (measure_ne_top _ _)).trans ?_
  refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun K _ => ?_)
  split_ifs with hc
  · rw [exploration_decomposition _ ht' S (origin d) hoS K _ (edgesWithinFinset (S \ K))
      (tmb_disjoint_incident_sdiff K S) (tmb_offTail_dependsOn _ _ _)]
    exact mul_le_mul_of_nonneg_left (tmb_offTail_le ht' _ _ _) measureReal_nonneg
  · simp

/-! ## E. Summing the conditioning bound -/

/-- Shifting a nonnegative sum: `∑_{k < N, k ≥ c} F(k - c) ≤ ∑_{j < N} F(j)`. -/
theorem tmb_sum_shift_le (N c : ℕ) (F : ℕ → ℝ) (hF : ∀ j, 0 ≤ F j) :
    ∑ k ∈ Finset.range N, (if c ≤ k then F (k - c) else 0) ≤ ∑ j ∈ Finset.range N, F j := by
  rw [← Finset.sum_filter]
  have hinj : Set.InjOn (fun k => k - c) ((Finset.range N).filter (fun k => c ≤ k) : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hk₁ hk₂
    simp only at heq
    omega
  rw [← Finset.sum_image (f := F) (fun k₁ hk₁ k₂ hk₂ heq => hinj hk₁ hk₂ heq)]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hF j)
  intro j hj
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
  simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
  omega

/-- **The ghost-weight sum.** `∑_{k < N, k ≥ c} (1 - e^{-h}) e^{-hk} ℙ_t(|C| ≥ k + 1 - c)
≤ e^{-hc} M(t, h)`. -/
theorem tmb_weight_tail_le (t : ℝ) {h : ℝ} (hh : 0 < h) (N c : ℕ) :
    ∑ k ∈ Finset.range N, (1 - Real.exp (-h)) * Real.exp (-h) ^ k *
        (if c < k + 1 then tbd_tail d t (k + 1 - c) else 0) ≤
      Real.exp (-h) ^ c * tmg_mag d t h := by
  have hterm : ∀ k ∈ Finset.range N, (1 - Real.exp (-h)) * Real.exp (-h) ^ k *
      (if c < k + 1 then tbd_tail d t (k + 1 - c) else 0) =
      Real.exp (-h) ^ c * (if c ≤ k then (1 - Real.exp (-h)) * Real.exp (-h) ^ (k - c) *
        tbd_tail d t (k - c + 1) else 0) := by
    intro k _
    by_cases hck : c ≤ k
    · have hck' : c < k + 1 := by omega
      simp only [hck, hck', ite_true]
      rw [show k + 1 - c = k - c + 1 by omega]
      conv_lhs => rw [show k = c + (k - c) by omega, pow_add]
      rw [show c + (k - c) - c = k - c by omega]
      ring
    · have hck' : ¬ c < k + 1 := by omega
      simp only [hck, hck', ite_false]
      ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Real.exp_pos _).le _)
  refine (tmb_sum_shift_le N c (fun j => (1 - Real.exp (-h)) * Real.exp (-h) ^ j *
    tbd_tail d t (j + 1)) (fun j => mul_nonneg (tmg_weight_nonneg hh j)
      (tbd_tail_nonneg d t _))).trans ?_
  exact (tmg_summable d t hh).sum_le_tsum _
    (fun j _ => mul_nonneg (tmg_weight_nonneg hh j) (tbd_tail_nonneg d t _))

open scoped Classical in
/-- **The lattice degree, summed over clusters.** For `Y ≥ 0`,
`∑_{(a,b) ∈ S²} ∑_{K ⊆ S} [a ~ b, a ∈ K] Y_K ≤ 2d ∑_{K ⊆ S} |K| Y_K`. -/
theorem tmb_sum_adj_cluster_le (S : Finset (Site d)) (Y : Finset (Site d) → ℝ)
    (hY : ∀ K, 0 ≤ Y K) :
    ∑ q ∈ S ×ˢ S, ∑ K ∈ S.powerset,
        (if (hypercubicLattice d).Adj q.1 q.2 ∧ q.1 ∈ K then Y K else 0) ≤
      2 * d * ∑ K ∈ S.powerset, (K.card : ℝ) * Y K := by
  set Z : Site d → ℝ := fun a => ∑ K ∈ S.powerset, (if a ∈ K then Y K else 0)
  have hZ : ∀ a, 0 ≤ Z a := fun a => Finset.sum_nonneg fun K _ => by split_ifs <;> simp [hY]
  have hsplit : ∀ q : Site d × Site d, ∑ K ∈ S.powerset,
      (if (hypercubicLattice d).Adj q.1 q.2 ∧ q.1 ∈ K then Y K else 0) =
      if (hypercubicLattice d).Adj q.1 q.2 then Z q.1 else 0 := by
    intro q
    by_cases hq : (hypercubicLattice d).Adj q.1 q.2
    · simp only [hq, true_and, ite_true, Z]
    · simp only [hq, false_and, ite_false, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl fun q _ => hsplit q, Finset.sum_product]
  calc ∑ a ∈ S, ∑ b ∈ S, (if (hypercubicLattice d).Adj a b then Z a else 0)
      ≤ ∑ a ∈ S, ∑ _s : Fin d × Bool, Z a :=
        Finset.sum_le_sum fun a _ => tbr_sum_adj_le S a (fun _ => Z a) (fun _ => hZ a)
    _ = 2 * d * ∑ a ∈ S, Z a := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_bool, nsmul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        push_cast; ring
    _ = 2 * d * ∑ K ∈ S.powerset, (K.card : ℝ) * Y K := by
        congr 1
        simp only [Z]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun K hK => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 2
        rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hK)]

open scoped Classical in
/-- **One cluster, one oriented edge.** Summed over the ghost weights, the conditioning terms of
a fixed `(x, y)` and `K` are at most `[x ~ y, x ∈ K] ℙ_t(C = K) e^{-h|K|} M(t, h)`. -/
theorem tmb_inner_le (t : ℝ) {h : ℝ} (hh : 0 < h) (N : ℕ) (q : Site d × Site d)
    (K : Finset (Site d)) {X : ℝ} (hX : 0 ≤ X) :
    ∑ k ∈ Finset.range N, (1 - Real.exp (-h)) * Real.exp (-h) ^ k *
        (if (hypercubicLattice d).Adj q.1 q.2 ∧ q.1 ∈ K ∧ q.2 ∉ K ∧ K.card < k + 1 then
          X * tbd_tail d t (k + 1 - K.card) else 0) ≤
      if (hypercubicLattice d).Adj q.1 q.2 ∧ q.1 ∈ K then
        X * (Real.exp (-h) ^ K.card * tmg_mag d t h) else 0 := by
  by_cases hA : (hypercubicLattice d).Adj q.1 q.2 ∧ q.1 ∈ K
  · simp only [hA, true_and, ite_true]
    calc ∑ k ∈ Finset.range N, (1 - Real.exp (-h)) * Real.exp (-h) ^ k *
          (if q.2 ∉ K ∧ K.card < k + 1 then X * tbd_tail d t (k + 1 - K.card) else 0)
        ≤ ∑ k ∈ Finset.range N, X * ((1 - Real.exp (-h)) * Real.exp (-h) ^ k *
          (if K.card < k + 1 then tbd_tail d t (k + 1 - K.card) else 0)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          by_cases h1 : q.2 ∉ K ∧ K.card < k + 1
          · simp only [h1, not_false_eq_true, and_self, ite_true]; exact le_of_eq (by ring)
          · simp only [h1, ite_false, mul_zero]
            refine mul_nonneg hX (mul_nonneg (tmg_weight_nonneg hh k) ?_)
            split_ifs
            · exact tbd_tail_nonneg d t _
            · exact le_rfl
      _ = X * ∑ k ∈ Finset.range N, (1 - Real.exp (-h)) * Real.exp (-h) ^ k *
          (if K.card < k + 1 then tbd_tail d t (k + 1 - K.card) else 0) := by
          rw [Finset.mul_sum]
      _ ≤ X * (Real.exp (-h) ^ K.card * tmg_mag d t h) :=
          mul_le_mul_of_nonneg_left (tmb_weight_tail_le t hh N K.card) hX
  · simp only [hA, ite_false]
    refine Finset.sum_nonpos fun k _ => ?_
    have : ¬ ((hypercubicLattice d).Adj q.1 q.2 ∧ q.1 ∈ K ∧ q.2 ∉ K ∧ K.card < k + 1) :=
      fun h' => hA ⟨h'.1, h'.2.1⟩
    simp only [this, ite_false, mul_zero, le_refl]

/-! ## F. The box magnetization and the first Aizenman–Barsky inequality -/

/-- The **magnetization of the box** `Λ_n`:
`M_n(t, h) = ∑_{k < |Λ_n|} (1 - e^{-h}) e^{-hk} ℙ_t(|C_{Λ_n}(0)| ≥ k + 1)`, that is
`M_n(t, h) = 𝔼_t[1 - e^{-h |C_{Λ_n}(0)|}]`,
written as a polynomial in `t` (the finite weights of the projected events). -/
noncomputable def tmb_magBox (d n : ℕ) (t h : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (boxFinset d n).card, (1 - Real.exp (-h)) * Real.exp (-h) ^ k *
    prob t ((edgesWithinFinset (boxFinset d n)).restrict ''
      tmb_tailEvent d (boxFinset d n : Set (Site d)) (k + 1))

/-- The **field derivative of the box magnetization**:
`H_n(t, h) = ∑_{K ⊆ Λ_n} |K| e^{-h|K|} ℙ_t(C_{Λ_n}(0) = K)`, that is
`H_n(t, h) = 𝔼_t[|C_{Λ_n}(0)| e^{-h |C_{Λ_n}(0)|}]`. -/
noncomputable def tmb_magBoxH (d n : ℕ) (t h : ℝ) : ℝ :=
  ∑ K ∈ (boxFinset d n).powerset, (K.card : ℝ) * Real.exp (-h) ^ K.card *
    prob t ((edgesWithinFinset (boxFinset d n)).restrict ''
      clusterEvent d (boxFinset d n : Set (Site d)) (origin d) (K : Set (Site d)))

theorem tmb_origin_mem_boxFinset (n : ℕ) : origin d ∈ ((boxFinset d n : Finset (Site d)) :
    Set (Site d)) := by
  rw [Finset.mem_coe, mem_boxFinset]; exact origin_mem_box' n

/-- The cluster event `{C_S(0) = K}` for `K ⊆ S` depends only on the edges inside `S`. -/
theorem tmb_clusterEvent_dependsOn (S : Finset (Site d)) (hoS : origin d ∈ (S : Set (Site d)))
    {K : Finset (Site d)} (hK : K ⊆ S) :
    _root_.DependsOn ((clusterEvent d (S : Set (Site d)) (origin d) (K : Set (Site d))).indicator
      (fun _ => (1 : ℝ))) (edgesWithinFinset S : Set (Sym2 (Site d))) := by
  refine (clusterEvent_dependsOn hoS).mono ?_
  intro e he
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_incidentWithinFinset.mp he
  exact mem_edgesWithinFinset.mpr ⟨x, hK hx, y, hy, rfl⟩

/-- For `t ∈ [0, 1]`, `H_n(t, h)` is `∑_K |K| e^{-h|K|} ℙ_t(C_{Λ_n}(0) = K)`. -/
theorem tmb_magBoxH_eq {t : ℝ} (ht0 : 0 ≤ t) (ht' : t.toNNReal ≤ 1) (n : ℕ) (h : ℝ) :
    tmb_magBoxH d n t h = ∑ K ∈ (boxFinset d n).powerset, (K.card : ℝ) * Real.exp (-h) ^ K.card *
      (bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht').real
        (clusterEvent d (boxFinset d n : Set (Site d)) (origin d) (K : Set (Site d))) := by
  unfold tmb_magBoxH
  refine Finset.sum_congr rfl fun K hK => ?_
  rw [realProb_cylinder_eq_prob t.toNNReal ht' _ _ (tmb_clusterEvent_dependsOn _
    (tmb_origin_mem_boxFinset n) (Finset.mem_powerset.mp hK)), Real.coe_toNNReal _ ht0]

/-- **Russo's formula for the box magnetization.** -/
theorem tmb_hasDerivAt_magBox (n : ℕ) (t h : ℝ) :
    HasDerivAt (fun t => tmb_magBox d n t h)
      (∑ k ∈ Finset.range (boxFinset d n).card, (1 - Real.exp (-h)) * Real.exp (-h) ^ k *
        ∑ e : ↥(edgesWithinFinset (boxFinset d n)),
          pivotalProb t ((edgesWithinFinset (boxFinset d n)).restrict ''
            tmb_tailEvent d (boxFinset d n : Set (Site d)) (k + 1)) e) t := by
  unfold tmb_magBox
  exact HasDerivAt.fun_sum fun k _ => (hasDerivAt_realProb_cylinder_pivotal _
    (tmb_tailEvent_isIncreasing _ _) _ t).const_mul _

/-- `M_n` is differentiable in `t`. -/
theorem tmb_differentiable_magBox (n : ℕ) (h : ℝ) :
    Differentiable ℝ (fun t => tmb_magBox d n t h) := fun t =>
  (tmb_hasDerivAt_magBox n t h).differentiableAt

open scoped Classical in
/-- **The first Aizenman–Barsky inequality on the box.** For `t ∈ [0, 1]` and `h > 0`,
`(1 - t) ∂M_n/∂t (t, h) ≤ 2d M(t, h) H_n(t, h)`, where `M` is the infinite-volume
magnetization and `H_n = ∂M_n/∂h`. Russo's formula writes `∂M_n/∂t` as a ghost-weighted sum of
pivotal probabilities; conditioning on the closed cluster `K` of the origin, the far side of a
pivotal edge `{x, y}` is an off-cluster cluster, independent of `{C = K}` and stochastically
smaller than `C(0)`, so it contributes at most `e^{-h|K|} M(t, h)`; the closed edge costs the
factor `1 - t`, and the lattice degree gives `2d`. -/
theorem tmb_deriv_magBox_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {h : ℝ} (hh : 0 < h)
    (n : ℕ) :
    (1 - t) * (∑ k ∈ Finset.range (boxFinset d n).card, (1 - Real.exp (-h)) * Real.exp (-h) ^ k *
        ∑ e : ↥(edgesWithinFinset (boxFinset d n)),
          pivotalProb t ((edgesWithinFinset (boxFinset d n)).restrict ''
            tmb_tailEvent d (boxFinset d n : Set (Site d)) (k + 1)) e) ≤
      2 * d * tmg_mag d t h * tmb_magBoxH d n t h := by
  have ht' : t.toNNReal ≤ 1 := by rwa [Real.toNNReal_le_one]
  set S := boxFinset d n
  set F := edgesWithinFinset S
  set N := S.card
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht'
  set T : ℕ → Set (ConfigSpace (Sym2 (Site d))) := fun j => tmb_tailEvent d (S : Set (Site d)) j
  set w : ℕ → ℝ := fun k => (1 - Real.exp (-h)) * Real.exp (-h) ^ k
  set M := tmg_mag d t h
  have hM : 0 ≤ M := tmg_mag_nonneg d t hh
  have hoS : origin d ∈ (S : Set (Site d)) := tmb_origin_mem_boxFinset n
  set g : ℕ → Site d × Site d → ℝ := fun k q => ∑ K ∈ S.powerset,
    (if (hypercubicLattice d).Adj q.1 q.2 ∧ q.1 ∈ K ∧ q.2 ∉ K ∧ K.card < k + 1 then
      μ.real (clusterEvent d (S : Set (Site d)) (origin d) (K : Set (Site d))) *
        tbd_tail d t (k + 1 - K.card) else 0)
  have hg : ∀ k q, 0 ≤ g k q := fun k q => Finset.sum_nonneg fun K _ => by
    split_ifs
    · exact mul_nonneg measureReal_nonneg (tbd_tail_nonneg d t _)
    · exact le_rfl
  have hpiv : ∀ k, ∑ e : ↥F, pivotalProb t (F.restrict '' T (k + 1)) e =
      ∑ e ∈ F, μ.real {ω | IsPivotal e (T (k + 1)) ω} := by
    intro k
    rw [← Finset.sum_coe_sort F]
    refine Finset.sum_congr rfl fun e _ => ?_
    have := tbr_pivotalProb_eq t.toNNReal ht' (T (k + 1)) F
      (tmb_tailEvent_dependsOn S (k + 1)) e.2
    rwa [Real.coe_toNNReal _ ht0] at this
  have hedge : ∀ k, (1 - t) * ∑ e ∈ F, μ.real {ω | IsPivotal e (T (k + 1)) ω} ≤
      ∑ q ∈ S ×ˢ S, g k q := by
    intro k
    have hmaps : ∀ q ∈ S ×ˢ S, (fun q : Site d × Site d => s(q.1, q.2)) q ∈ F :=
      fun q hq => Finset.mem_image_of_mem _ hq
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_edgesWithinFinset.mp he
    have hsub : ({(a, b), (b, a)} : Finset (Site d × Site d)) ⊆
        (S ×ˢ S).filter (fun q => s(q.1, q.2) = s(a, b)) := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · simp [ha, hb]
      · simp [ha, hb]
    exact (tmb_pivotal_le ht0 ht' S hoS a b (k + 1)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => hg k q))
  calc (1 - t) * (∑ k ∈ Finset.range N, w k *
        ∑ e : ↥F, pivotalProb t (F.restrict '' T (k + 1)) e)
      = ∑ k ∈ Finset.range N, w k *
          ((1 - t) * ∑ e ∈ F, μ.real {ω | IsPivotal e (T (k + 1)) ω}) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hpiv k]; ring
    _ ≤ ∑ k ∈ Finset.range N, w k * ∑ q ∈ S ×ˢ S, g k q :=
        Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (hedge k) (tmg_weight_nonneg hh k)
    _ = ∑ q ∈ S ×ˢ S, ∑ K ∈ S.powerset, ∑ k ∈ Finset.range N, w k *
          (if (hypercubicLattice d).Adj q.1 q.2 ∧ q.1 ∈ K ∧ q.2 ∉ K ∧ K.card < k + 1 then
            μ.real (clusterEvent d (S : Set (Site d)) (origin d) (K : Set (Site d))) *
              tbd_tail d t (k + 1 - K.card) else 0) := by
        simp only [g, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_comm]
    _ ≤ ∑ q ∈ S ×ˢ S, ∑ K ∈ S.powerset,
          (if (hypercubicLattice d).Adj q.1 q.2 ∧ q.1 ∈ K then
            μ.real (clusterEvent d (S : Set (Site d)) (origin d) (K : Set (Site d))) *
              (Real.exp (-h) ^ K.card * M) else 0) :=
        Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun K _ =>
          tmb_inner_le t hh N q K measureReal_nonneg
    _ ≤ 2 * d * ∑ K ∈ S.powerset, (K.card : ℝ) *
          (μ.real (clusterEvent d (S : Set (Site d)) (origin d) (K : Set (Site d))) *
            (Real.exp (-h) ^ K.card * M)) :=
        tmb_sum_adj_cluster_le S _ (fun K => mul_nonneg measureReal_nonneg
          (mul_nonneg (pow_nonneg (Real.exp_pos _).le _) hM))
    _ = 2 * d * M * tmb_magBoxH d n t h := by
        rw [tmb_magBoxH_eq ht0 ht' n h, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun K _ => ?_
        ring

/-! ## G. The box magnetization as an expectation, its field derivative and `M_n ≤ M` -/

/-- For `t ∈ [0, 1]`, `M_n(t, h) = ∑_k (1 - e^{-h}) e^{-hk} ℙ_t(|C_{Λ_n}(0)| ≥ k + 1)`. -/
theorem tmb_magBox_eq {t : ℝ} (ht0 : 0 ≤ t) (ht' : t.toNNReal ≤ 1) (n : ℕ) (h : ℝ) :
    tmb_magBox d n t h = ∑ k ∈ Finset.range (boxFinset d n).card,
      (1 - Real.exp (-h)) * Real.exp (-h) ^ k *
        (bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht').real
          (tmb_tailEvent d (boxFinset d n : Set (Site d)) (k + 1)) := by
  unfold tmb_magBox
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [realProb_cylinder_eq_prob t.toNNReal ht' _ _ (tmb_tailEvent_dependsOn _ _),
    Real.coe_toNNReal _ ht0]

/-- `ℙ_t(|C_S(0)| ≥ j) ≤ ℙ_t(|C(0)| ≥ j)`. -/
theorem tmb_tailEvent_le {t : ℝ} (ht' : t.toNNReal ≤ 1) (S : Finset (Site d)) (j : ℕ) :
    (bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht').real
      (tmb_tailEvent d (S : Set (Site d)) j) ≤ tbd_tail d t j :=
  tmb_offTail_le ht' S (origin d) j

/-- **Box magnetization below the infinite-volume one.** `M_n(t, h) ≤ M(t, h)`. -/
theorem tmb_magBox_le_mag {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {h : ℝ} (hh : 0 < h) (n : ℕ) :
    tmb_magBox d n t h ≤ tmg_mag d t h := by
  have ht' : t.toNNReal ≤ 1 := by rwa [Real.toNNReal_le_one]
  rw [tmb_magBox_eq ht0 ht' n h]
  calc _ ≤ ∑ k ∈ Finset.range (boxFinset d n).card,
        (1 - Real.exp (-h)) * Real.exp (-h) ^ k * tbd_tail d t (k + 1) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (tmb_tailEvent_le ht' _ _)
          (tmg_weight_nonneg hh k)
    _ ≤ tmg_mag d t h := (tmg_summable d t hh).sum_le_tsum _
        (fun k _ => mul_nonneg (tmg_weight_nonneg hh k) (tbd_tail_nonneg d t _))

/-- Cluster events of distinct sets are disjoint. -/
theorem tmb_clusterEvent_disjoint (S : Set (Site d)) {K K' : Finset (Site d)} (hKK' : K ≠ K') :
    Disjoint (clusterEvent d S (origin d) (K : Set (Site d)))
      (clusterEvent d S (origin d) (K' : Set (Site d))) := by
  rw [Set.disjoint_left]
  intro ω h1 h2
  exact hKK' (Finset.coe_inj.mp ((show clusterWithin d ω S (origin d) = K from h1).symm.trans h2))

/-- **The tail as a sum over clusters.**
`ℙ_t(|C_S(0)| ≥ j) = ∑_{K ⊆ S, |K| ≥ j} ℙ_t(C_S(0) = K)`. -/
theorem tmb_tailEvent_eq_sum {t : ℝ} (ht' : t.toNNReal ≤ 1) (S : Finset (Site d))
    (hoS : origin d ∈ (S : Set (Site d))) (j : ℕ) :
    (bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht').real
        (tmb_tailEvent d (S : Set (Site d)) j) =
      ∑ K ∈ S.powerset.filter (fun K => j ≤ K.card),
        (bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht').real
          (clusterEvent d (S : Set (Site d)) (origin d) (K : Set (Site d))) := by
  classical
  have hset : tmb_tailEvent d (S : Set (Site d)) j = ⋃ K ∈ S.powerset.filter (fun K => j ≤ K.card),
      clusterEvent d (S : Set (Site d)) (origin d) (K : Set (Site d)) := by
    ext ω
    simp only [tmb_tailEvent, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_powerset, exists_prop]
    constructor
    · intro hj
      set K0 := clusterWithin d ω (S : Set (Site d)) (origin d)
      refine ⟨S.filter (· ∈ K0), ⟨Finset.filter_subset _ _, ?_⟩, ?_⟩
      · have hKf : ((S.filter (· ∈ K0) : Finset (Site d)) : Set (Site d)) = K0 := by
          ext z
          simp only [Finset.coe_filter, Set.mem_ofPred_eq]
          exact ⟨fun h => h.2, fun h => ⟨tmb_clusterWithin_subset _ _ _ h, h⟩⟩
        rw [← Set.ncard_coe_finset, hKf]; exact hj
      · change K0 = _
        ext z
        simp only [Finset.coe_filter, Set.mem_ofPred_eq]
        exact ⟨fun h => ⟨tmb_clusterWithin_subset _ _ _ h, h⟩, fun h => h.2⟩
    · rintro ⟨K, ⟨_, hK⟩, hω⟩
      rw [show clusterWithin d ω (S : Set (Site d)) (origin d) = K from hω,
        Set.ncard_coe_finset]
      exact hK
  rw [hset, measureReal_biUnion_finset]
  · intro K _ K' _ hKK'
    exact tmb_clusterEvent_disjoint _ hKK'
  · intro K hK
    exact measurableSet_of_dependsOn (tmb_clusterEvent_dependsOn S hoS
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hK).1))

/-- The ghost weights below `c ≤ N` sum to `1 - e^{-hc}`. -/
theorem tmb_weight_sum (h : ℝ) {c N : ℕ} (hcN : c ≤ N) :
    ∑ k ∈ Finset.range N, (if k + 1 ≤ c then (1 - Real.exp (-h)) * Real.exp (-h) ^ k else 0) =
      1 - Real.exp (-h) ^ c := by
  rw [← Finset.sum_filter]
  have hf : (Finset.range N).filter (fun k => k + 1 ≤ c) = Finset.range c := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hf, ← geom_sum_mul_neg, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- **`M_n` as an expectation.** For `t ∈ [0, 1]`,
`M_n(t, h) = ∑_{K ⊆ Λ_n} (1 - e^{-h|K|}) ℙ_t(C_{Λ_n}(0) = K) = 𝔼_t[1 - e^{-h |C_{Λ_n}(0)|}]`. -/
theorem tmb_magBox_eq_cluster {t : ℝ} (ht0 : 0 ≤ t) (ht' : t.toNNReal ≤ 1) (n : ℕ) (h : ℝ) :
    tmb_magBox d n t h = ∑ K ∈ (boxFinset d n).powerset, (1 - Real.exp (-h) ^ K.card) *
      (bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht').real
        (clusterEvent d (boxFinset d n : Set (Site d)) (origin d) (K : Set (Site d))) := by
  classical
  rw [tmb_magBox_eq ht0 ht' n h]
  simp only [tmb_tailEvent_eq_sum ht' _ (tmb_origin_mem_boxFinset n), Finset.sum_filter,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun K hK => ?_
  have hcN : K.card ≤ (boxFinset d n).card := Finset.card_le_card (Finset.mem_powerset.mp hK)
  rw [← tmb_weight_sum h hcN, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

/-- **The field derivative.** For `t ∈ [0, 1]`, `∂M_n/∂h (t, h) = H_n(t, h)`. -/
theorem tmb_hasDerivAt_magBox_field {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (n : ℕ) (h : ℝ) :
    HasDerivAt (fun h => tmb_magBox d n t h) (tmb_magBoxH d n t h) h := by
  have ht' : t.toNNReal ≤ 1 := by rwa [Real.toNNReal_le_one]
  have hfun : (fun h => tmb_magBox d n t h) = fun h =>
      ∑ K ∈ (boxFinset d n).powerset, (1 - Real.exp (-h) ^ K.card) *
        (bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht').real
          (clusterEvent d (boxFinset d n : Set (Site d)) (origin d) (K : Set (Site d))) :=
    funext fun h => tmb_magBox_eq_cluster ht0 ht' n h
  rw [hfun, tmb_magBoxH_eq ht0 ht' n h]
  refine HasDerivAt.fun_sum fun K _ => ?_
  have hexp : HasDerivAt (fun h : ℝ => Real.exp (-h)) (-Real.exp (-h)) h := by
    simpa using HasDerivAt.exp (hasDerivAt_neg h)
  have hpow := HasDerivAt.const_sub 1 (HasDerivAt.fun_pow hexp K.card)
  convert HasDerivAt.mul_const hpow
    ((bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht').real
      (clusterEvent d (boxFinset d n : Set (Site d)) (origin d) (K : Set (Site d)))) using 1
  rcases Nat.eq_zero_or_pos K.card with h0 | hpos
  · simp [h0]
  · rw [show Real.exp (-h) ^ K.card = Real.exp (-h) ^ (K.card - 1) * Real.exp (-h) by
      rw [← pow_succ, Nat.sub_add_cancel hpos]]
    ring

/-! ## H. The box limit `M_n → M` -/

/-- Box cluster-size events grow with the box. -/
theorem tmb_tailEvent_box_mono (j : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    tmb_tailEvent d (boxFinset d m : Set (Site d)) j ⊆
      tmb_tailEvent d (boxFinset d n : Set (Site d)) j := by
  intro ω hω
  simp only [tmb_tailEvent, Set.mem_ofPred_eq] at hω ⊢
  refine hω.trans (Set.ncard_le_ncard ?_ (tmb_clusterWithin_finite ω _ _))
  rintro y ⟨hy, ho, hc⟩
  obtain ⟨ho', hy', hc'⟩ := tbr_withinConnEvent_mono (S := (boxFinset d m : Set (Site d)))
    (S' := (boxFinset d n : Set (Site d)))
    (by simp only [tbr_coe_boxFinset]; exact fun z hz i => (hz i).trans hmn)
    (origin d) y ⟨ho, hy, hc⟩
  exact ⟨hy', ho', hc'⟩

/-- **Box events exhaust the lattice event.** `⋃_n {|C_{Λ_n}(0)| ≥ j} = {|C(0)| ≥ j}`. -/
theorem tmb_iUnion_tailEvent (j : ℕ) :
    (⋃ n, tmb_tailEvent d (boxFinset d n : Set (Site d)) j) =
      {ω | (j : ℕ∞) ≤ (cluster d ω (origin d)).encard} := by
  classical
  ext ω
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, tmb_tailEvent]
  constructor
  · rintro ⟨n, hn⟩
    have hsub : clusterWithin d ω (boxFinset d n : Set (Site d)) (origin d) ⊆
        cluster d ω (origin d) := fun z ⟨_, _, hc⟩ => hc.connected
    calc (j : ℕ∞) ≤ ((clusterWithin d ω (boxFinset d n : Set (Site d)) (origin d)).ncard : ℕ∞) := by
          exact_mod_cast hn
      _ = (clusterWithin d ω (boxFinset d n : Set (Site d)) (origin d)).encard :=
          (tmb_clusterWithin_finite ω _ _).cast_ncard_eq
      _ ≤ _ := Set.encard_le_encard hsub
  · intro hj
    obtain ⟨A, hA, hAj⟩ := Set.exists_subset_encard_eq hj
    have hAfin : A.Finite := Set.finite_of_encard_eq_coe hAj
    have hbox : ∀ a ∈ A, ∃ n, ω ∈ withinConnEvent d (box d n) (origin d) a :=
      fun a ha => tbr_exists_box (hA ha)
    choose! N hN using hbox
    refine ⟨hAfin.toFinset.sup N, ?_⟩
    have hsub : A ⊆ clusterWithin d ω (boxFinset d (hAfin.toFinset.sup N) : Set (Site d))
        (origin d) := by
      intro a ha
      have hle : N a ≤ hAfin.toFinset.sup N := Finset.le_sup (hAfin.mem_toFinset.mpr ha)
      obtain ⟨ho, hy, hc⟩ := tbr_withinConnEvent_mono
        (S' := (boxFinset d (hAfin.toFinset.sup N) : Set (Site d)))
        (by rw [tbr_coe_boxFinset]; exact fun z hz i => (hz i).trans hle) (origin d) a (hN a ha)
      exact ⟨hy, ho, hc⟩
    have hcard := Set.ncard_le_ncard hsub (tmb_clusterWithin_finite ω _ _)
    rw [Set.ncard_def, hAj] at hcard
    simpa using hcard

/-- **Box tails converge.** `ℙ_t(|C_{Λ_n}(0)| ≥ j) → ℙ_t(|C(0)| ≥ j)` as `n → ∞`. -/
theorem tmb_tendsto_tailEvent {t : ℝ} (ht' : t.toNNReal ≤ 1) (j : ℕ) :
    Tendsto (fun n => (bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht').real
        (tmb_tailEvent d (boxFinset d n : Set (Site d)) j)) atTop (𝓝 (tbd_tail d t j)) := by
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht'
  have hmono : Monotone fun n => tmb_tailEvent d (boxFinset d n : Set (Site d)) j :=
    fun m n hmn => tmb_tailEvent_box_mono j hmn
  have h := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [tmb_iUnion_tailEvent j] at h
  have htail : tbd_tail d t j = μ.real {ω | (j : ℕ∞) ≤ (cluster d ω (origin d)).encard} := by
    unfold tbd_tail; simp only [ht', ↓reduceDIte]; rfl
  rw [htail]
  exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp h

/-- Box events beyond the box volume are empty. -/
theorem tmb_tailEvent_eq_empty (S : Finset (Site d)) {j : ℕ} (hj : S.card < j) :
    tmb_tailEvent d (S : Set (Site d)) j = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
  simp only [tmb_tailEvent, Set.mem_ofPred_eq] at hω
  have h1 := Set.ncard_le_ncard (tmb_clusterWithin_subset ω (S : Set (Site d)) (origin d))
    S.finite_toSet
  rw [Set.ncard_coe_finset] at h1
  omega

/-- **The box limit.** For `t ∈ [0, 1]` and `h > 0`, `M_n(t, h) → M(t, h)` as `n → ∞`. -/
theorem tmb_tendsto_magBox {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {h : ℝ} (hh : 0 < h) :
    Tendsto (fun n => tmb_magBox d n t h) atTop (𝓝 (tmg_mag d t h)) := by
  have ht' : t.toNNReal ≤ 1 := by rwa [Real.toNNReal_le_one]
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht'
  set f : ℕ → ℕ → ℝ := fun n k => (1 - Real.exp (-h)) * Real.exp (-h) ^ k *
    μ.real (tmb_tailEvent d (boxFinset d n : Set (Site d)) (k + 1))
  have hfeq : ∀ n, tmb_magBox d n t h = ∑' k, f n k := by
    intro n
    rw [tmb_magBox_eq ht0 ht' n h, tsum_eq_sum (s := Finset.range (boxFinset d n).card)]
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    have hk' : (boxFinset d n).card < k + 1 := by omega
    simp only [f, tmb_tailEvent_eq_empty (boxFinset d n) hk', measureReal_empty, mul_zero]
  simp only [hfeq]
  refine tendsto_tsum_of_dominated_convergence (tmg_summable_weight hh) (fun k => ?_)
    (Eventually.of_forall fun n k => ?_)
  · exact (tmb_tendsto_tailEvent ht' (k + 1)).const_mul _
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (tmg_weight_nonneg hh k) measureReal_nonneg)]
    exact mul_le_of_le_one_right (tmg_weight_nonneg hh k) measureReal_le_one

end Percolation

end StatMech
