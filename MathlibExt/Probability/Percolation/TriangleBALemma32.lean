/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.TriangleBASurgery

/-!
# Barsky–Aizenman (1991), Lemma 3.2, in a box

This file finishes the upper bound of Lemma 3.2 for the point-split event `𝓔_s(x, y, z)`
(`tbs_Es`) in a finite box `S ∋ 0`, for `x, y, z` on an L-shaped lattice path `σ`, averaged over the
green field. The `K = 0` surgery (`tsg_Es_le_branch`) covers the green sets `G` that miss `σ`; the
green sets that meet `σ` are bounded by green-free two-point functions, as in BA91 (3.9)–(3.10):

* if `G ∩ σ = {s}`, one of the green endpoints of `𝓔_s` is off `σ`, so `y` or `z` reaches
  `G \ σ` off the cluster of `0`; averaging gives `γ m_S(y) τ₂(x, x)` up to the factor
  `(1 - γ)^{-|σ|}` that frees the sites of `σ` from the green-free condition;
* if `|G ∩ σ| ≥ 2` the event is bounded by `0 ↔ x, 0 ↛ G`, and the green average gives
  `⟪[|G ∩ σ| ≥ 2]⟫ τ₂(x, x)` up to the same factor.

## i. Key results

- `tbl_path` : the L-shaped path `x + (R - k) e_i` (`k ≤ R`), `x + (k - R) e_j` (`k ≥ R`)
- `tbl_path_inj`, `tbl_path_adj` : it is self-avoiding and nearest-neighbour
- `tbl_prob_le_sum_cluster` : an upper cluster decomposition over `C_S(0)`
- `tbl_oneGreen_le` : the one-green term after the green average
- `tbl_twoGreen_le` : the two-green term after the green average
- `tbl_lemma32_point` : Lemma 3.2 for one `x`, averaged over the green field

## ii. References

- D. J. Barsky, M. Aizenman, *Percolation critical exponents under the triangle condition*,
  Ann. Probab. 19 (1991) 1520–1536, Lemma 3.2, (3.7)–(3.12)
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace StatMech

namespace Percolation

open StatMech.Lattice

variable {d : ℕ}

/-! ## A. The L-shaped path -/

/-- The L-shaped lattice path through `x`: `P k = x + (R - k) e_i` for `k ≤ R` and
`P k = x + (k - R) e_j` for `k ≥ R`, so `P 0 = x + R e_i`, `P R = x`, `P (2R) = x + R e_j`. -/
def tbl_path (x : Site d) (i j : Fin d) (R : ℕ) (k : ℕ) : Site d :=
  x + Pi.single i ((R : ℤ) - (min k R : ℕ)) + Pi.single j ((max k R : ℕ) - (R : ℤ))

theorem tbl_path_apply_i {x : Site d} {i j : Fin d} (hij : i ≠ j) (R k : ℕ) :
    tbl_path x i j R k i = x i + ((R : ℤ) - (min k R : ℕ)) := by
  simp [tbl_path, hij]

theorem tbl_path_apply_j {x : Site d} {i j : Fin d} (hij : i ≠ j) (R k : ℕ) :
    tbl_path x i j R k j = x j + ((max k R : ℕ) - (R : ℤ)) := by
  simp [tbl_path, hij.symm]

/-- The L-shaped path is self-avoiding. -/
theorem tbl_path_inj {x : Site d} {i j : Fin d} (hij : i ≠ j) (R : ℕ) {k l : ℕ}
    (h : tbl_path x i j R k = tbl_path x i j R l) : k = l := by
  have hi := congrFun h i
  have hj := congrFun h j
  rw [tbl_path_apply_i hij, tbl_path_apply_i hij] at hi
  rw [tbl_path_apply_j hij, tbl_path_apply_j hij] at hj
  have h1 : min k R = min l R := by omega
  have h2 : max k R = max l R := by omega
  omega

/-- `∑_t |a e_i + b e_j|_t = |a| + |b|` for `i ≠ j`. -/
theorem tbl_sum_natAbs_single {i j : Fin d} (hij : i ≠ j) (a b : ℤ) :
    ∑ t, ((Pi.single i a : Site d) t + (Pi.single j b : Site d) t).natAbs =
      a.natAbs + b.natAbs := by
  have hpt : ∀ t, ((Pi.single i a : Site d) t + (Pi.single j b : Site d) t).natAbs =
      ((Pi.single i a : Site d) t).natAbs + ((Pi.single j b : Site d) t).natAbs := by
    intro t
    by_cases hti : t = i
    · subst hti; simp [hij]
    · simp [Pi.single_apply, hti]
  simp only [hpt, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single i (fun t _ ht => by simp [ht]) (by simp)]
    simp
  · rw [Finset.sum_eq_single j (fun t _ ht => by simp [ht]) (by simp)]
    simp

/-- Consecutive sites of the L-shaped path are nearest neighbours. -/
theorem tbl_path_adj {x : Site d} {i j : Fin d} (hij : i ≠ j) (R k : ℕ) :
    (hypercubicLattice d).Adj (tbl_path x i j R k) (tbl_path x i j R (k + 1)) := by
  rw [hypercubicLattice_adj]
  have hdiff : ∀ t, tbl_path x i j R k t - tbl_path x i j R (k + 1) t =
      (Pi.single i ((min (k + 1) R : ℕ) - (min k R : ℕ) : ℤ) : Site d) t +
        (Pi.single j ((max k R : ℕ) - (max (k + 1) R : ℕ) : ℤ) : Site d) t := by
    intro t
    simp only [tbl_path, Pi.add_apply, Pi.single_apply]
    split_ifs <;> ring
  simp only [hdiff]
  rw [tbl_sum_natAbs_single hij]
  rcases Nat.lt_or_ge k R with hk | hk
  · have e1 : min (k + 1) R = k + 1 := by omega
    have e2 : min k R = k := by omega
    have e3 : max (k + 1) R = R := by omega
    have e4 : max k R = R := by omega
    rw [e1, e2, e3, e4]; push_cast; simp
  · have e1 : min (k + 1) R = R := by omega
    have e2 : min k R = R := by omega
    have e3 : max (k + 1) R = k + 1 := by omega
    have e4 : max k R = k := by omega
    rw [e1, e2, e3, e4]; push_cast; simp

theorem tbl_path_zero (x : Site d) (i j : Fin d) (R : ℕ) :
    tbl_path x i j R 0 = x + Pi.single i (R : ℤ) := by
  simp [tbl_path]

theorem tbl_path_R (x : Site d) (i j : Fin d) (R : ℕ) : tbl_path x i j R R = x := by
  simp [tbl_path]

theorem tbl_path_two (x : Site d) (i j : Fin d) (R : ℕ) :
    tbl_path x i j R (2 * R) = x + Pi.single j (R : ℤ) := by
  have e1 : min (2 * R) R = R := by omega
  have e2 : max (2 * R) R = 2 * R := by omega
  simp only [tbl_path, e1, e2, sub_self, Pi.single_zero, add_zero]
  congr 2
  push_cast; ring

/-- The path through `x` is the path through `0`, translated by `x`. -/
theorem tbl_path_add (x : Site d) (i j : Fin d) (R k : ℕ) :
    tbl_path x i j R k = x + tbl_path 0 i j R k := by
  simp only [tbl_path, zero_add, add_assoc]

/-! ## B. An upper cluster decomposition and the green-on-path events -/

/-- **Upper cluster decomposition over `C_S(0)`.** If on `{C_S(0) = A} ∩ E` the predicate `Q A`
holds and so does an event `F A` that depends only on the edges inside `S \ A`, then
`ℙ(E) ≤ ∑_{A ⊆ S, Q A} ℙ(C_S(0) = A) ℙ(F A)`. -/
theorem tbl_prob_le_sum_cluster (p : ℝ≥0) (hp : p ≤ 1) {S : Finset (Site d)}
    (hoS : origin d ∈ (S : Set (Site d))) (E : Set (ConfigSpace (Sym2 (Site d))))
    (Q : Finset (Site d) → Prop) [DecidablePred Q]
    (F : Finset (Site d) → Set (ConfigSpace (Sym2 (Site d))))
    (hF : ∀ A ∈ S.powerset,
      StatMech.DependsOn (F A) (edgesWithinFinset (S \ A) : Set (Sym2 (Site d))))
    (hE : ∀ A ∈ S.powerset,
      ∀ ω ∈ clusterEvent d (S : Set (Site d)) (origin d) (A : Set (Site d)), ω ∈ E →
        Q A ∧ ω ∈ F A) :
    (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real E ≤
      ∑ A ∈ S.powerset.filter Q,
        (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (clusterEvent d (S : Set (Site d)) (origin d) (A : Set (Site d))) *
        (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real (F A) := by
  classical
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) p hp
  have hcover : E ⊆ ⋃ A ∈ S.powerset.filter Q,
      clusterEvent d (S : Set (Site d)) (origin d) (A : Set (Site d)) ∩ F A := by
    intro ω hω
    set A := S.filter (· ∈ clusterWithin d ω (S : Set (Site d)) (origin d))
    have hAS : A ∈ S.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    have hA : ω ∈ clusterEvent d (S : Set (Site d)) (origin d) (A : Set (Site d)) := by
      change clusterWithin d ω (S : Set (Site d)) (origin d) = _
      ext y
      simp only [A, Finset.coe_filter, Set.mem_ofPred_eq]
      exact ⟨fun hy => ⟨Finset.mem_coe.mp hy.1, hy⟩, fun hy => hy.2⟩
    obtain ⟨hQ, hFA⟩ := hE A hAS ω hA hω
    simp only [Set.mem_iUnion]
    exact ⟨A, Finset.mem_filter.mpr ⟨hAS, hQ⟩, hA, hFA⟩
  refine (measureReal_mono hcover (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans (le_of_eq ?_))
  refine Finset.sum_congr rfl fun A hA => ?_
  have hAS := (Finset.mem_filter.mp hA).1
  exact indep_cylinder_inf p hp _ _ (incidentWithinFinset A S) (edgesWithinFinset (S \ A))
    (anT_disjoint_incident_sdiff S A) (clusterEvent_dependsOn hoS)
    (tbs_indicator_dependsOn (hF A hAS))

/-- `{a → G'}` is monotone in the green set. -/
theorem tbl_toG_mono_green {T : Set (Site d)} {a : Site d} {G' G : Finset (Site d)}
    (h : G' ⊆ G) : tbs_toG T a G' ⊆ tbs_toG T a G := by
  intro ω hω
  simp only [tbs_toG, Set.mem_iUnion] at hω ⊢
  obtain ⟨g, hg, hc⟩ := hω
  exact ⟨g, h hg, hc⟩

/-- **Off the cluster of `0`.** If `C_S(0) = A`, `0 ↛ G` and `y → G' ⊆ G` inside `S`, then
`y → G'` inside `S \ A`. -/
theorem tbl_toG_off_cluster {S A G G' : Finset (Site d)} (hG' : G' ⊆ G) {y : Site d}
    {ω : ConfigSpace (Sym2 (Site d))}
    (hA : ω ∈ clusterEvent d (S : Set (Site d)) (origin d) (A : Set (Site d)))
    (h0 : ω ∉ tbs_toG (S : Set (Site d)) (origin d) G)
    (hy : ω ∈ tbs_toG (S : Set (Site d)) y G') :
    ω ∈ tbs_toG ((S \ A : Finset (Site d)) : Set (Site d)) y G' := by
  have hA' : clusterWithin d ω (S : Set (Site d)) (origin d) = A := hA
  simp only [tbs_toG, Set.mem_iUnion] at hy ⊢
  obtain ⟨g, hg, hyg⟩ := hy
  have hyS : y ∈ (S : Set (Site d)) := hyg.1
  have hyA : y ∉ clusterWithin d ω (S : Set (Site d)) (origin d) := fun h =>
    h0 (by
      simp only [tbs_toG, Set.mem_iUnion]
      exact ⟨g, hG' hg, tbs_withinConn_trans (anT_mem_within_iff_cluster.mpr h) hyg⟩)
  have hyT : y ∈ (S : Set (Site d)) \ clusterWithin d ω (S : Set (Site d)) (origin d) :=
    ⟨hyS, hyA⟩
  have hyB : y ∈ clusterWithin d ω ((S : Set (Site d)) \
      clusterWithin d ω (S : Set (Site d)) (origin d)) y :=
    ⟨hyT, hyT, connectedWithin_refl ω _ ⟨y, hyT⟩⟩
  have hsub := tmb_clusterWithin_subset_of_closed (S := (S : Set (Site d))) hyB
    fun u hu v hv huv => tbs_cluster_sdiff_closed hu hv huv
  have hgB := hsub (anT_mem_within_iff_cluster.mp hyg)
  refine ⟨g, hg, ?_⟩
  rw [anT_mem_within_iff_cluster, Finset.coe_sdiff, ← hA']
  exact hgB

/-- **One green term, fixed green set.**
`ℙ(0 ↔ x, 0 ↛ G, y → G') ≤ ∑_{A ∋ x, A ∩ G = ∅} ℙ(C_S(0) = A) ℙ(y → G' in S \ A)` for
`G' ⊆ G`. -/
theorem tbl_oneGreen_fixed (p : ℝ≥0) (hp : p ≤ 1) {S G G' : Finset (Site d)}
    (hoS : origin d ∈ (S : Set (Site d))) (hG' : G' ⊆ G) (x y : Site d) :
    (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        (withinConnEvent d (S : Set (Site d)) (origin d) x ∩
          (tbs_toG (S : Set (Site d)) (origin d) G)ᶜ ∩ tbs_toG (S : Set (Site d)) y G') ≤
      ∑ A ∈ S.powerset.filter (fun A => x ∈ A ∧ Disjoint A G),
        (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (clusterEvent d (S : Set (Site d)) (origin d) (A : Set (Site d))) *
        (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (tbs_toG ((S \ A : Finset (Site d)) : Set (Site d)) y G') := by
  classical
  refine tbl_prob_le_sum_cluster p hp hoS _ _ _ (fun A _ => tbs_toG_dependsOn (S \ A) y G')
    fun A _ ω hω hE => ?_
  obtain ⟨⟨hx, h0⟩, hy⟩ := hE
  refine ⟨⟨(anT_within_iff_of_cluster hω).mp hx, ?_⟩, tbl_toG_off_cluster hG' hω h0 hy⟩
  by_contra hc
  exact h0 ((tbs_toG_iff_of_cluster hω).mpr hc)

/-- **Green-free term, fixed green set.**
`ℙ(0 ↔ x, 0 ↛ G) ≤ ∑_{A ∋ x, A ∩ G = ∅} ℙ(C_S(0) = A)`. -/
theorem tbl_greenFree_fixed (p : ℝ≥0) (hp : p ≤ 1) {S G : Finset (Site d)}
    (hoS : origin d ∈ (S : Set (Site d))) (x : Site d) :
    (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        (withinConnEvent d (S : Set (Site d)) (origin d) x ∩
          (tbs_toG (S : Set (Site d)) (origin d) G)ᶜ) ≤
      ∑ A ∈ S.powerset.filter (fun A => x ∈ A ∧ Disjoint A G),
        (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (clusterEvent d (S : Set (Site d)) (origin d) (A : Set (Site d))) := by
  classical
  have := tbl_prob_le_sum_cluster p hp hoS
    (withinConnEvent d (S : Set (Site d)) (origin d) x ∩
      (tbs_toG (S : Set (Site d)) (origin d) G)ᶜ) (fun A => x ∈ A ∧ Disjoint A G)
    (fun _ => Set.univ) (fun A _ ω ω' _ => Iff.rfl) fun A _ ω hω hE => by
      refine ⟨⟨(anT_within_iff_of_cluster hω).mp hE.1, ?_⟩, Set.mem_univ _⟩
      by_contra hc
      exact hE.2 ((tbs_toG_iff_of_cluster hω).mpr hc)
  simpa only [probReal_univ, mul_one] using this

/-- **Green-on-path cases of `𝓔_s`.** If `G` has at most one site on `σ`, then on `𝓔_s(x, y, z)`
`y` or `z` reaches `G \ σ`. -/
theorem tbl_Es_subset_off {S : Set (Site d)} {G σ : Finset (Site d)} {x y z : Site d}
    (hG : ∀ a ∈ G ∩ σ, ∀ b ∈ G ∩ σ, a = b) :
    tbs_Es S G x y z ⊆ withinConnEvent d S (origin d) x ∩ (tbs_toG S (origin d) G)ᶜ ∩
      (tbs_toG S y (G \ σ) ∪ tbs_toG S z (G \ σ)) := by
  classical
  rintro ω ⟨h0, hU⟩
  refine ⟨h0, ?_⟩
  simp only [Set.mem_iUnion] at hU
  obtain ⟨g₁, hg₁, g₂, hg₂, ⟨hyg, hzg⟩, hsep⟩ := hU
  have hne : g₁ ≠ g₂ := by
    rintro rfl
    exact hsep ⟨hyg.2.1, hyg.2.1, connectedWithin_refl _ S ⟨g₁, hyg.2.1⟩⟩
  by_cases h₁ : g₁ ∈ σ
  · have h₂ : g₂ ∉ σ := fun h₂ =>
      hne (hG g₁ (Finset.mem_inter.mpr ⟨hg₁, h₁⟩) g₂ (Finset.mem_inter.mpr ⟨hg₂, h₂⟩))
    right
    simp only [tbs_toG, Set.mem_iUnion]
    exact ⟨g₂, Finset.mem_sdiff.mpr ⟨hg₂, h₂⟩, hzg⟩
  · left
    simp only [tbs_toG, Set.mem_iUnion]
    exact ⟨g₁, Finset.mem_sdiff.mpr ⟨hg₁, h₁⟩, hyg⟩

theorem tbl_Es_subset_greenFree (S : Set (Site d)) (G : Finset (Site d)) (x y z : Site d) :
    tbs_Es S G x y z ⊆ withinConnEvent d S (origin d) x ∩ (tbs_toG S (origin d) G)ᶜ :=
  fun _ h => h.1

/-! ## C. Green averages of the green-on-path terms -/

section GhostAlgebra

variable {α : Type*} [DecidableEq α]

/-- **Independence of the green field on three disjoint windows.** -/
theorem tbl_gAvg_mul3 {S A B C : Finset α} (hA : A ⊆ S) (hB : B ⊆ S) (hC : C ⊆ S)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) (γ : ℝ)
    (f g k : Finset α → ℝ) :
    tbg_gAvg S γ (fun G => f (G ∩ A) * g (G ∩ B) * k (G ∩ C)) =
      tbg_gAvg A γ f * tbg_gAvg B γ g * tbg_gAvg C γ k := by
  have hU : A ∪ B ∪ C ⊆ S := Finset.union_subset (Finset.union_subset hA hB) hC
  have hABC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  have h1 : (fun G => f (G ∩ A) * g (G ∩ B) * k (G ∩ C)) = fun G =>
      (fun H => (fun H' => f (H' ∩ A) * g (H' ∩ B)) (H ∩ (A ∪ B)) * k (H ∩ C))
        (G ∩ (A ∪ B ∪ C)) := by
    funext G
    have e1 : G ∩ (A ∪ B ∪ C) ∩ (A ∪ B) ∩ A = G ∩ A := by
      ext a; simp only [Finset.mem_inter, Finset.mem_union]; tauto
    have e2 : G ∩ (A ∪ B ∪ C) ∩ (A ∪ B) ∩ B = G ∩ B := by
      ext a; simp only [Finset.mem_inter, Finset.mem_union]; tauto
    have e3 : G ∩ (A ∪ B ∪ C) ∩ C = G ∩ C := by
      ext a; simp only [Finset.mem_inter, Finset.mem_union]; tauto
    simp only [e1, e2, e3]
  rw [h1, tbg_gAvg_inter hU γ
    (fun H => (fun H' => f (H' ∩ A) * g (H' ∩ B)) (H ∩ (A ∪ B)) * k (H ∩ C)),
    tbs_gAvg_mul hABC γ (fun H' => f (H' ∩ A) * g (H' ∩ B)) k, tbs_gAvg_mul hAB]

/-- `⟪[s ∈ G]⟫_σ = γ` for `s ∈ σ`. -/
theorem tbl_gAvg_mem {σ : Finset α} {s : α} (hs : s ∈ σ) (γ : ℝ) :
    tbg_gAvg σ γ (fun H => if s ∈ H then 1 else 0) = γ := by
  have h1 : (fun H : Finset α => if s ∈ H then (1 : ℝ) else 0) =
      fun H => (fun H' : Finset α => if s ∈ H' then (1 : ℝ) else 0) (H ∩ {s}) := by
    funext H
    simp only [Finset.mem_inter, Finset.mem_singleton, and_true]
  rw [h1, tbg_gAvg_inter (Finset.singleton_subset_iff.mpr hs) γ
    (fun H' : Finset α => if s ∈ H' then (1 : ℝ) else 0)]
  unfold tbg_gAvg
  rw [show ({s} : Finset α) = insert s ∅ from rfl,
    Finset.sum_powerset_insert (Finset.notMem_empty s)]
  simp

end GhostAlgebra

/-- `τ₂(x, x) = ∑_{A ∋ x} ℙ(C_S(0) = A) (1 - γ)^{|A|}`. -/
theorem tbl_tau2_eq (p : ℝ≥0) (hp : p ≤ 1) {S : Finset (Site d)}
    (hoS : origin d ∈ (S : Set (Site d))) (γ : ℝ) (x : Site d) :
    tbs_tau2 p hp S γ x x =
      ∑ A ∈ S.powerset.filter (fun A => x ∈ A),
        (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (clusterEvent d (S : Set (Site d)) (origin d) (A : Set (Site d))) *
          (1 - γ) ^ A.card := by
  unfold tbs_tau2
  rw [tbs_gAvg_greenFree_eq p hp hoS γ x x]
  simp only [and_self]

/-- `(1 - γ)^{|σ|} (1 - γ)^{|A \ σ|} ≤ (1 - γ)^{|A|}`. -/
theorem tbl_pow_sdiff_le {α : Type*} [DecidableEq α] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (σ A : Finset α) : (1 - γ) ^ σ.card * (1 - γ) ^ (A \ σ).card ≤ (1 - γ) ^ A.card := by
  rw [← pow_add]
  exact pow_le_pow_of_le_one (by linarith) (by linarith)
    (by have := Finset.card_le_card_sdiff_add_card (s := A) (t := σ); omega)

/-- **One green term after the green average, per cluster.** For `σ, A ⊆ S` and `s ∈ σ`,
`(1 - γ)^{|σ|} ⟪[s ∈ G] [A ∩ G = ∅] ℙ(y → G \ σ in S \ A)⟫_S ≤ γ (1 - γ)^{|A|} m_S(y)`. -/
theorem tbl_oneGreen_avgA (p : ℝ≥0) (hp : p ≤ 1) {S σ A : Finset (Site d)} (hσS : σ ⊆ S)
    (hAS : A ⊆ S) {s : Site d} (hs : s ∈ σ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (y : Site d) :
    (1 - γ) ^ σ.card * tbg_gAvg S γ (fun G => (if s ∈ G then 1 else 0) *
      ((if Disjoint A G then 1 else 0) *
        (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (tbs_toG ((S \ A : Finset (Site d)) : Set (Site d)) y (G \ σ)))) ≤
      γ * (1 - γ) ^ A.card * tbs_mJ p hp S γ y := by
  classical
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) p hp
  set V := (S \ A) \ σ
  set f1 : Finset (Site d) → ℝ := fun H => if s ∈ H then 1 else 0
  set f2 : Finset (Site d) → ℝ := fun H => if H = ∅ then 1 else 0
  set g : Finset (Site d) → ℝ := fun H =>
    μ.real (tbs_toG ((S \ A : Finset (Site d)) : Set (Site d)) y H)
  have hV : V ⊆ S := Finset.sdiff_subset.trans Finset.sdiff_subset
  have hAσ : A \ σ ⊆ S := Finset.sdiff_subset.trans hAS
  have hpt : ∀ G ⊆ S, (if s ∈ G then (1 : ℝ) else 0) *
      ((if Disjoint A G then 1 else 0) *
        μ.real (tbs_toG ((S \ A : Finset (Site d)) : Set (Site d)) y (G \ σ))) ≤
      f1 (G ∩ σ) * f2 (G ∩ (A \ σ)) * g (G ∩ V) := by
    intro G _
    have e1 : f1 (G ∩ σ) = if s ∈ G then 1 else 0 := by
      simp only [f1, Finset.mem_inter, hs, and_true]
    have e3 : g (G ∩ V) = μ.real (tbs_toG ((S \ A : Finset (Site d)) : Set (Site d)) y
        (G \ σ)) := by
      simp only [g]
      rw [tbs_toG_inter (S \ A) y (G ∩ V), tbs_toG_inter (S \ A) y (G \ σ)]
      congr 2
      ext a; simp only [V, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have e2 : (if Disjoint A G then (1 : ℝ) else 0) ≤ f2 (G ∩ (A \ σ)) := by
      by_cases h : Disjoint A G
      · have : G ∩ (A \ σ) = ∅ := by
          ext a
          simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
          exact fun ⟨haG, haA, _⟩ => Finset.disjoint_left.mp h haA haG
        simp [f2, h, this]
      · simp only [h, ↓reduceIte, f2]; split_ifs <;> norm_num
    rw [e1, e3, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e2 measureReal_nonneg) ?_
    split_ifs <;> norm_num
  have hdisj1 : Disjoint σ (A \ σ) := Finset.disjoint_sdiff
  have hdisj2 : Disjoint σ V := Finset.disjoint_sdiff
  have hdisj3 : Disjoint (A \ σ) V := by
    rw [Finset.disjoint_left]
    intro a ha haV
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp haV).1).2 (Finset.mem_sdiff.mp ha).1
  have hmul := tbl_gAvg_mul3 hσS hAσ hV hdisj1 hdisj2 hdisj3 γ f1 f2 g
  have hf1 : tbg_gAvg σ γ f1 = γ := tbl_gAvg_mem hs γ
  have hf2 : tbg_gAvg (A \ σ) γ f2 = (1 - γ) ^ (A \ σ).card := tbs_gAvg_empty _ γ
  have hg : tbg_gAvg V γ g ≤ tbs_mJ p hp S γ y := by
    rw [← tbg_gAvg_inter hV γ g]
    unfold tbs_mJ
    refine tbg_gAvg_mono S hγ0 hγ1 fun G => measureReal_mono ?_ (measure_ne_top _ _)
    refine (tbs_toG_mono ?_ y _).trans (tbl_toG_mono_green Finset.inter_subset_left)
    simp only [Finset.coe_sdiff]; exact Set.sdiff_subset
  have hg0 : 0 ≤ tbg_gAvg V γ g := tbs_gAvg_nonneg V hγ0 hγ1 fun _ => measureReal_nonneg
  have hle := tbs_gAvg_mono_of_subset S hγ0 hγ1 hpt
  rw [hmul, hf1, hf2] at hle
  have hq : 0 ≤ (1 - γ) ^ σ.card := pow_nonneg (by linarith) _
  have hpow := tbl_pow_sdiff_le hγ0 hγ1 σ A
  calc (1 - γ) ^ σ.card * tbg_gAvg S γ _
      ≤ (1 - γ) ^ σ.card * (γ * (1 - γ) ^ (A \ σ).card * tbg_gAvg V γ g) :=
        mul_le_mul_of_nonneg_left hle hq
    _ = γ * ((1 - γ) ^ σ.card * (1 - γ) ^ (A \ σ).card) * tbg_gAvg V γ g := by ring
    _ ≤ γ * (1 - γ) ^ A.card * tbs_mJ p hp S γ y := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hpow hγ0) hg hg0 ?_
        exact mul_nonneg hγ0 (pow_nonneg (by linarith) _)

/-- **Two-green term after the green average, per cluster.** For `σ, A ⊆ S`,
`(1 - γ)^{|σ|} ⟪[|G ∩ σ| ≥ 2] [A ∩ G = ∅]⟫_S ≤ ⟪[|G| ≥ 2]⟫_σ (1 - γ)^{|A|}`. -/
theorem tbl_twoGreen_avgA {S σ A : Finset (Site d)} (hσS : σ ⊆ S) (hAS : A ⊆ S) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (1 - γ) ^ σ.card * tbg_gAvg S γ (fun G => (if 2 ≤ (G ∩ σ).card then 1 else 0) *
      (if Disjoint A G then 1 else 0)) ≤
      tbg_gAvg σ γ (fun H => if 2 ≤ H.card then 1 else 0) * (1 - γ) ^ A.card := by
  classical
  set f1 : Finset (Site d) → ℝ := fun H => if 2 ≤ H.card then 1 else 0
  set f2 : Finset (Site d) → ℝ := fun H => if H = ∅ then 1 else 0
  set k : Finset (Site d) → ℝ := fun _ => 1
  have hAσ : A \ σ ⊆ S := Finset.sdiff_subset.trans hAS
  have hpt : ∀ G ⊆ S, (if 2 ≤ (G ∩ σ).card then (1 : ℝ) else 0) *
      (if Disjoint A G then 1 else 0) ≤ f1 (G ∩ σ) * f2 (G ∩ (A \ σ)) * k (G ∩ ∅) := by
    intro G _
    have e2 : (if Disjoint A G then (1 : ℝ) else 0) ≤ f2 (G ∩ (A \ σ)) := by
      by_cases h : Disjoint A G
      · have : G ∩ (A \ σ) = ∅ := by
          ext a
          simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
          exact fun ⟨haG, haA, _⟩ => Finset.disjoint_left.mp h haA haG
        simp [f2, h, this]
      · simp only [h, ↓reduceIte, f2]; split_ifs <;> norm_num
    simp only [k, mul_one, f1]
    refine mul_le_mul_of_nonneg_left e2 ?_
    split_ifs <;> norm_num
  have hmul := tbl_gAvg_mul3 hσS hAσ (Finset.empty_subset S) Finset.disjoint_sdiff
    (Finset.disjoint_empty_right σ) (Finset.disjoint_empty_right _) γ f1 f2 k
  have hle := tbs_gAvg_mono_of_subset S hγ0 hγ1 hpt
  rw [hmul, tbs_gAvg_empty, tbg_gAvg_const, mul_one] at hle
  have hq : 0 ≤ (1 - γ) ^ σ.card := pow_nonneg (by linarith) _
  have hf0 : 0 ≤ tbg_gAvg σ γ f1 := tbs_gAvg_nonneg σ hγ0 hγ1 fun _ => by
    simp only [f1]; split_ifs <;> norm_num
  calc (1 - γ) ^ σ.card * tbg_gAvg S γ _
      ≤ (1 - γ) ^ σ.card * (tbg_gAvg σ γ f1 * (1 - γ) ^ (A \ σ).card) :=
        mul_le_mul_of_nonneg_left hle hq
    _ = tbg_gAvg σ γ f1 * ((1 - γ) ^ σ.card * (1 - γ) ^ (A \ σ).card) := by ring
    _ ≤ tbg_gAvg σ γ f1 * (1 - γ) ^ A.card :=
        mul_le_mul_of_nonneg_left (tbl_pow_sdiff_le hγ0 hγ1 σ A) hf0

theorem tbl_gAvg_add {α : Type*} (S : Finset α) (γ : ℝ) (F F' : Finset α → ℝ) :
    tbg_gAvg S γ (fun G => F G + F' G) = tbg_gAvg S γ F + tbg_gAvg S γ F' := by
  unfold tbg_gAvg
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun G _ => by ring

/-- **One green term after the green average.** For `0 ∈ S`, `σ ⊆ S` and `s ∈ σ`,
`(1 - γ)^{|σ|} ⟪[s ∈ G] ℙ(0 ↔ x, 0 ↛ G, y → G \ σ)⟫_S ≤ γ m_S(y) τ₂(x, x)`. -/
theorem tbl_oneGreen_avg (p : ℝ≥0) (hp : p ≤ 1) {S σ : Finset (Site d)}
    (hoS : origin d ∈ (S : Set (Site d))) (hσS : σ ⊆ S) {s : Site d} (hs : s ∈ σ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (x y : Site d) :
    (1 - γ) ^ σ.card * tbg_gAvg S γ (fun G => (if s ∈ G then 1 else 0) *
      (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        (withinConnEvent d (S : Set (Site d)) (origin d) x ∩
          (tbs_toG (S : Set (Site d)) (origin d) G)ᶜ ∩
          tbs_toG (S : Set (Site d)) y (G \ σ))) ≤
      γ * tbs_mJ p hp S γ y * tbs_tau2 p hp S γ x x := by
  classical
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) p hp
  set W : Finset (Site d) → ℝ := fun A =>
    μ.real (clusterEvent d (S : Set (Site d)) (origin d) (A : Set (Site d)))
  set IA := S.powerset.filter (fun A => x ∈ A)
  set FA : Finset (Site d) → Finset (Site d) → ℝ := fun A G =>
    (if s ∈ G then 1 else 0) * ((if Disjoint A G then 1 else 0) *
      μ.real (tbs_toG ((S \ A : Finset (Site d)) : Set (Site d)) y (G \ σ)))
  have hpt : ∀ G, (if s ∈ G then (1 : ℝ) else 0) *
      μ.real (withinConnEvent d (S : Set (Site d)) (origin d) x ∩
        (tbs_toG (S : Set (Site d)) (origin d) G)ᶜ ∩ tbs_toG (S : Set (Site d)) y (G \ σ)) ≤
      ∑ A ∈ IA, W A * FA A G := by
    intro G
    have h := tbl_oneGreen_fixed p hp (G := G) hoS (Finset.sdiff_subset (s := G) (t := σ)) x y
    rw [← Finset.filter_filter, Finset.sum_filter] at h
    have hind : (0 : ℝ) ≤ if s ∈ G then 1 else 0 := by split_ifs <;> norm_num
    refine (mul_le_mul_of_nonneg_left h hind).trans (le_of_eq ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp only [FA, W]
    split_ifs <;> ring
  have hq : 0 ≤ (1 - γ) ^ σ.card := pow_nonneg (by linarith) _
  calc (1 - γ) ^ σ.card * tbg_gAvg S γ _
      ≤ (1 - γ) ^ σ.card * ∑ A ∈ IA, W A * tbg_gAvg S γ (FA A) := by
        refine mul_le_mul_of_nonneg_left ((tbg_gAvg_mono S hγ0 hγ1 hpt).trans (le_of_eq ?_)) hq
        rw [tbs_gAvg_sum]
        exact Finset.sum_congr rfl fun A _ => tbs_gAvg_const_mul _ _ _ _
    _ = ∑ A ∈ IA, W A * ((1 - γ) ^ σ.card * tbg_gAvg S γ (FA A)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun A _ => by ring
    _ ≤ ∑ A ∈ IA, W A * (γ * (1 - γ) ^ A.card * tbs_mJ p hp S γ y) :=
        Finset.sum_le_sum fun A hA => mul_le_mul_of_nonneg_left
          (tbl_oneGreen_avgA p hp hσS (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1) hs
            hγ0 hγ1 y) measureReal_nonneg
    _ = γ * tbs_mJ p hp S γ y * tbs_tau2 p hp S γ x x := by
        rw [tbl_tau2_eq p hp hoS, Finset.mul_sum]
        exact Finset.sum_congr rfl fun A _ => by ring

/-- **Two-green term after the green average.** For `0 ∈ S` and `σ ⊆ S`,
`(1 - γ)^{|σ|} ⟪[|G ∩ σ| ≥ 2] ℙ(0 ↔ x, 0 ↛ G)⟫_S ≤ ⟪[|G| ≥ 2]⟫_σ τ₂(x, x)`. -/
theorem tbl_twoGreen_avg (p : ℝ≥0) (hp : p ≤ 1) {S σ : Finset (Site d)}
    (hoS : origin d ∈ (S : Set (Site d))) (hσS : σ ⊆ S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (x : Site d) :
    (1 - γ) ^ σ.card * tbg_gAvg S γ (fun G => (if 2 ≤ (G ∩ σ).card then 1 else 0) *
      (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        (withinConnEvent d (S : Set (Site d)) (origin d) x ∩
          (tbs_toG (S : Set (Site d)) (origin d) G)ᶜ)) ≤
      tbg_gAvg σ γ (fun H => if 2 ≤ H.card then 1 else 0) * tbs_tau2 p hp S γ x x := by
  classical
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) p hp
  set W : Finset (Site d) → ℝ := fun A =>
    μ.real (clusterEvent d (S : Set (Site d)) (origin d) (A : Set (Site d)))
  set IA := S.powerset.filter (fun A => x ∈ A)
  set FA : Finset (Site d) → Finset (Site d) → ℝ := fun A G =>
    (if 2 ≤ (G ∩ σ).card then 1 else 0) * (if Disjoint A G then 1 else 0)
  have hpt : ∀ G, (if 2 ≤ (G ∩ σ).card then (1 : ℝ) else 0) *
      μ.real (withinConnEvent d (S : Set (Site d)) (origin d) x ∩
        (tbs_toG (S : Set (Site d)) (origin d) G)ᶜ) ≤ ∑ A ∈ IA, W A * FA A G := by
    intro G
    have h := tbl_greenFree_fixed p hp (G := G) hoS x
    rw [← Finset.filter_filter, Finset.sum_filter] at h
    have hind : (0 : ℝ) ≤ if 2 ≤ (G ∩ σ).card then 1 else 0 := by split_ifs <;> norm_num
    refine (mul_le_mul_of_nonneg_left h hind).trans (le_of_eq ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp only [FA, W]
    split_ifs <;> ring
  have hq : 0 ≤ (1 - γ) ^ σ.card := pow_nonneg (by linarith) _
  calc (1 - γ) ^ σ.card * tbg_gAvg S γ _
      ≤ (1 - γ) ^ σ.card * ∑ A ∈ IA, W A * tbg_gAvg S γ (FA A) := by
        refine mul_le_mul_of_nonneg_left ((tbg_gAvg_mono S hγ0 hγ1 hpt).trans (le_of_eq ?_)) hq
        rw [tbs_gAvg_sum]
        exact Finset.sum_congr rfl fun A _ => tbs_gAvg_const_mul _ _ _ _
    _ = ∑ A ∈ IA, W A * ((1 - γ) ^ σ.card * tbg_gAvg S γ (FA A)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun A _ => by ring
    _ ≤ ∑ A ∈ IA, W A * (tbg_gAvg σ γ (fun H => if 2 ≤ H.card then 1 else 0) *
          (1 - γ) ^ A.card) :=
        Finset.sum_le_sum fun A hA => mul_le_mul_of_nonneg_left
          (tbl_twoGreen_avgA hσS (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1)
            hγ0 hγ1) measureReal_nonneg
    _ = _ := by
        rw [tbl_tau2_eq p hp hoS, Finset.mul_sum]
        exact Finset.sum_congr rfl fun A _ => by ring

/-! ## D. Lemma 3.2 for one `x` -/

/-- **Splitting `𝓔_s` by the green sites on `σ`** (fixed green set `G`):
`ℙ(𝓔_s) ≤ [σ ∩ G = ∅] ℙ(𝓔_s) + ∑_{s ∈ σ} [s ∈ G] (ℙ(0 ↔ x, 0 ↛ G, y → G \ σ)
  + ℙ(0 ↔ x, 0 ↛ G, z → G \ σ)) + [|G ∩ σ| ≥ 2] ℙ(0 ↔ x, 0 ↛ G)`. -/
theorem tbl_Es_split (p : ℝ≥0) (hp : p ≤ 1) (S : Set (Site d)) (G σ : Finset (Site d))
    (x y z : Site d) :
    (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real (tbs_Es S G x y z) ≤
      (if Disjoint σ G then
        (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real (tbs_Es S G x y z) else 0) +
      ∑ s ∈ σ, (if s ∈ G then 1 else 0) *
        ((bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
            (withinConnEvent d S (origin d) x ∩ (tbs_toG S (origin d) G)ᶜ ∩
              tbs_toG S y (G \ σ)) +
          (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
            (withinConnEvent d S (origin d) x ∩ (tbs_toG S (origin d) G)ᶜ ∩
              tbs_toG S z (G \ σ))) +
      (if 2 ≤ (G ∩ σ).card then 1 else 0) *
        (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
          (withinConnEvent d S (origin d) x ∩ (tbs_toG S (origin d) G)ᶜ) := by
  classical
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) p hp
  set GF := withinConnEvent d S (origin d) x ∩ (tbs_toG S (origin d) G)ᶜ
  have hsum0 : 0 ≤ ∑ s ∈ σ, (if s ∈ G then (1 : ℝ) else 0) *
      (μ.real (GF ∩ tbs_toG S y (G \ σ)) + μ.real (GF ∩ tbs_toG S z (G \ σ))) :=
    Finset.sum_nonneg fun s _ => mul_nonneg (by split_ifs <;> norm_num)
      (add_nonneg measureReal_nonneg measureReal_nonneg)
  have hlast0 : 0 ≤ (if 2 ≤ (G ∩ σ).card then (1 : ℝ) else 0) * μ.real GF :=
    mul_nonneg (by split_ifs <;> norm_num) measureReal_nonneg
  by_cases hD : Disjoint σ G
  · simp only [hD, ↓reduceIte]
    linarith
  simp only [hD, ↓reduceIte, zero_add]
  by_cases h2 : 2 ≤ (G ∩ σ).card
  · simp only [h2, ↓reduceIte, one_mul]
    have := measureReal_mono (μ := μ) (tbl_Es_subset_greenFree S G x y z) (measure_ne_top _ _)
    linarith
  · obtain ⟨s, hsσ, hsG⟩ := Finset.not_disjoint_iff.mp hD
    have hcard : (G ∩ σ).card ≤ 1 := by omega
    have hsub := tbl_Es_subset_off (S := S) (x := x) (y := y) (z := z)
      (Finset.card_le_one.mp hcard)
    have hterm : μ.real (tbs_Es S G x y z) ≤
        μ.real (GF ∩ tbs_toG S y (G \ σ)) + μ.real (GF ∩ tbs_toG S z (G \ σ)) := by
      refine (measureReal_mono (hsub.trans ?_) (measure_ne_top _ _)).trans
        (measureReal_union_le _ _)
      rw [Set.inter_union_distrib_left]
    have hle := Finset.single_le_sum (f := fun s => (if s ∈ G then (1 : ℝ) else 0) *
      (μ.real (GF ∩ tbs_toG S y (G \ σ)) + μ.real (GF ∩ tbs_toG S z (G \ σ))))
      (fun s _ => mul_nonneg (by split_ifs <;> norm_num)
        (add_nonneg measureReal_nonneg measureReal_nonneg)) hsσ
    simp only [hsG, ↓reduceIte, one_mul] at hle
    linarith

/-- **Barsky–Aizenman (1991), Lemma 3.2, for one `x`, averaged over the green field.** Let
`P 0, …, P N` be a self-avoiding nearest-neighbour path in `S ∋ 0` with sites `σ`, `E` the lattice
edges at `σ`, and `x = P ix`, `y = P iy`, `z = P iz`. Then, with `q = min(p, 1 - p)`,
`q^{|E|} (1 - γ)^{|σ|} ⟪ℙ(𝓔_s(x, y, z))⟫_S ≤ 2^{|E|} ∑_{c ∈ σ} ⟪ℙ(𝓔(c))⟫_S
  + |σ| γ (m(y) + m(z)) τ₂(x, x) + ⟪[|G| ≥ 2]⟫_σ τ₂(x, x)`,
where `𝓔(c)` is the branch-point event (`tbb_branch`). -/
theorem tbl_lemma32_point (p : ℝ≥0) (hp : p ≤ 1) {S : Finset (Site d)} {P : ℕ → Site d}
    {N : ℕ} (hPinj : ∀ i ≤ N, ∀ j ≤ N, P i = P j → i = j)
    (hPadj : ∀ i < N, (hypercubicLattice d).Adj (P i) (P (i + 1)))
    (hσS : tsg_sites P N ⊆ S) (h0S : origin d ∈ S) {ix iy iz : ℕ} (hix : ix ≤ N)
    (hiy : iy ≤ N) (hiz : iz ≤ N) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    min (p : ℝ) (1 - p) ^ (tsg_edgesAt (tsg_sites P N)).card * (1 - γ) ^ (tsg_sites P N).card *
        tbs_PEs p hp S γ (P ix) (P iy) (P iz) ≤
      2 ^ (tsg_edgesAt (tsg_sites P N)).card * ∑ c ∈ tsg_sites P N,
          tbg_gAvg S γ (fun G => (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
            (tbb_branch S G c)) +
        (tsg_sites P N).card * γ * (tbs_mJ p hp S γ (P iy) + tbs_mJ p hp S γ (P iz)) *
          tbs_tau2 p hp S γ (P ix) (P ix) +
        tbg_gAvg (tsg_sites P N) γ (fun H => if 2 ≤ H.card then 1 else 0) *
          tbs_tau2 p hp S γ (P ix) (P ix) := by
  classical
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) p hp
  set σ := tsg_sites P N
  set E := (tsg_edgesAt σ).card
  set a := min (p : ℝ) (1 - p) ^ E
  set q := (1 - γ) ^ σ.card
  set x := P ix
  set y := P iy
  set z := P iz
  have hoS : origin d ∈ (S : Set (Site d)) := Finset.mem_coe.mpr h0S
  have hp1 : (p : ℝ) ≤ 1 := by exact_mod_cast hp
  have ha0 : 0 ≤ a := pow_nonneg (le_min p.2 (by linarith)) _
  have ha1 : a ≤ 1 := pow_le_one₀ (le_min p.2 (by linarith)) (min_le_right _ _ |>.trans
    (by linarith [NNReal.coe_nonneg p]))
  have hq0 : 0 ≤ q := pow_nonneg (by linarith) _
  have hq1 : q ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  set GF : Finset (Site d) → Set (ConfigSpace (Sym2 (Site d))) := fun G =>
    withinConnEvent d (S : Set (Site d)) (origin d) x ∩
      (tbs_toG (S : Set (Site d)) (origin d) G)ᶜ
  set Br : Finset (Site d) → ℝ := fun G => ∑ c ∈ σ, μ.real (tbb_branch S G c)
  set T2 : Finset (Site d) → ℝ := fun G => ∑ s ∈ σ, (if s ∈ G then 1 else 0) *
    (μ.real (GF G ∩ tbs_toG (S : Set (Site d)) y (G \ σ)) +
      μ.real (GF G ∩ tbs_toG (S : Set (Site d)) z (G \ σ)))
  set T3 : Finset (Site d) → ℝ := fun G => (if 2 ≤ (G ∩ σ).card then 1 else 0) *
    μ.real (GF G)
  have hBr0 : ∀ G, 0 ≤ Br G := fun G => Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have hT20 : ∀ G, 0 ≤ T2 G := fun G => Finset.sum_nonneg fun s _ =>
    mul_nonneg (by split_ifs <;> norm_num) (add_nonneg measureReal_nonneg measureReal_nonneg)
  have hT30 : ∀ G, 0 ≤ T3 G := fun G =>
    mul_nonneg (by split_ifs <;> norm_num) measureReal_nonneg
  -- the pointwise bound
  have hpt : ∀ G, a * q * μ.real (tbs_Es (S : Set (Site d)) G x y z) ≤
      2 ^ E * Br G + (q * T2 G + q * T3 G) := by
    intro G
    have hsplit := tbl_Es_split p hp (S : Set (Site d)) G σ x y z
    have h1 : a * q * (if Disjoint σ G then μ.real (tbs_Es (S : Set (Site d)) G x y z) else 0)
        ≤ 2 ^ E * Br G := by
      by_cases hD : Disjoint σ G
      · simp only [hD, ↓reduceIte]
        have hb := tsg_Es_le_branch p hp hPinj hPadj hσS hD h0S hix hiy hiz
        have hE0 : 0 ≤ μ.real (tbs_Es (S : Set (Site d)) G x y z) := measureReal_nonneg
        calc a * q * μ.real (tbs_Es (S : Set (Site d)) G x y z)
            ≤ a * μ.real (tbs_Es (S : Set (Site d)) G x y z) := by
              have := mul_le_mul_of_nonneg_left hq1 ha0
              nlinarith
          _ ≤ 2 ^ E * Br G := hb
      · simp only [hD, ↓reduceIte, mul_zero]
        exact mul_nonneg (by positivity) (hBr0 G)
    have h2 : a * q * T2 G ≤ q * T2 G := by
      have := mul_nonneg hq0 (hT20 G); nlinarith
    have h3 : a * q * T3 G ≤ q * T3 G := by
      have := mul_nonneg hq0 (hT30 G); nlinarith
    have haq : 0 ≤ a * q := mul_nonneg ha0 hq0
    calc a * q * μ.real (tbs_Es (S : Set (Site d)) G x y z)
        ≤ a * q * ((if Disjoint σ G then μ.real (tbs_Es (S : Set (Site d)) G x y z) else 0) +
            T2 G + T3 G) := mul_le_mul_of_nonneg_left hsplit haq
      _ = a * q * (if Disjoint σ G then μ.real (tbs_Es (S : Set (Site d)) G x y z) else 0) +
            a * q * T2 G + a * q * T3 G := by ring
      _ ≤ 2 ^ E * Br G + (q * T2 G + q * T3 G) := by linarith
  -- average
  have havg := tbg_gAvg_mono S hγ0 hγ1 hpt
  have hL : tbg_gAvg S γ (fun G => a * q * μ.real (tbs_Es (S : Set (Site d)) G x y z)) =
      a * q * tbs_PEs p hp S γ x y z := by
    rw [tbs_gAvg_const_mul]; rfl
  rw [hL, tbl_gAvg_add, tbl_gAvg_add, tbs_gAvg_const_mul, tbs_gAvg_const_mul,
    tbs_gAvg_const_mul] at havg
  have hBr : tbg_gAvg S γ Br = ∑ c ∈ σ, tbg_gAvg S γ (fun G => μ.real (tbb_branch S G c)) :=
    tbs_gAvg_sum S γ σ _
  have hT2 : q * tbg_gAvg S γ T2 ≤ σ.card * γ * (tbs_mJ p hp S γ y + tbs_mJ p hp S γ z) *
      tbs_tau2 p hp S γ x x := by
    have e : tbg_gAvg S γ T2 = ∑ s ∈ σ,
        (tbg_gAvg S γ (fun G => (if s ∈ G then 1 else 0) *
            μ.real (GF G ∩ tbs_toG (S : Set (Site d)) y (G \ σ))) +
          tbg_gAvg S γ (fun G => (if s ∈ G then 1 else 0) *
            μ.real (GF G ∩ tbs_toG (S : Set (Site d)) z (G \ σ)))) := by
      rw [tbs_gAvg_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← tbl_gAvg_add]
      exact congrArg _ (funext fun G => by ring)
    rw [e, Finset.mul_sum]
    calc ∑ s ∈ σ, q * (_ + _)
        ≤ ∑ s ∈ σ, (γ * tbs_mJ p hp S γ y * tbs_tau2 p hp S γ x x +
            γ * tbs_mJ p hp S γ z * tbs_tau2 p hp S γ x x) := by
          refine Finset.sum_le_sum fun s hs => ?_
          rw [mul_add]
          exact add_le_add (tbl_oneGreen_avg p hp hoS hσS hs hγ0 hγ1 x y)
            (tbl_oneGreen_avg p hp hoS hσS hs hγ0 hγ1 x z)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hT3 : q * tbg_gAvg S γ T3 ≤
      tbg_gAvg σ γ (fun H => if 2 ≤ H.card then 1 else 0) * tbs_tau2 p hp S γ x x :=
    tbl_twoGreen_avg p hp hoS hσS hγ0 hγ1 x
  rw [hBr] at havg
  linarith

/-! ## E. Summing over `x` -/

/-- `⟪[|G| ≥ 2]⟫_σ ≤ (|σ| γ)²`. -/
theorem tbl_twoGreen_le {α : Type*} (σ : Finset α) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    tbg_gAvg σ γ (fun H => if 2 ≤ H.card then 1 else 0) ≤ (σ.card * γ) ^ 2 := by
  rw [tbg_gAvg_two_le]
  rcases Nat.eq_zero_or_eq_succ_pred σ.card with h | h
  · rw [h]; simp
  · set m := σ.card.pred
    rw [h, Nat.succ_sub_one, pow_succ]
    have hb := one_add_mul_le_pow (a := -γ) (by linarith) m
    have hpow0 : 0 ≤ (1 - γ) ^ m := pow_nonneg (by linarith) _
    have e : (1 + -γ) = 1 - γ := by ring
    rw [e] at hb
    push_cast
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith [mul_nonneg hm0 hγ0, mul_le_mul_of_nonneg_right hb
      (by nlinarith : (0 : ℝ) ≤ 1 + m * γ)]

theorem tbl_card_sites_path {x : Site d} {i j : Fin d} (hij : i ≠ j) (R : ℕ) :
    (tsg_sites (tbl_path x i j R) (2 * R)).card = 2 * R + 1 := by
  classical
  unfold tsg_sites
  convert Finset.card_image_of_injOn (s := Finset.range (2 * R + 1))
    (fun k _ l _ h => tbl_path_inj (x := x) hij R h)
  simp

/-- Each site is on the L-shaped paths through at most `2R + 1` sites `x`:
`∑_{x ∈ X} ∑_{c ∈ σ(x)} f(c) ≤ (2R + 1) ∑_{c ∈ S} f(c)` for `f ≥ 0` and `σ(x) ⊆ S`. -/
theorem tbl_sum_sites_le {S X : Finset (Site d)} {i j : Fin d} (R : ℕ)
    (hX : ∀ x ∈ X, tsg_sites (tbl_path x i j R) (2 * R) ⊆ S) {f : Site d → ℝ}
    (hf : ∀ c, 0 ≤ f c) :
    ∑ x ∈ X, ∑ c ∈ tsg_sites (tbl_path x i j R) (2 * R), f c ≤
      (2 * R + 1) * ∑ c ∈ S, f c := by
  classical
  have h1 : ∀ x, ∑ c ∈ tsg_sites (tbl_path x i j R) (2 * R), f c ≤
      ∑ k ∈ Finset.range (2 * R + 1), f (tbl_path x i j R k) := by
    intro x
    unfold tsg_sites
    convert Finset.sum_image_le_of_nonneg (s := Finset.range (2 * R + 1))
      (g := tbl_path x i j R) (f := f) fun _ _ => hf _
  calc ∑ x ∈ X, ∑ c ∈ tsg_sites (tbl_path x i j R) (2 * R), f c
      ≤ ∑ x ∈ X, ∑ k ∈ Finset.range (2 * R + 1), f (tbl_path x i j R k) :=
        Finset.sum_le_sum fun x _ => h1 x
    _ = ∑ k ∈ Finset.range (2 * R + 1), ∑ x ∈ X, f (x + tbl_path 0 i j R k) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => ?_
        rw [tbl_path_add x]
    _ ≤ ∑ k ∈ Finset.range (2 * R + 1), ∑ c ∈ S, f c := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [← Finset.sum_image (f := f) (g := fun x => x + tbl_path 0 i j R k)
          (fun a _ b _ h => add_right_cancel h)]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun c _ _ => hf c
        intro c hc
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
        have hk' : k ≤ 2 * R := by have := Finset.mem_range.mp hk; omega
        have := tsg_mem_sites_of (P := tbl_path x i j R) hk'
        rw [tbl_path_add x] at this
        exact hX x hx this
    _ = (2 * R + 1) * ∑ c ∈ S, f c := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- **Barsky–Aizenman (1991), Lemma 3.2, summed over `x`** (BA (3.11)–(3.12) in a box). For the
L-shaped paths `σ(x)` through `x`, `x + R e_i`, `x + R e_j` (`i ≠ j`) inside `S ∋ 0`, with
`n = 2R + 1`, `K = n · 2d` and `q = min(p, 1 - p)`,
`q^K (1 - γ)^n ∑_{x ∈ X} ⟪ℙ(𝓔_s(x, x + R e_i, x + R e_j))⟫_S ≤ 2^K n ⟪ℙ(two green in C(0))⟫_S
  + n γ ∑_x (m(x + R e_i) + m(x + R e_j)) τ₂(x, x) + (n γ)² ∑_x τ₂(x, x)`. -/
theorem tbl_lemma32_sum (p : ℝ≥0) (hp : p ≤ 1) {S : Finset (Site d)} (h0S : origin d ∈ S)
    {i j : Fin d} (hij : i ≠ j) (R : ℕ) (X : Finset (Site d))
    (hX : ∀ x ∈ X, tsg_sites (tbl_path x i j R) (2 * R) ⊆ S) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) :
    min (p : ℝ) (1 - p) ^ ((2 * R + 1) * (2 * d)) * (1 - γ) ^ (2 * R + 1) *
        ∑ x ∈ X, tbs_PEs p hp S γ x (x + Pi.single i (R : ℤ)) (x + Pi.single j (R : ℤ)) ≤
      2 ^ ((2 * R + 1) * (2 * d)) * (2 * R + 1) *
          tbg_gAvg S γ (fun G => (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
            (tbb_twoGreen S G)) +
        (2 * R + 1) * γ * ∑ x ∈ X, (tbs_mJ p hp S γ (x + Pi.single i (R : ℤ)) +
          tbs_mJ p hp S γ (x + Pi.single j (R : ℤ))) * tbs_tau2 p hp S γ x x +
        ((2 * R + 1) * γ) ^ 2 * ∑ x ∈ X, tbs_tau2 p hp S γ x x := by
  classical
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) p hp
  set K := (2 * R + 1) * (2 * d)
  set n := 2 * R + 1
  set br : Site d → ℝ := fun c => tbg_gAvg S γ (fun G => μ.real (tbb_branch S G c))
  have hbr0 : ∀ c, 0 ≤ br c := fun c => tbs_gAvg_nonneg S hγ0 hγ1 fun _ => measureReal_nonneg
  have hp1 : (p : ℝ) ≤ 1 := by exact_mod_cast hp
  have hmin0 : 0 ≤ min (p : ℝ) (1 - p) := le_min p.2 (by linarith)
  have hmin1 : min (p : ℝ) (1 - p) ≤ 1 :=
    (min_le_right _ _).trans (by linarith [NNReal.coe_nonneg p])
  have htau0 : ∀ x, 0 ≤ tbs_tau2 p hp S γ x x := fun x =>
    tbs_gAvg_nonneg S hγ0 hγ1 fun _ => measureReal_nonneg
  have hpt : ∀ x ∈ X, min (p : ℝ) (1 - p) ^ K * (1 - γ) ^ n *
      tbs_PEs p hp S γ x (x + Pi.single i (R : ℤ)) (x + Pi.single j (R : ℤ)) ≤
      2 ^ K * ∑ c ∈ tsg_sites (tbl_path x i j R) (2 * R), br c +
        n * γ * (tbs_mJ p hp S γ (x + Pi.single i (R : ℤ)) +
          tbs_mJ p hp S γ (x + Pi.single j (R : ℤ))) * tbs_tau2 p hp S γ x x +
        (n * γ) ^ 2 * tbs_tau2 p hp S γ x x := by
    intro x hx
    have h := tbl_lemma32_point p hp (P := tbl_path x i j R) (N := 2 * R)
      (fun k _ l _ h => tbl_path_inj hij R h) (fun k _ => tbl_path_adj hij R k) (hX x hx) h0S
      (ix := R) (iy := 0) (iz := 2 * R) (by omega) (by omega) le_rfl hγ0 hγ1
    rw [tbl_path_R, tbl_path_zero, tbl_path_two, tbl_card_sites_path hij] at h
    set E := (tsg_edgesAt (tsg_sites (tbl_path x i j R) (2 * R))).card
    have hEK : E ≤ K := by
      have := tsg_card_edgesAt (tsg_sites (tbl_path x i j R) (2 * R))
      rw [tbl_card_sites_path hij] at this
      exact this
    have hPE0 : 0 ≤ tbs_PEs p hp S γ x (x + Pi.single i (R : ℤ)) (x + Pi.single j (R : ℤ)) :=
      tbs_gAvg_nonneg S hγ0 hγ1 fun _ => measureReal_nonneg
    have hq0 : 0 ≤ (1 - γ) ^ n := pow_nonneg (by linarith) _
    have h1 : min (p : ℝ) (1 - p) ^ K ≤ min (p : ℝ) (1 - p) ^ E :=
      pow_le_pow_of_le_one hmin0 hmin1 hEK
    have h2 : (2 : ℝ) ^ E ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) hEK
    have h3 := tbl_twoGreen_le (tsg_sites (tbl_path x i j R) (2 * R)) hγ0 hγ1
    rw [tbl_card_sites_path hij] at h3
    have hS0 : 0 ≤ ∑ c ∈ tsg_sites (tbl_path x i j R) (2 * R), br c :=
      Finset.sum_nonneg fun c _ => hbr0 c
    have hA : min (p : ℝ) (1 - p) ^ K * (1 - γ) ^ n *
        tbs_PEs p hp S γ x (x + Pi.single i (R : ℤ)) (x + Pi.single j (R : ℤ)) ≤
        min (p : ℝ) (1 - p) ^ E * (1 - γ) ^ n *
        tbs_PEs p hp S γ x (x + Pi.single i (R : ℤ)) (x + Pi.single j (R : ℤ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hq0) hPE0
    have hB : (2 : ℝ) ^ E * ∑ c ∈ tsg_sites (tbl_path x i j R) (2 * R), br c ≤
        2 ^ K * ∑ c ∈ tsg_sites (tbl_path x i j R) (2 * R), br c :=
      mul_le_mul_of_nonneg_right h2 hS0
    have hC := mul_le_mul_of_nonneg_right h3 (htau0 x)
    push_cast at h hC
    simp only [n] at hA hB hC ⊢
    push_cast at hA ⊢
    linarith
  have hsum := Finset.sum_le_sum hpt
  rw [← Finset.mul_sum] at hsum
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hbr : ∑ x ∈ X, ∑ c ∈ tsg_sites (tbl_path x i j R) (2 * R), br c ≤
      n * tbg_gAvg S γ (fun G => μ.real (tbb_twoGreen S G)) := by
    refine (tbl_sum_sites_le R hX hbr0).trans ?_
    have : ∑ c ∈ S, br c ≤ tbg_gAvg S γ (fun G => μ.real (tbb_twoGreen S G)) := by
      simp only [br]
      rw [← tbs_gAvg_sum]
      exact tbg_gAvg_mono S hγ0 hγ1 fun G => tbb_sum_branch_le p hp S G S
    simp only [n]; push_cast
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hmid : ∑ x ∈ X, (n : ℝ) * γ * (tbs_mJ p hp S γ (x + Pi.single i (R : ℤ)) +
        tbs_mJ p hp S γ (x + Pi.single j (R : ℤ))) * tbs_tau2 p hp S γ x x =
      (n : ℝ) * γ * ∑ x ∈ X, (tbs_mJ p hp S γ (x + Pi.single i (R : ℤ)) +
        tbs_mJ p hp S γ (x + Pi.single j (R : ℤ))) * tbs_tau2 p hp S γ x x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  rw [hmid] at hsum
  have h2K : (0 : ℝ) ≤ 2 ^ K := by positivity
  have := mul_le_mul_of_nonneg_left hbr h2K
  simp only [n] at hsum this ⊢
  push_cast at hsum this ⊢
  nlinarith

end Percolation

end StatMech
