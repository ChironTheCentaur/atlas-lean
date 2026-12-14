/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Domains.Biology.Dynamics.HighDimGAC

/-!
# Tests for `Domains.Biology.Dynamics.HighDimGAC`

Verifies:
1. Standard axiom usage (`[propext, Classical.choice, Quot.sound]`) for all main theorems.
2. A concrete 4-dimensional, two-linkage, non-strongly-endotactic complex-balanced network
   (`witnessNet4D`) that lies outside Anderson (2011), Pantea (2012, `d ≤ 3`), and
   Gopalkrishnan–Miller–Shiu (2014, Thm 1.2), yet satisfies the Global Attractor Conjecture
   by `globalAttractor_of_finrank_le_four`.
-/

open MathlibExt.Biology.Dynamics
open MathlibExt.Biology.Dynamics.ComplexBalanced
open WantedExt.Biology.Biophysics.StronglyEndotacticPermanenceWanted
open Domains.Biology.Dynamics.LowDimMultiLinkageGAC
open Domains.Biology.Dynamics.HighDimGAC
open Finset Filter
open scoped Topology

/--
info: 'Domains.Biology.Dynamics.HighDimGAC.persistent_of_isStronglyEndotactic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.HighDimGAC.persistent_of_isStronglyEndotactic

/--
info: 'Domains.Biology.Dynamics.HighDimGAC.globalAttractor_of_isStronglyEndotactic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.HighDimGAC.globalAttractor_of_isStronglyEndotactic

/--
info: 'Domains.Biology.Dynamics.HighDimGAC.faceRepulsive_of_isStronglyEndotactic_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.HighDimGAC.faceRepulsive_of_isStronglyEndotactic_restrict

/--
info: 'Domains.Biology.Dynamics.HighDimGAC.globalAttractor_of_highDim_faceCriterion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.HighDimGAC.globalAttractor_of_highDim_faceCriterion

/--
info: 'Domains.Biology.Dynamics.HighDimGAC.globalAttractor_of_finrank_le_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.HighDimGAC.globalAttractor_of_finrank_le_four

/--
info: 'Domains.Biology.Dynamics.HighDimGAC.persistent_of_bounded_of_highDim_faceCriterion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.HighDimGAC.persistent_of_bounded_of_highDim_faceCriterion

namespace Witness4D

private def cZero : Fin 4 → ℕ := fun _ => 0
private def cTwo (i : Fin 4) : Fin 4 → ℕ := fun s => if s = i then 2 else 0
private def cA : Fin 4 → ℕ := ![1, 1, 1, 0]
private def cB : Fin 4 → ℕ := ![0, 1, 1, 1]

/-- A 4-species, 10-reaction, 2-linkage-class reversible network:
* Linkage class 1: `0 ⇌ 2e₀`, `0 ⇌ 2e₁`, `0 ⇌ 2e₂`, `0 ⇌ 2e₃`,
* Linkage class 2: `e₀ + e₁ + e₂ ⇌ e₁ + e₂ + e₃`. -/
private def witnessNet4D : ReactionNetwork (Fin 4) (Fin 10) where
  src
    | ⟨0, _⟩ => cZero
    | ⟨1, _⟩ => cTwo 0
    | ⟨2, _⟩ => cZero
    | ⟨3, _⟩ => cTwo 1
    | ⟨4, _⟩ => cZero
    | ⟨5, _⟩ => cTwo 2
    | ⟨6, _⟩ => cZero
    | ⟨7, _⟩ => cTwo 3
    | ⟨8, _⟩ => cA
    | ⟨9, _⟩ => cB
  prod
    | ⟨0, _⟩ => cTwo 0
    | ⟨1, _⟩ => cZero
    | ⟨2, _⟩ => cTwo 1
    | ⟨3, _⟩ => cZero
    | ⟨4, _⟩ => cTwo 2
    | ⟨5, _⟩ => cZero
    | ⟨6, _⟩ => cTwo 3
    | ⟨7, _⟩ => cZero
    | ⟨8, _⟩ => cB
    | ⟨9, _⟩ => cA

private def rev10 : Fin 10 → Fin 10
  | ⟨0, _⟩ => ⟨1, by omega⟩
  | ⟨1, _⟩ => ⟨0, by omega⟩
  | ⟨2, _⟩ => ⟨3, by omega⟩
  | ⟨3, _⟩ => ⟨2, by omega⟩
  | ⟨4, _⟩ => ⟨5, by omega⟩
  | ⟨5, _⟩ => ⟨4, by omega⟩
  | ⟨6, _⟩ => ⟨7, by omega⟩
  | ⟨7, _⟩ => ⟨6, by omega⟩
  | ⟨8, _⟩ => ⟨9, by omega⟩
  | ⟨9, _⟩ => ⟨8, by omega⟩

private lemma rev10_involutive : Function.Involutive rev10 := by
  intro r; fin_cases r <;> rfl

private lemma witnessNet4D_src_rev (r : Fin 10) :
    witnessNet4D.src (rev10 r) = witnessNet4D.prod r := by
  fin_cases r <;> rfl

private lemma witnessNet4D_prod_rev (r : Fin 10) :
    witnessNet4D.prod (rev10 r) = witnessNet4D.src r := by
  fin_cases r <;> rfl

/-- `witnessNet4D` is complex balanced at `(1, 1, 1, 1)` with unit rates. -/
private theorem witnessNet4D_isComplexBalanced :
    witnessNet4D.IsComplexBalanced (fun _ => 1) (fun _ => 1) := by
  intro z
  refine Finset.sum_bij (fun r _ => rev10 r) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    rw [witnessNet4D_prod_rev, hr]
  · intro r₁ _ r₂ _ h
    exact rev10_involutive.injective h
  · intro r hr
    refine ⟨rev10 r, ?_, rev10_involutive r⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    rw [witnessNet4D_src_rev, hr]
  · intro r _
    simp [ReactionNetwork.rate]

/-- `witnessNet4D` has full stoichiometric dimension `4` (outside Pantea's `d ≤ 3`). -/
private theorem witnessNet4D_stoichiometricSubspace_eq_top :
    witnessNet4D.stoichiometricSubspace = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hbasis : ∀ i : Fin 4, (fun s : Fin 4 => if s = i then (1 : ℝ) else 0) ∈
      witnessNet4D.stoichiometricSubspace := by
    intro i
    have h2 : (fun s : Fin 4 => if s = i then (2 : ℝ) else 0) ∈
        witnessNet4D.stoichiometricSubspace := by
      have hr : ∃ r : Fin 10, (fun s : Fin 4 =>
          (witnessNet4D.prod r s : ℝ) - witnessNet4D.src r s) =
          fun s => if s = i then (2 : ℝ) else 0 := by
        fin_cases i
        · exact ⟨⟨0, by omega⟩, by funext s; fin_cases s <;> norm_num [witnessNet4D, cZero, cTwo]⟩
        · exact ⟨⟨2, by omega⟩, by funext s; fin_cases s <;> norm_num [witnessNet4D, cZero, cTwo]⟩
        · exact ⟨⟨4, by omega⟩, by funext s; fin_cases s <;> norm_num [witnessNet4D, cZero, cTwo]⟩
        · exact ⟨⟨6, by omega⟩, by funext s; fin_cases s <;> norm_num [witnessNet4D, cZero, cTwo]⟩
      rcases hr with ⟨r, hr⟩
      rw [← hr]
      exact Submodule.subset_span ⟨r, rfl⟩
    have hs := witnessNet4D.stoichiometricSubspace.smul_mem (1 / 2 : ℝ) h2
    convert hs using 1
    funext s
    by_cases hsi : s = i <;> simp [hsi]
  have hv : v = ∑ i : Fin 4, v i • (fun s : Fin 4 => if s = i then (1 : ℝ) else 0) := by
    funext s
    simp [Finset.sum_apply]
  rw [hv]
  exact witnessNet4D.stoichiometricSubspace.sum_mem fun i _ =>
    witnessNet4D.stoichiometricSubspace.smul_mem (v i) (hbasis i)

private theorem witnessNet4D_finrank :
    Module.finrank ℝ witnessNet4D.stoichiometricSubspace = 4 := by
  rw [witnessNet4D_stoichiometricSubspace_eq_top, finrank_top, Module.finrank_fin_fun]

/-- `witnessNet4D` does NOT have a single linkage class (outside Anderson 2011). -/
private theorem witnessNet4D_not_hasOneLinkageClass :
    ¬ HasOneLinkageClass (toRealExponent witnessNet4D) := by
  intro hone
  have heqv := hone.2 (fun s => (cZero s : ℝ)) (Or.inl ⟨⟨0, by omega⟩, rfl⟩)
    (fun s => (cA s : ℝ)) (Or.inl ⟨⟨8, by omega⟩, rfl⟩)
  have hsum_even : ∀ u v : Fin 4 → ℝ,
      Relation.EqvGen (toRealExponent witnessNet4D).Reacts u v →
      ((∑ s : Fin 4, u s) = 3 ↔ (∑ s : Fin 4, v s) = 3) := by
    intro u v h
    induction h with
    | rel a b hab =>
      rcases hab with ⟨r, rfl, rfl⟩
      fin_cases r <;>
        norm_num [toRealExponent, witnessNet4D, cZero, cTwo, cA, cB, Fin.sum_univ_four]
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have h3 := (hsum_even _ _ heqv).mpr (by norm_num [cA, Fin.sum_univ_four])
  norm_num [cZero, Fin.sum_univ_four] at h3

/-- `witnessNet4D` is NOT globally strongly endotactic (outside GMS 2014 Thm 1.2). -/
private theorem witnessNet4D_not_isStronglyEndotactic :
    ¬ IsStronglyEndotactic (toRealExponent witnessNet4D) := by
  intro hse
  let w : Fin 4 → ℝ := fun _ => 1
  have hess : ∃ r : Fin 10, w ⬝ᵥ (toRealExponent witnessNet4D).reactionVector r ≠ 0 :=
    ⟨⟨0, by omega⟩, by
      norm_num [w, dotProduct, RealExponentNetwork.reactionVector, toRealExponent,
        witnessNet4D, cZero, cTwo, Fin.sum_univ_four]⟩
  obtain ⟨r, hneg, hmax⟩ := hse.2 w hess
  have hge3 : (3 : ℝ) ≤ w ⬝ᵥ (toRealExponent witnessNet4D).src r := by
    have h8 := hmax ⟨8, by omega⟩
    have hv8 : w ⬝ᵥ (toRealExponent witnessNet4D).src ⟨8, by omega⟩ = 3 := by
      norm_num [w, dotProduct, toRealExponent, witnessNet4D, cA, Fin.sum_univ_four]
    linarith
  fin_cases r <;>
    simp [w, dotProduct, RealExponentNetwork.reactionVector, toRealExponent,
      witnessNet4D, cZero, cTwo, cA, cB, Fin.sum_univ_four] at hneg hge3 <;>
    linarith

/-- Helper: every 3-element face `W ⊆ Fin 4` has a strongly endotactic projection
`restrictSpecies witnessNet4D W`. -/
private theorem witnessNet4D_restrict_isStronglyEndotactic (W : Finset (Fin 4))
    (hcard : W.card = 3) :
    IsStronglyEndotactic (restrictSpecies witnessNet4D W) := by
  have hwr : (restrictSpecies witnessNet4D W).IsWeaklyReversible := by
    intro r
    exact Relation.ReflTransGen.single ⟨rev10 r,
      by funext s; simp [restrictSpecies, witnessNet4D_src_rev],
      by funext s; simp [restrictSpecies, witnessNet4D_prod_rev]⟩
  refine ⟨isEndotactic_of_isWeaklyReversible hwr, ?_⟩
  intro w ⟨r₀, hr₀⟩
  -- Extend `w : W → ℝ` by `0` outside `W` to `v : Fin 4 → ℝ`
  let v : Fin 4 → ℝ := fun s => if h : s ∈ W then w ⟨s, h⟩ else 0
  have hdot_src : ∀ r : Fin 10, w ⬝ᵥ (restrictSpecies witnessNet4D W).src r =
      ∑ s : Fin 4, v s * (witnessNet4D.src r s : ℝ) := fun r => by
    have hzero : ∀ s ∈ (Finset.univ : Finset (Fin 4)), s ∉ W →
        v s * (witnessNet4D.src r s : ℝ) = 0 := fun s _ hs => by simp [v, hs]
    rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ W) hzero,
      ← Finset.sum_coe_sort W (fun s => v s * (witnessNet4D.src r s : ℝ))]
    refine Finset.sum_congr rfl fun s _ => by simp [v, restrictSpecies]
  have hdot_vec : ∀ r : Fin 10, w ⬝ᵥ (restrictSpecies witnessNet4D W).reactionVector r =
      ∑ s : Fin 4, v s * ((witnessNet4D.prod r s : ℝ) - witnessNet4D.src r s) := fun r => by
    have hzero : ∀ s ∈ (Finset.univ : Finset (Fin 4)), s ∉ W →
        v s * ((witnessNet4D.prod r s : ℝ) - witnessNet4D.src r s) = 0 := fun s _ hs => by
      simp [v, hs]
    rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ W) hzero,
      ← Finset.sum_coe_sort W
        (fun s => v s * ((witnessNet4D.prod r s : ℝ) - witnessNet4D.src r s))]
    refine Finset.sum_congr rfl fun s _ => by
      simp [v, restrictSpecies, RealExponentNetwork.reactionVector]
  -- At least one coordinate of `v` is zero (since `W.card = 3`), and not all are zero (`hr₀`)
  have hcard_compl : Wᶜ.card = 1 := by
    have := Finset.card_compl W
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcard_compl
  have hd_notW : d ∉ W := by
    have : d ∈ Wᶜ := hd ▸ Finset.mem_singleton_self d
    exact Finset.mem_compl.mp this
  have hvd0 : v d = 0 := by simp [v, hd_notW]
  have hv_zero : v 0 = 0 ∨ v 1 = 0 ∨ v 2 = 0 ∨ v 3 = 0 := by
    fin_cases d
    · exact Or.inl hvd0
    · exact Or.inr (Or.inl hvd0)
    · exact Or.inr (Or.inr (Or.inl hvd0))
    · exact Or.inr (Or.inr (Or.inr hvd0))
  have hv_nz : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 ∨ v 3 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hr₀
    rw [hdot_vec, Fin.sum_univ_four]
    simp [hall]
  -- Compute all 10 source dot products and reaction dot products explicitly in terms of `v 0..3`
  have hs0 : w ⬝ᵥ (restrictSpecies witnessNet4D W).src ⟨0, by omega⟩ = 0 := by
    rw [hdot_src, Fin.sum_univ_four]; simp [witnessNet4D, cZero]
  have hs1 : w ⬝ᵥ (restrictSpecies witnessNet4D W).src ⟨1, by omega⟩ = 2 * v 0 := by
    rw [hdot_src, Fin.sum_univ_four]; simp [witnessNet4D, cTwo]; ring
  have hs2 : w ⬝ᵥ (restrictSpecies witnessNet4D W).src ⟨2, by omega⟩ = 0 := by
    rw [hdot_src, Fin.sum_univ_four]; simp [witnessNet4D, cZero]
  have hs3 : w ⬝ᵥ (restrictSpecies witnessNet4D W).src ⟨3, by omega⟩ = 2 * v 1 := by
    rw [hdot_src, Fin.sum_univ_four]; simp [witnessNet4D, cTwo]; ring
  have hs4 : w ⬝ᵥ (restrictSpecies witnessNet4D W).src ⟨4, by omega⟩ = 0 := by
    rw [hdot_src, Fin.sum_univ_four]; simp [witnessNet4D, cZero]
  have hs5 : w ⬝ᵥ (restrictSpecies witnessNet4D W).src ⟨5, by omega⟩ = 2 * v 2 := by
    rw [hdot_src, Fin.sum_univ_four]; simp [witnessNet4D, cTwo]; ring
  have hs6 : w ⬝ᵥ (restrictSpecies witnessNet4D W).src ⟨6, by omega⟩ = 0 := by
    rw [hdot_src, Fin.sum_univ_four]; simp [witnessNet4D, cZero]
  have hs7 : w ⬝ᵥ (restrictSpecies witnessNet4D W).src ⟨7, by omega⟩ = 2 * v 3 := by
    rw [hdot_src, Fin.sum_univ_four]; simp [witnessNet4D, cTwo]; ring
  have hs8 : w ⬝ᵥ (restrictSpecies witnessNet4D W).src ⟨8, by omega⟩ = v 0 + v 1 + v 2 := by
    rw [hdot_src, Fin.sum_univ_four]; simp [witnessNet4D, cA]
  have hs9 : w ⬝ᵥ (restrictSpecies witnessNet4D W).src ⟨9, by omega⟩ = v 1 + v 2 + v 3 := by
    rw [hdot_src, Fin.sum_univ_four]; simp [witnessNet4D, cB]
  have hv0 : w ⬝ᵥ (restrictSpecies witnessNet4D W).reactionVector ⟨0, by omega⟩ = 2 * v 0 := by
    rw [hdot_vec, Fin.sum_univ_four]; simp [witnessNet4D, cZero, cTwo]; ring
  have hv1 : w ⬝ᵥ (restrictSpecies witnessNet4D W).reactionVector ⟨1, by omega⟩ = -2 * v 0 := by
    rw [hdot_vec, Fin.sum_univ_four]; simp [witnessNet4D, cZero, cTwo]; ring
  have hv2 : w ⬝ᵥ (restrictSpecies witnessNet4D W).reactionVector ⟨2, by omega⟩ = 2 * v 1 := by
    rw [hdot_vec, Fin.sum_univ_four]; simp [witnessNet4D, cZero, cTwo]; ring
  have hv3 : w ⬝ᵥ (restrictSpecies witnessNet4D W).reactionVector ⟨3, by omega⟩ = -2 * v 1 := by
    rw [hdot_vec, Fin.sum_univ_four]; simp [witnessNet4D, cZero, cTwo]; ring
  have hv4 : w ⬝ᵥ (restrictSpecies witnessNet4D W).reactionVector ⟨4, by omega⟩ = 2 * v 2 := by
    rw [hdot_vec, Fin.sum_univ_four]; simp [witnessNet4D, cZero, cTwo]; ring
  have hv5 : w ⬝ᵥ (restrictSpecies witnessNet4D W).reactionVector ⟨5, by omega⟩ = -2 * v 2 := by
    rw [hdot_vec, Fin.sum_univ_four]; simp [witnessNet4D, cZero, cTwo]; ring
  have hv6 : w ⬝ᵥ (restrictSpecies witnessNet4D W).reactionVector ⟨6, by omega⟩ = 2 * v 3 := by
    rw [hdot_vec, Fin.sum_univ_four]; simp [witnessNet4D, cZero, cTwo]; ring
  have hv7 : w ⬝ᵥ (restrictSpecies witnessNet4D W).reactionVector ⟨7, by omega⟩ = -2 * v 3 := by
    rw [hdot_vec, Fin.sum_univ_four]; simp [witnessNet4D, cZero, cTwo]; ring
  have hv8 : w ⬝ᵥ (restrictSpecies witnessNet4D W).reactionVector ⟨8, by omega⟩ = v 3 - v 0 := by
    rw [hdot_vec, Fin.sum_univ_four]; simp [witnessNet4D, cA, cB]; ring
  have hv9 : w ⬝ᵥ (restrictSpecies witnessNet4D W).reactionVector ⟨9, by omega⟩ = v 0 - v 3 := by
    rw [hdot_vec, Fin.sum_univ_four]; simp [witnessNet4D, cA, cB]; ring
  -- Helper to verify maximality across all 10 reactions by `linarith`
  have check_max : ∀ r : Fin 10,
      (0 ≤ w ⬝ᵥ (restrictSpecies witnessNet4D W).src r) →
      (2 * v 0 ≤ w ⬝ᵥ (restrictSpecies witnessNet4D W).src r) →
      (2 * v 1 ≤ w ⬝ᵥ (restrictSpecies witnessNet4D W).src r) →
      (2 * v 2 ≤ w ⬝ᵥ (restrictSpecies witnessNet4D W).src r) →
      (2 * v 3 ≤ w ⬝ᵥ (restrictSpecies witnessNet4D W).src r) →
      (v 0 + v 1 + v 2 ≤ w ⬝ᵥ (restrictSpecies witnessNet4D W).src r) →
      (v 1 + v 2 + v 3 ≤ w ⬝ᵥ (restrictSpecies witnessNet4D W).src r) →
      ∀ r' : Fin 10, w ⬝ᵥ (restrictSpecies witnessNet4D W).src r' ≤
        w ⬝ᵥ (restrictSpecies witnessNet4D W).src r := by
    intro r h0 h1 h2 h3 h4 h5 h6 r'
    fin_cases r' <;> linarith [hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9]
  -- Let `M = max(0, 2v0, 2v1, 2v2, 2v3)` be the maximum over LC1
  set M := max (max 0 (max (2 * v 0) (2 * v 1))) (max (2 * v 2) (2 * v 3))
  have hM0 : 0 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hMv0 : 2 * v 0 ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hMv1 : 2 * v 1 ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hMv2 : 2 * v 2 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMv3 : 2 * v 3 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  by_cases h8 : M < v 0 + v 1 + v 2 ∧ v 1 + v 2 + v 3 < v 0 + v 1 + v 2
  · refine ⟨⟨8, by omega⟩, by rw [hv8]; linarith,
      check_max _ (by rw [hs8]; linarith) (by rw [hs8]; linarith) (by rw [hs8]; linarith)
        (by rw [hs8]; linarith) (by rw [hs8]; linarith) (by rw [hs8]) (by rw [hs8]; linarith)⟩
  by_cases h9 : M < v 1 + v 2 + v 3 ∧ v 0 + v 1 + v 2 < v 1 + v 2 + v 3
  · refine ⟨⟨9, by omega⟩, by rw [hv9]; linarith,
      check_max _ (by rw [hs9]; linarith) (by rw [hs9]; linarith) (by rw [hs9]; linarith)
        (by rw [hs9]; linarith) (by rw [hs9]; linarith) (by rw [hs9]; linarith) (by rw [hs9])⟩
  have hlc2_le : v 0 + v 1 + v 2 ≤ M ∧ v 1 + v 2 + v 3 ≤ M := by
    by_cases hcmp : v 0 + v 1 + v 2 < v 1 + v 2 + v 3
    · have h9le : v 1 + v 2 + v 3 ≤ M := by
        by_contra hlt; push Not at hlt; exact h9 ⟨hlt, hcmp⟩
      exact ⟨by linarith, h9le⟩
    · by_cases hcmp' : v 1 + v 2 + v 3 < v 0 + v 1 + v 2
      · have h8le : v 0 + v 1 + v 2 ≤ M := by
          by_contra hlt; push Not at hlt; exact h8 ⟨hlt, hcmp'⟩
        exact ⟨h8le, by linarith⟩
      · have heq : v 0 + v 1 + v 2 = v 1 + v 2 + v 3 := by linarith
        rcases hv_zero with h | h | h | h <;> constructor <;> linarith
  have hM_eq : M = 0 ∨ M = 2 * v 0 ∨ M = 2 * v 1 ∨ M = 2 * v 2 ∨ M = 2 * v 3 := by
    simp only [M]
    rcases max_choice (max 0 (max (2 * v 0) (2 * v 1))) (max (2 * v 2) (2 * v 3)) with h | h <;>
      rw [h]
    · rcases max_choice 0 (max (2 * v 0) (2 * v 1)) with h1 | h1 <;> rw [h1]
      · exact Or.inl rfl
      · rcases max_choice (2 * v 0) (2 * v 1) with h2 | h2 <;> rw [h2]
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
    · rcases max_choice (2 * v 2) (2 * v 3) with h1 | h1 <;> rw [h1]
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  by_cases hMpos : 0 < M
  · rcases hM_eq with h0 | h1 | h2 | h3 | h4
    · linarith
    · refine ⟨⟨1, by omega⟩, by rw [hv1]; linarith,
        check_max _ (by rw [hs1]; linarith) (by rw [hs1]) (by rw [hs1]; linarith)
          (by rw [hs1]; linarith) (by rw [hs1]; linarith)
          (by rw [hs1]; linarith [hlc2_le.1]) (by rw [hs1]; linarith [hlc2_le.2])⟩
    · refine ⟨⟨3, by omega⟩, by rw [hv3]; linarith,
        check_max _ (by rw [hs3]; linarith) (by rw [hs3]; linarith) (by rw [hs3])
          (by rw [hs3]; linarith) (by rw [hs3]; linarith)
          (by rw [hs3]; linarith [hlc2_le.1]) (by rw [hs3]; linarith [hlc2_le.2])⟩
    · refine ⟨⟨5, by omega⟩, by rw [hv5]; linarith,
        check_max _ (by rw [hs5]; linarith) (by rw [hs5]; linarith) (by rw [hs5]; linarith)
          (by rw [hs5]) (by rw [hs5]; linarith)
          (by rw [hs5]; linarith [hlc2_le.1]) (by rw [hs5]; linarith [hlc2_le.2])⟩
    · refine ⟨⟨7, by omega⟩, by rw [hv7]; linarith,
        check_max _ (by rw [hs7]; linarith) (by rw [hs7]; linarith) (by rw [hs7]; linarith)
          (by rw [hs7]; linarith) (by rw [hs7])
          (by rw [hs7]; linarith [hlc2_le.1]) (by rw [hs7]; linarith [hlc2_le.2])⟩
  · -- `M = 0`, so `v 0, v 1, v 2, v 3 ≤ 0`, and by `hv_nz` one of them is strictly negative!
    have hMzero : M = 0 := le_antisymm (not_lt.mp hMpos) hM0
    rcases hv_nz with h0 | h1 | h2 | h3
    · refine ⟨⟨0, by omega⟩, by rw [hv0]; linarith [lt_of_le_of_ne (by linarith : v 0 ≤ 0) h0],
        check_max _ (by rw [hs0]) (by rw [hs0]; linarith) (by rw [hs0]; linarith)
          (by rw [hs0]; linarith) (by rw [hs0]; linarith)
          (by rw [hs0]; linarith [hlc2_le.1]) (by rw [hs0]; linarith [hlc2_le.2])⟩
    · refine ⟨⟨2, by omega⟩, by rw [hv2]; linarith [lt_of_le_of_ne (by linarith : v 1 ≤ 0) h1],
        check_max _ (by rw [hs2]) (by rw [hs2]; linarith) (by rw [hs2]; linarith)
          (by rw [hs2]; linarith) (by rw [hs2]; linarith)
          (by rw [hs2]; linarith [hlc2_le.1]) (by rw [hs2]; linarith [hlc2_le.2])⟩
    · refine ⟨⟨4, by omega⟩, by rw [hv4]; linarith [lt_of_le_of_ne (by linarith : v 2 ≤ 0) h2],
        check_max _ (by rw [hs4]) (by rw [hs4]; linarith) (by rw [hs4]; linarith)
          (by rw [hs4]; linarith) (by rw [hs4]; linarith)
          (by rw [hs4]; linarith [hlc2_le.1]) (by rw [hs4]; linarith [hlc2_le.2])⟩
    · refine ⟨⟨6, by omega⟩, by rw [hv6]; linarith [lt_of_le_of_ne (by linarith : v 3 ≤ 0) h3],
        check_max _ (by rw [hs6]) (by rw [hs6]; linarith) (by rw [hs6]; linarith)
          (by rw [hs6]; linarith) (by rw [hs6]; linarith)
          (by rw [hs6]; linarith [hlc2_le.1]) (by rw [hs6]; linarith [hlc2_le.2])⟩

/-- **The Global Attractor Conjecture holds for `witnessNet4D`** — a 4-dimensional, 2-linkage,
non-strongly-endotactic complex-balanced network outside Anderson (2011), Pantea (2012), and
Gopalkrishnan–Miller–Shiu (2014). -/
theorem witnessNet4D_globalAttractor {x₀ : Fin 4 → ℝ} (hx₀ : ∀ s, 0 < x₀ s) :
    ∃! ceq : Fin 4 → ℝ, (∀ s, 0 < ceq s) ∧ ceq - x₀ ∈ witnessNet4D.stoichiometricSubspace ∧
      witnessNet4D.massActionField (fun _ => 1) ceq = 0 ∧
      witnessNet4D.IsComplexBalanced (fun _ => 1) ceq ∧
      ∀ x : ℝ → Fin 4 → ℝ, x 0 = x₀ →
        (∀ t, 0 ≤ t → HasDerivAt x (witnessNet4D.massActionField (fun _ => 1) (x t)) t) →
        Tendsto x atTop (𝓝 ceq) := by
  refine globalAttractor_of_finrank_le_four witnessNet4D witnessNet4D_finrank.le
    (fun _ => one_pos) (fun _ => one_pos) witnessNet4D_isComplexBalanced ?_ hx₀
  intro W _ hdimW
  refine Or.inr (witnessNet4D_restrict_isStronglyEndotactic W ?_)
  have htop : witnessNet4D.stoichiometricSubspace.map (restrictTo W) = ⊤ := by
    rw [witnessNet4D_stoichiometricSubspace_eq_top, Submodule.map_top, LinearMap.range_eq_top]
    intro y
    exact ⟨fun s => if h : s ∈ W then y ⟨s, h⟩ else 0, by
      funext s; simp [restrictTo, s.2]⟩
  rw [htop, finrank_top, Module.finrank_pi, Fintype.card_coe] at hdimW
  exact hdimW

end Witness4D
