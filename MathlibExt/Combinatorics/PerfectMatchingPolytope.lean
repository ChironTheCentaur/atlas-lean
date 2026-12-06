/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.MatchingPolytope
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edmonds' perfect matching polytope theorem

`perfectMatchingPolytope_eq` characterizes the convex hull of the incidence vectors of perfect
matchings of a finite simple graph `G` by nonnegativity, exact vertex degree constraints
`x(δ(v)) = 1`, and odd cut inequalities `x(δ(U)) ≥ 1` for every odd vertex set `U`.

The proof reduces directly to `matchingPolytope_eq`: under the exact degree constraints
`x(δ(v)) = 1`, double counting over `v ∈ U` gives `|U| = 2 x(E[U]) + x(δ(U))`, making the odd-cut
constraints equivalent to the odd-set constraints of `matchingPolytope_eq`. Every convex
combination of matching incidence vectors satisfying `x(δ(v)) = 1` must put positive weight only
on matchings with full degree at every vertex, i.e., perfect matchings.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.MatchingPolytopeWanted

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def pmFeasible : Set (G.edgeSet → ℝ) :=
  {x | (∀ e, 0 ≤ x e) ∧
    (∀ v : V, ∑ e ∈ univ.filter (fun e : G.edgeSet => v ∈ (e : Sym2 V)), x e = 1) ∧
    ∀ U : Finset V, Odd U.card →
      1 ≤ ∑ e ∈ univ.filter (fun e : G.edgeSet =>
        (e : Sym2 V) ∉ U.sym2 ∧ (e : Sym2 V) ∉ (univ \ U).sym2), x e}

private theorem pmFeasible_convex : Convex ℝ (pmFeasible G) := by
  intro x hx y hy a b ha hb hab
  have sum_eq (S : Finset G.edgeSet) (c : ℝ)
      (hx' : ∑ e ∈ S, x e = c) (hy' : ∑ e ∈ S, y e = c) :
      ∑ e ∈ S, (a • x + b • y) e = c := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hx', hy']
    rw [← add_mul, hab, one_mul]
  have sum_ge (S : Finset G.edgeSet) (c : ℝ)
      (hx' : c ≤ ∑ e ∈ S, x e) (hy' : c ≤ ∑ e ∈ S, y e) :
      c ≤ ∑ e ∈ S, (a • x + b • y) e := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
    calc
      c = a * c + b * c := by rw [← add_mul, hab, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
  exact ⟨fun e => add_nonneg (mul_nonneg ha (hx.1 e)) (mul_nonneg hb (hy.1 e)),
    fun v => sum_eq _ _ (hx.2.1 v) (hy.2.1 v),
    fun U hU => sum_ge _ _ (hx.2.2 U hU) (hy.2.2 U hU)⟩

private theorem sum_deg_eq_two_mul_internal_add_cut (x : G.edgeSet → ℝ) (U : Finset V) :
    ∑ v ∈ U, ∑ e ∈ univ.filter (fun e : G.edgeSet => v ∈ (e : Sym2 V)), x e =
      2 * ∑ e ∈ univ.filter (fun e : G.edgeSet => (e : Sym2 V) ∈ U.sym2), x e +
      ∑ e ∈ univ.filter (fun e : G.edgeSet =>
        (e : Sym2 V) ∉ U.sym2 ∧ (e : Sym2 V) ∉ (univ \ U).sym2), x e := by
  simp only [sum_filter, mul_sum, ← sum_add_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  rintro ⟨s, hs⟩ _
  induction s using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := G.ne_of_adj hs
    have hmemU : s(a, b) ∈ U.sym2 ↔ a ∈ U ∧ b ∈ U := by
      simp [Finset.mem_sym2_iff]
    have hmemC : s(a, b) ∈ (univ \ U).sym2 ↔ a ∉ U ∧ b ∉ U := by
      simp [Finset.mem_sym2_iff]
    rw [← sum_filter]
    by_cases ha : a ∈ U <;> by_cases hb : b ∈ U
    · have hfilt : U.filter (fun v => v ∈ s(a, b)) = {a, b} := by
        ext v
        simp only [mem_filter, Sym2.mem_iff, mem_insert, mem_singleton]
        constructor
        · rintro ⟨_, rfl | rfl⟩ <;> simp
        · rintro (rfl | rfl) <;> simp [ha, hb]
      rw [hfilt, sum_pair hab]
      simp only [hmemU, hmemC, ha, hb, and_self, ↓reduceIte, not_true_eq_false, false_and, add_zero]
      ring
    · have hfilt : U.filter (fun v => v ∈ s(a, b)) = {a} := by
        ext v
        simp only [mem_filter, Sym2.mem_iff, mem_singleton]
        constructor
        · rintro ⟨hv, rfl | rfl⟩
          · rfl
          · exact absurd hv hb
        · rintro rfl
          exact ⟨ha, Or.inl rfl⟩
      rw [hfilt, sum_singleton]
      simp [hmemU, hmemC, ha, hb]
    · have hfilt : U.filter (fun v => v ∈ s(a, b)) = {b} := by
        ext v
        simp only [mem_filter, Sym2.mem_iff, mem_singleton]
        constructor
        · rintro ⟨hv, rfl | rfl⟩
          · exact absurd hv ha
          · rfl
        · rintro rfl
          exact ⟨hb, Or.inr rfl⟩
      rw [hfilt, sum_singleton]
      simp [hmemU, hmemC, ha, hb]
    · have hfilt : U.filter (fun v => v ∈ s(a, b)) = ∅ := by
        ext v
        simp only [mem_filter, Sym2.mem_iff, notMem_empty, iff_false, not_and]
        rintro hv (rfl | rfl)
        · exact ha hv
        · exact hb hv
      rw [hfilt, sum_empty]
      simp [hmemU, hmemC, ha, hb]

private theorem deg_edgeIncidence_eq_one_of_isPerfectMatching {M : G.Subgraph}
    (hM : M.IsPerfectMatching) (v : V) :
    ∑ e ∈ univ.filter (fun e : G.edgeSet => v ∈ (e : Sym2 V)), edgeIncidence G M e = 1 := by
  classical
  obtain ⟨w, hvw, huniq⟩ := hM.1 (hM.2 v)
  let e₀ : G.edgeSet := ⟨s(v, w), M.adj_sub hvw⟩
  have he₀_mem : e₀ ∈ univ.filter (fun e : G.edgeSet => v ∈ (e : Sym2 V)) := by
    simp [e₀]
  rw [Finset.sum_eq_single e₀]
  · simp [edgeIncidence, e₀, hvw]
  · intro e he hne
    have hv : v ∈ (e : Sym2 V) := (mem_filter.mp he).2
    simp only [edgeIncidence, ite_eq_right_iff]
    intro hMe
    obtain ⟨u, hu⟩ := Sym2.mem_iff_exists.mp hv
    rw [hu] at hMe
    have huw : u = w := huniq u hMe
    exact absurd (Subtype.ext (hu.trans (huw ▸ rfl))) hne
  · intro h
    exact absurd he₀_mem h

private theorem isPerfectMatching_of_deg_eq_one {M : G.Subgraph} (hM : M.IsMatching)
    (hdeg : ∀ v : V,
      ∑ e ∈ univ.filter (fun e : G.edgeSet => v ∈ (e : Sym2 V)), edgeIncidence G M e = 1) :
    M.IsPerfectMatching := by
  refine ⟨hM, fun v => ?_⟩
  have hne : ∑ e ∈ univ.filter (fun e : G.edgeSet => v ∈ (e : Sym2 V)),
      edgeIncidence G M e ≠ 0 := by
    rw [hdeg v]
    norm_num
  obtain ⟨e, he, hval⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hMe : (e : Sym2 V) ∈ M.edgeSet := by
    by_contra hnot
    exact hval (by simp [edgeIncidence, hnot])
  obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp (mem_filter.mp he).2
  rw [hw] at hMe
  exact M.edge_vert hMe

/-- **Edmonds' perfect matching polytope theorem.** The perfect matching polytope of a finite graph
is the set of `x ∈ ℝ^E` with `x ≥ 0`, `x(δ(v)) = 1` for every vertex `v`, and `x(δ(U)) ≥ 1` for
every vertex set `U` of odd size, where `δ(U)` is the set of edges with exactly one end in `U`
(Schrijver, *A Course in Combinatorial Optimization*, §5.4, Corollary 5.6a). -/
theorem perfectMatchingPolytope_eq :
    perfectMatchingPolytope G =
      {x | (∀ e, 0 ≤ x e) ∧
        (∀ v : V, ∑ e ∈ univ.filter (fun e : G.edgeSet => v ∈ (e : Sym2 V)), x e = 1) ∧
        ∀ U : Finset V, Odd U.card →
          1 ≤ ∑ e ∈ univ.filter (fun e : G.edgeSet =>
            (e : Sym2 V) ∉ U.sym2 ∧ (e : Sym2 V) ∉ (univ \ U).sym2), x e} := by
  classical
  change perfectMatchingPolytope G = pmFeasible G
  apply Set.Subset.antisymm
  · apply convexHull_min _ (pmFeasible_convex G)
    rintro _ ⟨M, hM, rfl⟩
    have hmem : edgeIncidence G M ∈ matchingPolytope G :=
      subset_convexHull ℝ _ ⟨M, hM.1, rfl⟩
    rw [matchingPolytope_eq] at hmem
    have hdeg := deg_edgeIncidence_eq_one_of_isPerfectMatching G hM
    refine ⟨hmem.1, hdeg, fun U hU => ?_⟩
    have hcnt := sum_deg_eq_two_mul_internal_add_cut G (edgeIncidence G M) U
    simp only [hdeg, sum_const, nsmul_eq_mul, mul_one] at hcnt
    have hint := hmem.2.2 U hU
    obtain ⟨k, hk⟩ := hU
    have hdiv : U.card / 2 = k := by omega
    rw [hdiv] at hint
    have hcard : (U.card : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
    linarith
  · intro x hx
    have hx_match : x ∈ matchingPolytope G := by
      rw [matchingPolytope_eq]
      refine ⟨hx.1, fun v => (hx.2.1 v).le, fun U hU => ?_⟩
      have hcnt := sum_deg_eq_two_mul_internal_add_cut G x U
      simp only [hx.2.1, sum_const, nsmul_eq_mul, mul_one] at hcnt
      have hcut := hx.2.2 U hU
      obtain ⟨k, hk⟩ := hU
      have hdiv : U.card / 2 = k := by omega
      rw [hdiv]
      have hcard : (U.card : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
      linarith
    rw [matchingPolytope, _root_.convexHull_eq] at hx_match
    obtain ⟨ι, t, w, z, hw0, hw1, hz, hcm⟩ := hx_match
    let t' := t.filter (fun i => 0 < w i)
    have hsum_w : ∑ i ∈ t', w i = 1 := by
      rw [← hw1]
      apply Finset.sum_subset (filter_subset ..)
      intro i hi hnot
      have hle : w i ≤ 0 := not_lt.mp (fun h => hnot (mem_filter.mpr ⟨hi, h⟩))
      exact le_antisymm hle (hw0 i hi)
    have hcm' : t'.centerMass w z = x := by
      rw [← hcm, Finset.centerMass, Finset.centerMass, hsum_w, hw1, inv_one, one_smul, one_smul]
      apply Finset.sum_subset (filter_subset ..)
      intro i hi hnot
      have hle : w i ≤ 0 := not_lt.mp (fun h => hnot (mem_filter.mpr ⟨hi, h⟩))
      rw [le_antisymm hle (hw0 i hi), zero_smul]
    have hz_pm : ∀ i ∈ t', z i ∈ {y | ∃ M : G.Subgraph, M.IsPerfectMatching ∧
        y = edgeIncidence G M} := by
      intro i hi
      obtain ⟨M, hM, hzi⟩ := hz i (mem_filter.mp hi).1
      refine ⟨M, isPerfectMatching_of_deg_eq_one G hM fun v => ?_, hzi⟩
      have hle_all : ∀ j ∈ t',
          ∑ e ∈ univ.filter (fun e : G.edgeSet => v ∈ (e : Sym2 V)), z j e ≤ 1 := by
        intro j hj
        obtain ⟨N, hN, hzj⟩ := hz j (mem_filter.mp hj).1
        have hNmem : z j ∈ matchingPolytope G := subset_convexHull ℝ _ ⟨N, hN, hzj⟩
        rw [matchingPolytope_eq] at hNmem
        exact hNmem.2.1 v
      have hsum_zero : ∑ j ∈ t', w j *
          (1 - ∑ e ∈ univ.filter (fun e : G.edgeSet => v ∈ (e : Sym2 V)), z j e) = 0 := by
        have hx_eval : ∀ e : G.edgeSet, x e = ∑ j ∈ t', w j * z j e := by
          intro e
          rw [← hcm', Finset.centerMass, hsum_w, inv_one, one_smul, Finset.sum_apply]
          simp [Pi.smul_apply]
        have hdegx : ∑ j ∈ t', w j *
            ∑ e ∈ univ.filter (fun e : G.edgeSet => v ∈ (e : Sym2 V)), z j e = 1 := by
          calc
            ∑ j ∈ t', w j * ∑ e ∈ univ.filter (fun e : G.edgeSet => v ∈ (e : Sym2 V)), z j e
                = ∑ j ∈ t', ∑ e ∈ univ.filter (fun e : G.edgeSet => v ∈ (e : Sym2 V)),
                    w j * z j e := by
                  apply sum_congr rfl
                  intro j _
                  rw [mul_sum]
            _ = ∑ e ∈ univ.filter (fun e : G.edgeSet => v ∈ (e : Sym2 V)),
                  ∑ j ∈ t', w j * z j e := sum_comm
            _ = ∑ e ∈ univ.filter (fun e : G.edgeSet => v ∈ (e : Sym2 V)), x e := by
                  apply sum_congr rfl
                  intro e _
                  exact (hx_eval e).symm
            _ = 1 := hx.2.1 v
        calc
          ∑ j ∈ t', w j *
              (1 - ∑ e ∈ univ.filter (fun e : G.edgeSet => v ∈ (e : Sym2 V)), z j e)
              = ∑ j ∈ t', (w j - w j *
                  ∑ e ∈ univ.filter (fun e : G.edgeSet => v ∈ (e : Sym2 V)), z j e) := by
                apply sum_congr rfl
                intro j _
                ring
          _ = ∑ j ∈ t', w j - ∑ j ∈ t', w j *
                ∑ e ∈ univ.filter (fun e : G.edgeSet => v ∈ (e : Sym2 V)), z j e :=
                sum_sub_distrib ..
          _ = 1 - 1 := by rw [hsum_w, hdegx]
          _ = 0 := sub_self 1
      have hterm_zero : w i *
          (1 - ∑ e ∈ univ.filter (fun e : G.edgeSet => v ∈ (e : Sym2 V)), z i e) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j hj =>
          mul_nonneg (mem_filter.mp hj).2.le (sub_nonneg.mpr (hle_all j hj))).mp hsum_zero i hi
      have hwi_ne : w i ≠ 0 := (mem_filter.mp hi).2.ne'
      have hsub : 1 - ∑ e ∈ univ.filter (fun e : G.edgeSet => v ∈ (e : Sym2 V)), z i e = 0 :=
        (mul_eq_zero.mp hterm_zero).resolve_left hwi_ne
      rw [← hzi]
      linarith
    rw [← hcm']
    exact t'.centerMass_mem_convexHull (fun i hi => (mem_filter.mp hi).2.le)
      (hsum_w.symm ▸ zero_lt_one) hz_pm

end MathlibExt.Combinatorics.MatchingPolytopeWanted
