/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Connectivity of Cayley graphs

We prove that the Cayley graph `SimpleGraph.mulCayley S` of a group `G` with generating set `S` is
connected if and only if `Subgroup.closure S = ⊤`.
-/

namespace MathlibExt.Combinatorics.CayleyConnected

private lemma inv_mul_mem_closure_of_walk {G : Type*} [Group G] {S : Set G} {u v : G}
    (p : (SimpleGraph.mulCayley S).Walk u v) : u⁻¹ * v ∈ Subgroup.closure S := by
  induction p with
  | nil =>
    simp
  | @cons u v w hadj _ ih =>
    have huv : u⁻¹ * v ∈ Subgroup.closure S := by
      rcases ((SimpleGraph.mulCayley_adj S u v).mp hadj).2 with h | h
      · exact Subgroup.subset_closure h
      · have hinv : (v⁻¹ * u)⁻¹ ∈ Subgroup.closure S :=
          (Subgroup.closure S).inv_mem (Subgroup.subset_closure h)
        simpa [mul_inv_rev] using hinv
    have hmul : (u⁻¹ * v) * (v⁻¹ * w) ∈ Subgroup.closure S :=
      (Subgroup.closure S).mul_mem huv ih
    simpa [mul_assoc] using hmul

private lemma reachable_mul_of_mem_closure {G : Type*} [Group G] {S : Set G} {g : G}
    (hg : g ∈ Subgroup.closure S) :
    ∀ x : G, (SimpleGraph.mulCayley S).Reachable x (x * g) := by
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
  · intro s hs x
    by_cases h : x = x * s
    · rw [← h]
    · exact SimpleGraph.Adj.reachable <|
        (SimpleGraph.mulCayley_adj S x (x * s)).mpr ⟨h, Or.inl (by simp [hs])⟩
  · intro x
    simp
  · intro a b _ _ iha ihb x
    exact (iha x).trans (by rw [← mul_assoc]; exact ihb (x * a))
  · intro a _ iha x
    have h := iha (x * a⁻¹)
    rw [mul_assoc, inv_mul_cancel, mul_one] at h
    exact h.symm

@[expose] public section

/-- The Cayley graph `SimpleGraph.mulCayley S` of a group `G` is connected if and only if `S`
generates `G`. -/
public theorem mulCayley_connected_iff_closure_eq_top
    {G : Type*} [Group G] (S : Set G) :
    (SimpleGraph.mulCayley S).Connected ↔ Subgroup.closure S = ⊤ := by
  constructor
  · intro hconn
    rw [Subgroup.eq_top_iff']
    intro g
    obtain ⟨w⟩ := hconn 1 g
    simpa using inv_mul_mem_closure_of_walk w
  · intro htop
    refine ⟨fun u v => ?_⟩
    have huv : u⁻¹ * v ∈ Subgroup.closure S := by rw [htop]; trivial
    have hreach := reachable_mul_of_mem_closure huv u
    simpa [mul_inv_cancel_left] using hreach

end

end MathlibExt.Combinatorics.CayleyConnected
