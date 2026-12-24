/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Layout

/-!
# General 2-class layouts for `markedData_tab` (`BB7-T2a` and any 2-class `cls2 N` system)

Proves the type and weight conditions of `markedData_tab`:
- `layout_cls2_m2`: for `cls2 (n := N + 2) N` with `3 ≤ N` (e.g. `(25, 2)` of `Cert2725F`),
  pair types `[(0,0), (0,1), (1,1)]`, triple types `[(0,0,0), (0,0,1), (0,1,1)]`;
- `layout_cls2_full`: for `cls2 (n := N + m) N` with `3 ≤ N` and `3 ≤ m` (e.g. `(20, 7)` and
  `(20, 6)` of `Cert2720F`), pair types `[(0,0), (0,1), (1,1)]` and all four triple types
  `[(0,0,0), (0,0,1), (0,1,1), (1,1,1)]`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false

namespace D4Packing.CasePairs.T2a

open Finset D4Packing.MarkedBridge D4Packing.Marked D4Packing.CasePairs.T2d
open scoped Classical

/-- All four triple types of a 2-class system with `n₀ ≥ 3` and `n₁ ≥ 3`. -/
def tsFull : List (Fin 2 × Fin 2 × Fin 2) :=
  [(0, 0, 0), (0, 0, 1), (0, 1, 1), (1, 1, 1)]

theorem wT_full (a b d : Fin 2) : wT tsFull a b d = 1 := by
  fin_cases a <;> fin_cases b <;> fin_cases d <;>
    simp [wT, tsFull, perms3, ind, mT] <;> norm_num

theorem side_full : ∀ t ∈ tsFull, ∀ e, (psM2.map fun p => ind (sideT t e = p)).sum = 1 := by
  intro t ht e
  simp only [tsFull, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> fin_cases e <;> simp [psM2, sideT, ind]

theorem edge_full {N m : ℕ} : ∀ p ∈ psM2, ∀ q,
    ncl (cls2 (n := N + m) N) q - ind (p.1 = q) - ind (p.2 = q) = 0 ∨ wE tsFull p q = 1 := by
  intro p hp q
  simp only [psM2, List.mem_cons, List.not_mem_nil, or_false] at hp
  right
  rcases hp with rfl | rfl | rfl <;> fin_cases q <;>
    simp [-Finset.sum_boole, wE, tsFull, sideT, thirdT, cntS, ind, Fin.sum_univ_three] <;>
    norm_num

theorem edge_m2_gen {N : ℕ} : ∀ p ∈ psM2, ∀ q,
    ncl (cls2 (n := N + 2) N) q - ind (p.1 = q) - ind (p.2 = q) = 0 ∨ wE tsM2 p q = 1 := by
  intro p hp q
  simp only [psM2, List.mem_cons, List.not_mem_nil, or_false] at hp
  rw [ncl_cls2 (by omega)]
  rcases hp with rfl | rfl | rfl <;> fin_cases q <;>
    simp [-Finset.sum_boole, wE, tsM2, sideT, thirdT, cntS, ind, Fin.sum_univ_three] <;>
    norm_num

/-- **Type conditions for any 2-class system `cls2 (n := N + 2) N` with `3 ≤ N`.** -/
theorem layout_cls2_m2 {N : ℕ} (hN : 3 ≤ N) (S : System (Fin 2) (Fin (N + 2)))
    (hc : S.cls = cls2 (n := N + 2) N) :
    (∀ p ∈ psM2, (S.pairTuples p.1 p.2).Nonempty) ∧
    (∀ t ∈ tsM2, (S.tripleTuples t.1 t.2.1 t.2.2).Nonempty) ∧
    (∀ i j, i ≠ j → wP psM2 (S.cls i) (S.cls j) = 1) ∧
    (∀ i j l, i ≠ j → i ≠ l → j ≠ l → wT tsM2 (S.cls i) (S.cls j) (S.cls l) = 1) ∧
    (∀ t ∈ tsM2, ∀ e, (psM2.map fun p => ind (sideT t e = p)).sum = 1) ∧
    (∀ p ∈ psM2, ∀ q, ncl S.cls q - ind (p.1 = q) - ind (p.2 = q) = 0 ∨ wE tsM2 p q = 1) ∧
    (∀ q, ncl S.cls q = if q = 0 then (N : ℝ) else 2) := by
  have three : ∀ i j l : Fin (N + 2), i ≠ j → i ≠ l → j ≠ l →
      ¬ (S.cls i = 1 ∧ S.cls j = 1 ∧ S.cls l = 1) := fun i j l h1 h2 h3 h => by
    rw [hc] at h
    simp only [cls2] at h
    split_ifs at h with hi hj hl <;>
      first | exact absurd h (by decide) |
        (have := i.isLt; have := j.isLt; have := l.isLt
         have hij : i.val ≠ j.val := fun e => h1 (Fin.ext e)
         have hil : i.val ≠ l.val := fun e => h2 (Fin.ext e)
         have hjl : j.val ≠ l.val := fun e => h3 (Fin.ext e)
         omega)
  refine ⟨?_, ?_, fun i j _ => wP_m2 _ _,
    fun i j l h1 h2 h3 => wT_m2 _ _ _ (three i j l h1 h2 h3), side_m2,
    by rw [hc]; exact edge_m2_gen, fun q => by
      rw [hc, ncl_cls2 (by omega)]; split_ifs <;> simp⟩
  · intro p hp
    simp only [psM2, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
      simp [System.pairTuples, hc, cls2, show 0 < N by omega, show 1 < N by omega]
    · refine ⟨(⟨0, by omega⟩, ⟨N, by omega⟩), ?_⟩
      simp [System.pairTuples, hc, cls2, show 0 < N by omega]; omega
    · refine ⟨(⟨N, by omega⟩, ⟨N + 1, by omega⟩), ?_⟩
      simp [System.pairTuples, hc, cls2]
  · intro t ht
    simp only [tsM2, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩), ?_⟩
      simp [System.tripleTuples, hc, cls2, show 0 < N by omega, show 1 < N by omega,
        show 2 < N by omega]
    · refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨N, by omega⟩), ?_⟩
      simp [System.tripleTuples, hc, cls2, show 0 < N by omega, show 1 < N by omega]; omega
    · refine ⟨(⟨0, by omega⟩, ⟨N, by omega⟩, ⟨N + 1, by omega⟩), ?_⟩
      simp [System.tripleTuples, hc, cls2, show 0 < N by omega]; omega

/-- **Type conditions for any 2-class system `cls2 (n := N + m) N` with `3 ≤ N` and `3 ≤ m`.** -/
theorem layout_cls2_full {N m : ℕ} (hN : 3 ≤ N) (hm : 3 ≤ m) (S : System (Fin 2) (Fin (N + m)))
    (hc : S.cls = cls2 (n := N + m) N) :
    (∀ p ∈ psM2, (S.pairTuples p.1 p.2).Nonempty) ∧
    (∀ t ∈ tsFull, (S.tripleTuples t.1 t.2.1 t.2.2).Nonempty) ∧
    (∀ i j, i ≠ j → wP psM2 (S.cls i) (S.cls j) = 1) ∧
    (∀ i j l, i ≠ j → i ≠ l → j ≠ l → wT tsFull (S.cls i) (S.cls j) (S.cls l) = 1) ∧
    (∀ t ∈ tsFull, ∀ e, (psM2.map fun p => ind (sideT t e = p)).sum = 1) ∧
    (∀ p ∈ psM2, ∀ q, ncl S.cls q - ind (p.1 = q) - ind (p.2 = q) = 0 ∨ wE tsFull p q = 1) ∧
    (∀ q, ncl S.cls q = if q = 0 then (N : ℝ) else (m : ℝ)) := by
  refine ⟨?_, ?_, fun i j _ => wP_m2 _ _, fun i j l _ _ _ => wT_full _ _ _, side_full,
    by rw [hc]; exact edge_full, fun q => by
      rw [hc, ncl_cls2 (by omega)]; split_ifs <;> simp⟩
  · intro p hp
    simp only [psM2, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
      simp [System.pairTuples, hc, cls2, show 0 < N by omega, show 1 < N by omega]
    · refine ⟨(⟨0, by omega⟩, ⟨N, by omega⟩), ?_⟩
      simp [System.pairTuples, hc, cls2, show 0 < N by omega]; omega
    · refine ⟨(⟨N, by omega⟩, ⟨N + 1, by omega⟩), ?_⟩
      simp [System.pairTuples, hc, cls2]
  · intro t ht
    simp only [tsFull, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩), ?_⟩
      simp [System.tripleTuples, hc, cls2, show 0 < N by omega, show 1 < N by omega,
        show 2 < N by omega]
    · refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨N, by omega⟩), ?_⟩
      simp [System.tripleTuples, hc, cls2, show 0 < N by omega, show 1 < N by omega]; omega
    · refine ⟨(⟨0, by omega⟩, ⟨N, by omega⟩, ⟨N + 1, by omega⟩), ?_⟩
      simp [System.tripleTuples, hc, cls2, show 0 < N by omega]; omega
    · refine ⟨(⟨N, by omega⟩, ⟨N + 1, by omega⟩, ⟨N + 2, by omega⟩), ?_⟩
      simp [System.tripleTuples, hc, cls2]

end D4Packing.CasePairs.T2a
