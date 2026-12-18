/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.TabScalars
public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.Zero
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.EngineBridge
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Chord

/-!
# The layouts of the T2d files: the type conditions of `markedData_of`

The 25 pole files (`PoleCertF 24`, classes `poleCls 24`: 24 points and the pole) have the pair
types `(0,0), (0,1)` and the triple types `(0,0,0), (0,0,1)`; the file `m2.json` (`Cert2302F`,
classes `cls2 23` on 25 points) has `(0,0), (0,1), (1,1)` and `(0,0,0), (0,0,1), (0,1,1)`. For
each layout this file proves the conditions of `markedData_of` that depend only on the types and
the classes: the class sizes (`ncl`), the tuples of each type exist (`hP`, `hT`), the weight
conditions (`hWP`, `hWT`), the sides of the triple types are pair types (`hside`) and the edge
condition (`hW`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false

namespace D4Packing.CasePairs.T2d

open Finset D4Packing.MarkedBridge D4Packing.Marked
open scoped Classical

/-- The pair types of the pole files. -/
def psPole : List (Fin 2 × Fin 2) := [(0, 0), (0, 1)]
/-- The triple types of the pole files. -/
def tsPole : List (Fin 2 × Fin 2 × Fin 2) := [(0, 0, 0), (0, 0, 1)]
/-- The pair types of `m2.json`. -/
def psM2 : List (Fin 2 × Fin 2) := [(0, 0), (0, 1), (1, 1)]
/-- The triple types of `m2.json`. -/
def tsM2 : List (Fin 2 × Fin 2 × Fin 2) := [(0, 0, 0), (0, 0, 1), (0, 1, 1)]

theorem poleCls_eq : poleCls 24 = cls2 (n := 25) 24 := rfl

theorem ncl_cls2 {n N : ℕ} (hN : N ≤ n) (q : Fin 2) :
    ncl (cls2 (n := n) N) q = if q = 0 then (N : ℝ) else ((n - N : ℕ) : ℝ) := by
  have e := sum_cls2 (n := n) hN (fun s => if s = q then (1 : ℝ) else 0)
  unfold ncl
  convert e using 2 with i
  · congr
  · fin_cases q <;> simp

theorem ncl_pole (q : Fin 2) : ncl (poleCls 24) q = if q = 0 then 24 else 1 := by
  rw [poleCls_eq, ncl_cls2 (by norm_num)]; norm_num

theorem ncl_m2 (q : Fin 2) : ncl (cls2 (n := 25) 23) q = if q = 0 then 23 else 2 := by
  rw [ncl_cls2 (by norm_num)]; norm_num

theorem wP_pole (a b : Fin 2) (h : ¬ (a = 1 ∧ b = 1)) : wP psPole a b = 1 := by
  fin_cases a <;> fin_cases b <;> simp_all [wP, psPole, ind, mP]

theorem wP_m2 (a b : Fin 2) : wP psM2 a b = 1 := by
  fin_cases a <;> fin_cases b <;> simp [wP, psM2, ind, mP]

theorem wT_pole (a b d : Fin 2) (h1 : ¬ (a = 1 ∧ b = 1)) (h2 : ¬ (a = 1 ∧ d = 1))
    (h3 : ¬ (b = 1 ∧ d = 1)) : wT tsPole a b d = 1 := by
  fin_cases a <;> fin_cases b <;> fin_cases d <;>
    simp_all [wT, tsPole, perms3, ind, mT]
  norm_num

theorem wT_m2 (a b d : Fin 2) (h : ¬ (a = 1 ∧ b = 1 ∧ d = 1)) : wT tsM2 a b d = 1 := by
  fin_cases a <;> fin_cases b <;> fin_cases d <;>
    simp_all [wT, tsM2, perms3, ind, mT]
  norm_num

theorem side_pole : ∀ t ∈ tsPole, ∀ e, (psPole.map fun p => ind (sideT t e = p)).sum = 1 := by
  intro t ht e
  simp only [tsPole, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;> fin_cases e <;> simp [psPole, sideT, ind]

theorem side_m2 : ∀ t ∈ tsM2, ∀ e, (psM2.map fun p => ind (sideT t e = p)).sum = 1 := by
  intro t ht e
  simp only [tsM2, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> fin_cases e <;> simp [psM2, sideT, ind]

theorem edge_pole : ∀ p ∈ psPole, ∀ q, ncl (poleCls 24) q - ind (p.1 = q) - ind (p.2 = q) = 0 ∨
    wE tsPole p q = 1 := by
  intro p hp q
  simp only [psPole, List.mem_cons, List.not_mem_nil, or_false] at hp
  rw [ncl_pole]
  rcases hp with rfl | rfl <;> fin_cases q <;>
    simp [-Finset.sum_boole, wE, tsPole, sideT, thirdT, cntS, ind, Fin.sum_univ_three] <;> norm_num

theorem edge_m2 : ∀ p ∈ psM2, ∀ q, ncl (cls2 (n := 25) 23) q - ind (p.1 = q) - ind (p.2 = q) = 0 ∨
    wE tsM2 p q = 1 := by
  intro p hp q
  simp only [psM2, List.mem_cons, List.not_mem_nil, or_false] at hp
  rw [ncl_m2]
  rcases hp with rfl | rfl | rfl <;> fin_cases q <;>
    simp [-Finset.sum_boole, wE, tsM2, sideT, thirdT, cntS, ind, Fin.sum_univ_three] <;> norm_num

theorem poleCls_one {i : Fin 25} (h : poleCls 24 i = 1) : i = 24 := by
  unfold poleCls at h
  split_ifs at h with hi
  · exact absurd h (by decide)
  · apply Fin.ext
    have := i.isLt
    show i.val = 24
    omega

/-- **The type conditions of the pole files**, for any system with the classes `poleCls 24`. -/
theorem layout_pole (S : System (Fin 2) (Fin 25)) (hc : S.cls = poleCls 24) :
    (∀ p ∈ psPole, (S.pairTuples p.1 p.2).Nonempty) ∧
    (∀ t ∈ tsPole, (S.tripleTuples t.1 t.2.1 t.2.2).Nonempty) ∧
    (∀ i j, i ≠ j → wP psPole (S.cls i) (S.cls j) = 1) ∧
    (∀ i j l, i ≠ j → i ≠ l → j ≠ l → wT tsPole (S.cls i) (S.cls j) (S.cls l) = 1) ∧
    (∀ t ∈ tsPole, ∀ e, (psPole.map fun p => ind (sideT t e = p)).sum = 1) ∧
    (∀ p ∈ psPole, ∀ q, ncl S.cls q - ind (p.1 = q) - ind (p.2 = q) = 0 ∨ wE tsPole p q = 1) ∧
    (∀ q, ncl S.cls q = if q = 0 then 24 else 1) := by
  have one : ∀ i j : Fin 25, i ≠ j → ¬ (S.cls i = 1 ∧ S.cls j = 1) := fun i j hij h => by
    rw [hc] at h; exact hij ((poleCls_one h.1).trans (poleCls_one h.2).symm)
  refine ⟨?_, ?_, fun i j hij => wP_pole _ _ (one i j hij),
    fun i j l h1 h2 h3 => wT_pole _ _ _ (one i j h1) (one i l h2) (one j l h3), side_pole,
    by rw [hc]; exact edge_pole, by rw [hc]; exact ncl_pole⟩
  · intro p hp
    simp only [psPole, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨(0, 1), by simp [System.pairTuples, hc, poleCls]⟩
    · exact ⟨(0, 24), by simp [System.pairTuples, hc, poleCls]⟩
  · intro t ht
    simp only [tsPole, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact ⟨(0, 1, 2), by simp [System.tripleTuples, hc, poleCls]⟩
    · exact ⟨(0, 1, 24), by simp [System.tripleTuples, hc, poleCls]⟩

/-- **The type conditions of `m2.json`**, for any system with the classes `cls2 23` on 25
points. -/
theorem layout_m2 (S : System (Fin 2) (Fin 25)) (hc : S.cls = cls2 (n := 25) 23) :
    (∀ p ∈ psM2, (S.pairTuples p.1 p.2).Nonempty) ∧
    (∀ t ∈ tsM2, (S.tripleTuples t.1 t.2.1 t.2.2).Nonempty) ∧
    (∀ i j, i ≠ j → wP psM2 (S.cls i) (S.cls j) = 1) ∧
    (∀ i j l, i ≠ j → i ≠ l → j ≠ l → wT tsM2 (S.cls i) (S.cls j) (S.cls l) = 1) ∧
    (∀ t ∈ tsM2, ∀ e, (psM2.map fun p => ind (sideT t e = p)).sum = 1) ∧
    (∀ p ∈ psM2, ∀ q, ncl S.cls q - ind (p.1 = q) - ind (p.2 = q) = 0 ∨ wE tsM2 p q = 1) ∧
    (∀ q, ncl S.cls q = if q = 0 then 23 else 2) := by
  have three : ∀ i j l : Fin 25, i ≠ j → i ≠ l → j ≠ l →
      ¬ (S.cls i = 1 ∧ S.cls j = 1 ∧ S.cls l = 1) := fun i j l h1 h2 h3 h => by
    rw [hc] at h
    simp only [cls2] at h
    split_ifs at h with hi hj hl <;> first | exact absurd h (by decide) | omega
  refine ⟨?_, ?_, fun i j _ => wP_m2 _ _,
    fun i j l h1 h2 h3 => wT_m2 _ _ _ (three i j l h1 h2 h3), side_m2,
    by rw [hc]; exact edge_m2, by rw [hc]; exact ncl_m2⟩
  · intro p hp
    simp only [psM2, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨(0, 1), by simp [System.pairTuples, hc, cls2]⟩
    · exact ⟨(0, 23), by simp [System.pairTuples, hc, cls2]⟩
    · exact ⟨(23, 24), by simp [System.pairTuples, hc, cls2]⟩
  · intro t ht
    simp only [tsM2, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨(0, 1, 2), by simp [System.tripleTuples, hc, cls2]⟩
    · exact ⟨(0, 1, 23), by simp [System.tripleTuples, hc, cls2]⟩
    · exact ⟨(0, 23, 24), by simp [System.tripleTuples, hc, cls2]⟩

end D4Packing.CasePairs.T2d
