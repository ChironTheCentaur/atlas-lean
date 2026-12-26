/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Layout
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Pair2724

/-!
# Type conditions of the three-class systems `cls3` (`marked3_*.json`)

`cls3 : Fin 27 → Fin 3` has classes of sizes `24, 1, 2`. Its pair types are
`(0,0), (0,1), (0,2), (1,2), (2,2)` and its triple types
`(0,0,0), (0,0,1), (0,0,2), (0,1,2), (0,2,2), (1,2,2)`, the lists of the `marked3_*.json`
deposit files. `layout_cls3` gives the conditions `markedData_tab` asks of them.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2b

open Finset D4Packing.MarkedBridge D4Packing.Marked D4Packing.CasePairs.T2d
open scoped Classical

/-- The pair types of the `marked3_*.json` files. -/
def ps3 : List (Fin 3 × Fin 3) := [(0, 0), (0, 1), (0, 2), (1, 2), (2, 2)]

/-- The triple types of the `marked3_*.json` files. -/
def ts3 : List (Fin 3 × Fin 3 × Fin 3) :=
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 2), (0, 2, 2), (1, 2, 2)]

theorem cls3_one {i : Fin 27} (h : cls3 i = 1) : i.val = 24 := by
  unfold cls3 at h
  split_ifs at h with h1 h2 <;> first | exact absurd h (by decide) | omega

theorem cls3_two {i : Fin 27} (h : cls3 i = 2) : 25 ≤ i.val := by
  unfold cls3 at h
  split_ifs at h with h1 h2 <;> first | exact absurd h (by decide) | omega

theorem ncl_cls3 (q : Fin 3) :
    ncl cls3 q = if q = 0 then 24 else if q = 1 then 1 else 2 := by
  have e := sum_cls3 (fun s => if s = q then (1 : ℝ) else 0)
  unfold ncl
  convert e using 2 with i
  · congr
  · fin_cases q <;> norm_num

theorem wP_3 (a b : Fin 3) (h : ¬ (a = 1 ∧ b = 1)) : wP ps3 a b = 1 := by
  fin_cases a <;> fin_cases b <;> simp_all [wP, ps3, ind, mP]

theorem wT_3 (a b d : Fin 3) (h1 : ¬ (a = 1 ∧ b = 1)) (h2 : ¬ (a = 1 ∧ d = 1))
    (h3 : ¬ (b = 1 ∧ d = 1)) (h4 : ¬ (a = 2 ∧ b = 2 ∧ d = 2)) : wT ts3 a b d = 1 := by
  fin_cases a <;> fin_cases b <;> fin_cases d <;>
    simp_all [wT, ts3, perms3, ind, mT] <;> norm_num

theorem side_3 : ∀ t ∈ ts3, ∀ e, (ps3.map fun p => ind (sideT t e = p)).sum = 1 := by
  intro t ht e
  simp only [ts3, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases e <;> simp [ps3, sideT, ind]

theorem edge_3 : ∀ p ∈ ps3, ∀ q,
    ncl cls3 q - ind (p.1 = q) - ind (p.2 = q) = 0 ∨ wE ts3 p q = 1 := by
  intro p hp q
  simp only [ps3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rw [ncl_cls3]
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> fin_cases q <;>
    simp [-Finset.sum_boole, wE, ts3, sideT, thirdT, cntS, ind, Fin.sum_univ_three] <;>
    norm_num

/-- **Type conditions for a system with classes `cls3`.** -/
theorem layout_cls3 (S : System (Fin 3) (Fin 27)) (hc : S.cls = cls3) :
    (∀ p ∈ ps3, (S.pairTuples p.1 p.2).Nonempty) ∧
    (∀ t ∈ ts3, (S.tripleTuples t.1 t.2.1 t.2.2).Nonempty) ∧
    (∀ i j, i ≠ j → wP ps3 (S.cls i) (S.cls j) = 1) ∧
    (∀ i j l, i ≠ j → i ≠ l → j ≠ l → wT ts3 (S.cls i) (S.cls j) (S.cls l) = 1) ∧
    (∀ t ∈ ts3, ∀ e, (ps3.map fun p => ind (sideT t e = p)).sum = 1) ∧
    (∀ p ∈ ps3, ∀ q, ncl S.cls q - ind (p.1 = q) - ind (p.2 = q) = 0 ∨ wE ts3 p q = 1) ∧
    (∀ q, ncl S.cls q = if q = 0 then 24 else if q = 1 then 1 else 2) := by
  have one : ∀ i j : Fin 27, i ≠ j → ¬ (cls3 i = 1 ∧ cls3 j = 1) := fun i j hij h =>
    hij (Fin.ext ((cls3_one h.1).trans (cls3_one h.2).symm))
  have two : ∀ i j l : Fin 27, i ≠ j → i ≠ l → j ≠ l →
      ¬ (cls3 i = 2 ∧ cls3 j = 2 ∧ cls3 l = 2) := fun i j l h1 h2 h3 h => by
    have := cls3_two h.1; have := cls3_two h.2.1; have := cls3_two h.2.2
    have := i.isLt; have := j.isLt; have := l.isLt
    have hij : i.val ≠ j.val := fun e => h1 (Fin.ext e)
    have hil : i.val ≠ l.val := fun e => h2 (Fin.ext e)
    have hjl : j.val ≠ l.val := fun e => h3 (Fin.ext e)
    omega
  refine ⟨?_, ?_, fun i j hij => ?_, fun i j l h1 h2 h3 => ?_, side_3,
    by rw [hc]; exact edge_3, fun q => by rw [hc, ncl_cls3]⟩
  · intro p hp
    simp only [ps3, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨(0, 1), by simp [System.pairTuples, hc, cls3]⟩
    · exact ⟨(0, 24), by simp [System.pairTuples, hc, cls3]⟩
    · exact ⟨(0, 25), by simp [System.pairTuples, hc, cls3]⟩
    · exact ⟨(24, 25), by simp [System.pairTuples, hc, cls3]⟩
    · exact ⟨(25, 26), by simp [System.pairTuples, hc, cls3]⟩
  · intro t ht
    simp only [ts3, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(0, 1, 2), by simp [System.tripleTuples, hc, cls3]⟩
    · exact ⟨(0, 1, 24), by simp [System.tripleTuples, hc, cls3]⟩
    · exact ⟨(0, 1, 25), by simp [System.tripleTuples, hc, cls3]⟩
    · exact ⟨(0, 24, 25), by simp [System.tripleTuples, hc, cls3]⟩
    · exact ⟨(0, 25, 26), by simp [System.tripleTuples, hc, cls3]⟩
    · exact ⟨(24, 25, 26), by simp [System.tripleTuples, hc, cls3]⟩
  · rw [hc]; exact wP_3 _ _ (one i j hij)
  · rw [hc]
    exact wT_3 _ _ _ (one i j h1) (one i l h2) (one j l h3) (two i j l h1 h2 h3)

end D4Packing.CasePairs.T2b
