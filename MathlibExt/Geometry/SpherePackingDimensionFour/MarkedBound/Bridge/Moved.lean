/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.Triples

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false

/-!
# The marked-certificate bridge: terms moved between rows

Sums over the ordered triples of a type of a function of one side and the third point, as sums over
the pairs of the side's type. These give the means of the parts of a certificate that are moved
from pair rows to triple rows (flows, edges) and of the mark terms (shares, margins).
-/

namespace D4Packing.MarkedBridge

open Finset D4Packing.PackingBounds D4Packing.Marked
open scoped Classical

variable {C ι : Type} [Fintype ι]

/-- A sum over the triples of type `(r, s, t)` of a function of the side `(0, 1)` times a weight
of the third point is a sum over the pairs of type `(r, s)`. -/
theorem sum_triple01 (S : System C ι) (r s t : C) (F : ι → ι → ℝ) (w : ι → ℝ) :
    ∑ q ∈ S.tripleTuples r s t, F q.1 q.2.1 * w q.2.2 =
      ∑ p ∈ S.pairTuples r s, F p.1 p.2 *
        (ucl S.cls w t - (if r = t then w p.1 else 0) - (if s = t then w p.2 else 0)) := by
  rw [sum_tripleTuples S r s t (fun i j l => F i j * w l),
    sum_pairTuples S r s (fun i j => F i j *
      (ucl S.cls w t - (if r = t then w i else 0) - (if s = t then w j else 0)))]
  unfold sum3 sum2
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
  have hji : j ≠ i := ne_of_mem_erase hj
  by_cases h : S.cls i = r ∧ S.cls j = s
  · obtain ⟨hi, hj'⟩ := h
    have e : ∀ l, (if S.cls i = r ∧ S.cls j = s ∧ S.cls l = t then F i j * w l else 0) =
        F i j * (if S.cls l = t then w l else 0) := by
      intro l; by_cases hl : S.cls l = t <;> simp [hi, hj', hl]
    rw [sum_congr rfl fun l _ => e l, ← mul_sum, ucl_erase2 S.cls w t hji]
    simp only [hi, hj', and_self, ↓reduceIte]
  · have e : ∀ l, (if S.cls i = r ∧ S.cls j = s ∧ S.cls l = t then F i j * w l else 0) = 0 := by
      intro l; rw [ite_eq_right_iff]; intro hh; exact absurd ⟨hh.1, hh.2.1⟩ h
    rw [sum_congr rfl fun l _ => e l, sum_const_zero]
    simp only [h, ↓reduceIte]

theorem sum_tripleTuples_swap23 (S : System C ι) (r s t : C) (G : ι → ι → ι → ℝ) :
    ∑ q ∈ S.tripleTuples r s t, G q.1 q.2.1 q.2.2 =
      ∑ q ∈ S.tripleTuples r t s, G q.1 q.2.2 q.2.1 := by
  rw [sum_tripleTuples S r s t G, sum_tripleTuples S r t s (fun i j l => G i l j), sum3_swap23]
  congr 1; funext i j l
  by_cases h : S.cls i = r ∧ S.cls l = s ∧ S.cls j = t
  · simp [h]
  · have h' : ¬ (S.cls i = r ∧ S.cls j = t ∧ S.cls l = s) := fun e => h ⟨e.1, e.2.2, e.2.1⟩
    simp only [h, h', ↓reduceIte]

theorem sum_tripleTuples_swap12 (S : System C ι) (r s t : C) (G : ι → ι → ι → ℝ) :
    ∑ q ∈ S.tripleTuples r s t, G q.1 q.2.1 q.2.2 =
      ∑ q ∈ S.tripleTuples s r t, G q.2.1 q.1 q.2.2 := by
  rw [sum_tripleTuples S r s t G, sum_tripleTuples S s r t (fun i j l => G j i l), sum3_swap12]
  congr 1; funext i j l
  by_cases h : S.cls j = r ∧ S.cls i = s ∧ S.cls l = t
  · simp [h]
  · have h' : ¬ (S.cls i = s ∧ S.cls j = r ∧ S.cls l = t) := fun e => h ⟨e.2.1, e.1, e.2.2⟩
    simp only [h, h', ↓reduceIte]

/-- The side `(0, 2)` version of `sum_triple01`. -/
theorem sum_triple02 (S : System C ι) (r s t : C) (F : ι → ι → ℝ) (w : ι → ℝ) :
    ∑ q ∈ S.tripleTuples r s t, F q.1 q.2.2 * w q.2.1 =
      ∑ p ∈ S.pairTuples r t, F p.1 p.2 *
        (ucl S.cls w s - (if r = s then w p.1 else 0) - (if t = s then w p.2 else 0)) := by
  rw [sum_tripleTuples_swap23 S r s t (fun i j l => F i l * w j)]
  exact sum_triple01 S r t s F w

/-- The side `(1, 2)` version of `sum_triple01`. -/
theorem sum_triple12 (S : System C ι) (r s t : C) (F : ι → ι → ℝ) (w : ι → ℝ) :
    ∑ q ∈ S.tripleTuples r s t, F q.2.1 q.2.2 * w q.1 =
      ∑ p ∈ S.pairTuples s t, F p.1 p.2 *
        (ucl S.cls w r - (if s = r then w p.1 else 0) - (if t = r then w p.2 else 0)) := by
  rw [sum_tripleTuples_swap12 S r s t (fun i j l => F j l * w i),
    sum_tripleTuples_swap23 S s r t (fun i j l => F i l * w j)]
  exact sum_triple01 S s t r F w

end D4Packing.MarkedBridge
