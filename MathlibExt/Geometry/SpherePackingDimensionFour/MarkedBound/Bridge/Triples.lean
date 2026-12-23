/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.Counts

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false

/-!
# The marked-certificate bridge: the main part of the triple rows

A triple row of type `(r, s, t)` that carries the triple part `G3` of a certificate is
`(N/m) Σ_σ G3` over the six orders `σ` of the three points, `N` the number of ordered triples of
the type and `m` the number of orders that keep the type. If the rows count every ordered triple of
classes exactly once, their means add up to `Σ G3` over ordered triples of distinct points.
-/

namespace D4Packing.MarkedBridge

open Finset D4Packing.PackingBounds D4Packing.Marked
open scoped Classical

variable {C ι : Type} [Fintype ι]

/-- The six orders of three positions. -/
def perms3 : List (Fin 3 × Fin 3 × Fin 3) :=
  [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]

/-- A sum over ordered triples of distinct points does not change when the points are put in
another order. -/
theorem sum3_perm (H : ι → ι → ι → ℝ) {σ : Fin 3 × Fin 3 × Fin 3} (hσ : σ ∈ perms3) :
    sum3 (fun i j l => H (![i, j, l] σ.1) (![i, j, l] σ.2.1) (![i, j, l] σ.2.2)) = sum3 H := by
  simp only [perms3, List.mem_cons, List.not_mem_nil, or_false] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact (sum3_swap23 H).symm
  · exact (sum3_swap12 H).symm
  · change sum3 (fun i j l => H j l i) = _
    rw [sum3_swap12 (fun i j l => H j l i), sum3_swap23 (fun i j l => H i l j)]
  · change sum3 (fun i j l => H l i j) = _
    rw [sum3_swap23 (fun i j l => H l i j), sum3_swap12 (fun i j l => H j i l)]
  · change sum3 (fun i j l => H l j i) = _
    rw [sum3_swap12 (fun i j l => H l j i), sum3_swap23 (fun i j l => H l i j),
      sum3_swap12 (fun i j l => H j i l)]

/-- The cosine of the side `{p, q}` of a triple with cosines `X = x_01`, `Y = x_02`, `Z = x_12`. -/
def sd3 (X Y Z : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 1 => X | 1, 0 => X | 0, 2 => Y | 2, 0 => Y | _, _ => Z

/-- A function of the classes, cosines and marks of an ordered triple. -/
abbrev Fn3 (C : Type) := C → C → C → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ

/-- The term of the order `σ` of a triple row of type `(r, s, t)`. -/
noncomputable def termσ (G3 : Fn3 C) (r s t : C) (X Y Z A B D : ℝ) (σ : Fin 3 × Fin 3 × Fin 3) :
    ℝ :=
  G3 (![r, s, t] σ.1) (![r, s, t] σ.2.1) (![r, s, t] σ.2.2) (sd3 X Y Z σ.1 σ.2.1)
    (sd3 X Y Z σ.1 σ.2.2) (sd3 X Y Z σ.2.1 σ.2.2) (![A, B, D] σ.1) (![A, B, D] σ.2.1)
    (![A, B, D] σ.2.2)

/-- The number of orders that keep the type `(r, s, t)` (`1`, `2` or `6`). -/
noncomputable def mT (r s t : C) : ℝ :=
  (perms3.map fun σ => ind (![r, s, t] σ.1 = r ∧ ![r, s, t] σ.2.1 = s ∧ ![r, s, t] σ.2.2 = t)).sum

/-- The row of type `(r, s, t)` that carries the triple part `G3`: `(N/m) Σ_σ G3 ∘ σ`. -/
noncomputable def mainT (S : System C ι) (G3 : Fn3 C) (r s t : C) :
    ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun X Y Z A B D =>
  ((S.tripleTuples r s t).card : ℝ) / mT r s t * (perms3.map (termσ G3 r s t X Y Z A B D)).sum

/-- The mean over the ordered triples of type `(r, s, t)` of a function of their cosines and
marks. -/
noncomputable def meanT (S : System C ι) (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (r s t : C)
    (x : ι → E4) (u : ι → ℝ) : ℝ :=
  (∑ p ∈ S.tripleTuples r s t, f (inner ℝ (x p.1) (x p.2.1)) (inner ℝ (x p.1) (x p.2.2))
      (inner ℝ (x p.2.1) (x p.2.2)) (u p.1) (u p.2.1) (u p.2.2)) /
    ((S.tripleTuples r s t).card : ℝ)

/-- The weight with which the rows of the list `L` count an ordered triple of classes. -/
noncomputable def wT (L : List (C × C × C)) (a b c : C) : ℝ :=
  (L.map fun t => (perms3.map fun σ => ind (a = ![t.1, t.2.1, t.2.2] σ.1 ∧
      b = ![t.1, t.2.1, t.2.2] σ.2.1 ∧ c = ![t.1, t.2.1, t.2.2] σ.2.2)).sum
    / mT t.1 t.2.1 t.2.2).sum

/-- `G3` at an ordered triple of points. -/
noncomputable def at3 (S : System C ι) (G3 : Fn3 C) (x : ι → E4) (u : ι → ℝ) (i j l : ι) : ℝ :=
  G3 (S.cls i) (S.cls j) (S.cls l) (inner ℝ (x i) (x j)) (inner ℝ (x i) (x l))
    (inner ℝ (x j) (x l)) (u i) (u j) (u l)

omit [Fintype ι] in
/-- The term of the order `σ` at a triple of type `(r, s, t)` is `G3` at the reordered triple. -/
theorem termσ_at (S : System C ι) (G3 : Fn3 C) (r s t : C) (x : ι → E4) (u : ι → ℝ)
    {σ : Fin 3 × Fin 3 × Fin 3} (hσ : σ ∈ perms3) (i j l : ι) :
    (if S.cls i = r ∧ S.cls j = s ∧ S.cls l = t then
      termσ G3 r s t (inner ℝ (x i) (x j)) (inner ℝ (x i) (x l)) (inner ℝ (x j) (x l))
        (u i) (u j) (u l) σ else 0) =
    (fun q0 q1 q2 => ind (S.cls q0 = ![r, s, t] σ.1 ∧ S.cls q1 = ![r, s, t] σ.2.1 ∧
        S.cls q2 = ![r, s, t] σ.2.2) * at3 S G3 x u q0 q1 q2)
      (![i, j, l] σ.1) (![i, j, l] σ.2.1) (![i, j, l] σ.2.2) := by
  simp only [perms3, List.mem_cons, List.not_mem_nil, or_false] at hσ
  by_cases h : S.cls i = r ∧ S.cls j = s ∧ S.cls l = t
  · obtain ⟨h1, h2, h3⟩ := h
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [termσ, sd3, at3, ind, h1, h2, h3, real_inner_comm]
  · simp only [h, ↓reduceIte]
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [ind] <;> split_ifs with hh <;> simp_all

theorem sum3_mul_left (c : ℝ) (f : ι → ι → ι → ℝ) :
    sum3 (fun i j l => c * f i j l) = c * sum3 f := by
  unfold sum3; simp only [mul_sum]

theorem sum_list_comm {α β : Type} (s : Finset β) (L : List α) (f : α → β → ℝ) :
    ∑ p ∈ s, (L.map fun a => f a p).sum = (L.map fun a => ∑ p ∈ s, f a p).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [sum_add_distrib, ih]

/-- The mean of the main part of one triple row, as a sum over ordered triples. -/
theorem meanT_main (S : System C ι) (G3 : Fn3 C) (r s t : C) (x : ι → E4) (u : ι → ℝ) :
    meanT S (mainT S G3 r s t) r s t x u =
      sum3 (fun i j l => (perms3.map fun σ => ind (S.cls i = ![r, s, t] σ.1 ∧
        S.cls j = ![r, s, t] σ.2.1 ∧ S.cls l = ![r, s, t] σ.2.2)).sum / mT r s t
          * at3 S G3 x u i j l) := by
  have hsum : ∑ p ∈ S.tripleTuples r s t, (perms3.map (termσ G3 r s t
      (inner ℝ (x p.1) (x p.2.1)) (inner ℝ (x p.1) (x p.2.2)) (inner ℝ (x p.2.1) (x p.2.2))
        (u p.1) (u p.2.1) (u p.2.2))).sum =
      sum3 (fun i j l => (perms3.map fun σ => ind (S.cls i = ![r, s, t] σ.1 ∧
        S.cls j = ![r, s, t] σ.2.1 ∧ S.cls l = ![r, s, t] σ.2.2)).sum * at3 S G3 x u i j l) := by
    rw [sum_list_comm]
    have : ∀ σ ∈ perms3, ∑ p ∈ S.tripleTuples r s t, termσ G3 r s t
        (inner ℝ (x p.1) (x p.2.1)) (inner ℝ (x p.1) (x p.2.2)) (inner ℝ (x p.2.1) (x p.2.2))
          (u p.1) (u p.2.1) (u p.2.2) σ =
        sum3 (fun i j l => ind (S.cls i = ![r, s, t] σ.1 ∧ S.cls j = ![r, s, t] σ.2.1 ∧
          S.cls l = ![r, s, t] σ.2.2) * at3 S G3 x u i j l) := by
      intro σ hσ
      rw [sum_tripleTuples S r s t (fun i j l => termσ G3 r s t (inner ℝ (x i) (x j))
        (inner ℝ (x i) (x l)) (inner ℝ (x j) (x l)) (u i) (u j) (u l) σ)]
      rw [← sum3_perm (fun q0 q1 q2 => ind (S.cls q0 = ![r, s, t] σ.1 ∧
        S.cls q1 = ![r, s, t] σ.2.1 ∧ S.cls q2 = ![r, s, t] σ.2.2) * at3 S G3 x u q0 q1 q2) hσ]
      congr 1; funext i j l
      exact termσ_at S G3 r s t x u hσ i j l
    rw [List.map_congr_left this, sum3_list]
    congr 1; funext i j l
    rw [List.sum_map_mul_right]
  unfold meanT mainT
  by_cases h0 : ((S.tripleTuples r s t).card : ℝ) = 0
  · have he : S.tripleTuples r s t = ∅ := by rw [← card_eq_zero]; exact_mod_cast h0
    have := hsum
    rw [he, sum_empty] at this
    simp only [he, sum_empty, zero_div]
    have h2 : sum3 (fun i j l => (perms3.map fun σ => ind (S.cls i = ![r, s, t] σ.1 ∧
        S.cls j = ![r, s, t] σ.2.1 ∧ S.cls l = ![r, s, t] σ.2.2)).sum / mT r s t
          * at3 S G3 x u i j l) = 1 / mT r s t * sum3 (fun i j l => (perms3.map fun σ =>
            ind (S.cls i = ![r, s, t] σ.1 ∧ S.cls j = ![r, s, t] σ.2.1 ∧
              S.cls l = ![r, s, t] σ.2.2)).sum * at3 S G3 x u i j l) := by
      rw [← sum3_mul_left]; congr 1; funext i j l; ring
    rw [h2, ← this, mul_zero]
  · rw [← mul_sum, hsum]
    rw [show sum3 (fun i j l => (perms3.map fun σ => ind (S.cls i = ![r, s, t] σ.1 ∧
        S.cls j = ![r, s, t] σ.2.1 ∧ S.cls l = ![r, s, t] σ.2.2)).sum / mT r s t
          * at3 S G3 x u i j l) = 1 / mT r s t * sum3 (fun i j l => (perms3.map fun σ =>
            ind (S.cls i = ![r, s, t] σ.1 ∧ S.cls j = ![r, s, t] σ.2.1 ∧
              S.cls l = ![r, s, t] σ.2.2)).sum * at3 S G3 x u i j l) by
      rw [← sum3_mul_left]; congr 1; funext i j l; ring]
    field_simp

/-- **The triple rows' main part.** If the rows of `L` count every ordered triple of classes
that occurs exactly once (`wT L a b c = 1`), the means of their main parts add up to `Σ G3` over
ordered triples of distinct points. -/
theorem sum_meanT_main (S : System C ι) (G3 : Fn3 C) (L : List (C × C × C))
    (hW : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → wT L (S.cls i) (S.cls j) (S.cls l) = 1)
    (x : ι → E4) (u : ι → ℝ) :
    (L.map fun t => meanT S (mainT S G3 t.1 t.2.1 t.2.2) t.1 t.2.1 t.2.2 x u).sum =
      sum3 (at3 S G3 x u) := by
  rw [List.map_congr_left fun t _ => meanT_main S G3 t.1 t.2.1 t.2.2 x u, sum3_list]
  unfold sum3
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => sum_congr rfl fun l hl => ?_
  have hji : j ≠ i := ne_of_mem_erase hj
  have hlj : l ≠ j := ne_of_mem_erase hl
  have hli : l ≠ i := ne_of_mem_erase (mem_of_mem_erase hl)
  have := hW i j l hji.symm hli.symm hlj.symm
  unfold wT at this
  dsimp only
  rw [List.sum_map_mul_right, this, one_mul]

end D4Packing.MarkedBridge
