/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.Decomp

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false

/-!
# The marked-certificate bridge: regrouping sums over points

Sums over ordered pairs and triples of distinct points (`sum2`, `sum3`) as full sums with an
indicator, their symmetries, the sums over the pairs and triples of one type, and the step that
moves a part `g(i, j)(1 − u_i − u_j)` of a pair to its triples (marks of sum `1`).
-/

namespace D4Packing.MarkedBridge

open Finset D4Packing.PackingBounds D4Packing.Marked
open scoped Classical

variable {C ι : Type} [Fintype ι]

theorem sum_erase_eq_ite {α : Type} [Fintype α] [DecidableEq α] (i : α) (f : α → ℝ) :
    ∑ j ∈ univ.erase i, f j = ∑ j, if j ≠ i then f j else 0 := by
  rw [← sum_filter]; congr 1; ext j; simp

theorem sum2_eq_ite (f : ι → ι → ℝ) : sum2 f = ∑ i, ∑ j, if i ≠ j then f i j else 0 := by
  unfold sum2
  refine sum_congr rfl fun i _ => ?_
  rw [sum_erase_eq_ite]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i = j <;> simp [h, eq_comm]

theorem sum3_eq_ite (f : ι → ι → ι → ℝ) :
    sum3 f = ∑ i, ∑ j, ∑ l, if i ≠ j ∧ i ≠ l ∧ j ≠ l then f i j l else 0 := by
  unfold sum3
  refine sum_congr rfl fun i _ => ?_
  rw [sum_erase_eq_ite]
  refine sum_congr rfl fun j _ => ?_
  by_cases hij : j = i
  · simp [hij]
  · have hij' : i ≠ j := fun e => hij e.symm
    simp only [ne_eq, hij, not_false_eq_true, ↓reduceIte]
    have : ∀ l, l ∈ (univ.erase i).erase j ↔ l ≠ j ∧ l ≠ i := by intro l; simp
    rw [← sum_filter]
    refine sum_congr ?_ fun l _ => rfl
    ext l; simp [hij', eq_comm, and_comm]

/-- `Σ_{i ≠ j} f(i, j) = Σ_{i ≠ j} f(j, i)`. -/
theorem sum2_swap (f : ι → ι → ℝ) : sum2 f = sum2 (fun i j => f j i) := by
  rw [sum2_eq_ite, sum2_eq_ite, sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i = j <;> simp [h, eq_comm]

/-- `Σ f(i, j, l) = Σ f(i, l, j)` over ordered triples of distinct points. -/
theorem sum3_swap23 (f : ι → ι → ι → ℝ) : sum3 f = sum3 (fun i j l => f i l j) := by
  rw [sum3_eq_ite, sum3_eq_ite]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  by_cases h : j = l <;> simp [h, and_comm, eq_comm]

/-- `Σ f(i, j, l) = Σ f(j, i, l)` over ordered triples of distinct points. -/
theorem sum3_swap12 (f : ι → ι → ι → ℝ) : sum3 f = sum3 (fun i j l => f j i l) := by
  rw [sum3_eq_ite, sum3_eq_ite, sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  by_cases h : i = j
  · simp [h]
  · have h' : j ≠ i := fun e => h e.symm
    simp only [ne_eq, h, h', not_false_eq_true, true_and]
    by_cases h1 : i = l <;> by_cases h2 : j = l <;> simp [h1, h2]

/-- The part `g(i, j)(1 − u_i − u_j)` of a pair is the sum of `g(i, j) u_l` over the third points
`l`, for marks of sum `1`. -/
theorem sum2_edge (g : ι → ι → ℝ) (u : ι → ℝ) (hu : ∑ i, u i = 1) :
    sum2 (fun i j => g i j * (1 - u i - u j)) = sum3 (fun i j l => g i j * u l) := by
  unfold sum2 sum3
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
  have hji : j ≠ i := ne_of_mem_erase hj
  dsimp only
  rw [← mul_sum]
  congr 1
  have h1 := add_sum_erase _ u (mem_univ i)
  have h2 := add_sum_erase _ u (mem_erase.2 ⟨hji, mem_univ j⟩)
  linarith

/-- The sum over the ordered pairs of type `(r, s)` is `sum2` of the function cut to that type. -/
theorem sum_pairTuples (S : System C ι) (r s : C) (F : ι → ι → ℝ) :
    ∑ p ∈ S.pairTuples r s, F p.1 p.2 =
      sum2 (fun i j => if S.cls i = r ∧ S.cls j = s then F i j else 0) := by
  unfold System.pairTuples
  rw [sum_filter, Fintype.sum_prod_type, sum2_eq_ite]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i ≠ j <;> simp [h]

/-- The sum over the ordered triples of type `(r, s, t)` is `sum3` of the function cut to that
type. -/
theorem sum_tripleTuples (S : System C ι) (r s t : C) (F : ι → ι → ι → ℝ) :
    ∑ p ∈ S.tripleTuples r s t, F p.1 p.2.1 p.2.2 =
      sum3 (fun i j l => if S.cls i = r ∧ S.cls j = s ∧ S.cls l = t then F i j l else 0) := by
  unfold System.tripleTuples
  rw [sum_filter, Fintype.sum_prod_type, sum3_eq_ite]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  by_cases h : i ≠ j ∧ i ≠ l ∧ j ≠ l
  · simp only [h, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    split_ifs with h' <;> tauto

theorem sum2_list {α : Type} (L : List α) (f : α → ι → ι → ℝ) :
    (L.map fun a => sum2 (f a)).sum = sum2 (fun i j => (L.map fun a => f a i j).sum) := by
  induction L with
  | nil => simp [sum2]
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih, ← sum2_add]

theorem sum3_list {α : Type} (L : List α) (f : α → ι → ι → ι → ℝ) :
    (L.map fun a => sum3 (f a)).sum = sum3 (fun i j l => (L.map fun a => f a i j l).sum) := by
  induction L with
  | nil => simp [sum3]
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih, ← sum3_add]

/-- The means of the pair rows of a list, as one sum over ordered pairs of distinct points. -/
theorem sum_pairMean (S : System C ι) (P : List (PairRow C)) (x : ι → E4) (u : ι → ℝ) :
    (P.map fun ρ => S.pairMean ρ x u).sum =
      sum2 (fun i j => (P.map fun ρ => if S.cls i = ρ.r ∧ S.cls j = ρ.s then
        ρ.R (inner ℝ (x i) (x j)) (u i) (u j) / ((S.pairTuples ρ.r ρ.s).card : ℝ) else 0).sum) := by
  rw [← sum2_list]
  congr 1
  refine List.map_congr_left fun ρ _ => ?_
  unfold System.pairMean
  rw [sum_div]
  exact sum_pairTuples S ρ.r ρ.s (fun i j =>
    ρ.R (inner ℝ (x i) (x j)) (u i) (u j) / ((S.pairTuples ρ.r ρ.s).card : ℝ))

/-- The means of the triple rows of a list, as one sum over ordered triples of distinct points. -/
theorem sum_tripleMean (S : System C ι) (T : List (TripleRow C)) (x : ι → E4) (u : ι → ℝ) :
    (T.map fun ρ => S.tripleMean ρ x u).sum =
      sum3 (fun i j l => (T.map fun ρ => if S.cls i = ρ.r ∧ S.cls j = ρ.s ∧ S.cls l = ρ.t then
        ρ.R (inner ℝ (x i) (x j)) (inner ℝ (x i) (x l)) (inner ℝ (x j) (x l)) (u i) (u j) (u l)
          / ((S.tripleTuples ρ.r ρ.s ρ.t).card : ℝ) else 0).sum) := by
  rw [← sum3_list]
  congr 1
  refine List.map_congr_left fun ρ _ => ?_
  unfold System.tripleMean
  rw [sum_div]
  exact sum_tripleTuples S ρ.r ρ.s ρ.t (fun i j l =>
    ρ.R (inner ℝ (x i) (x j)) (inner ℝ (x i) (x l)) (inner ℝ (x j) (x l)) (u i) (u j) (u l)
      / ((S.tripleTuples ρ.r ρ.s ρ.t).card : ℝ))

end D4Packing.MarkedBridge
