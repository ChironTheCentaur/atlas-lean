/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.Regroup

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false

/-!
# The marked-certificate bridge: counts

The numbers of ordered pairs and triples of a type, and the sums of the marks over them, in terms
of the class sizes `n_r` and the class sums `U_r = Σ_{r_i = r} u_i`.
-/

namespace D4Packing.MarkedBridge

open Finset D4Packing.PackingBounds D4Packing.Marked
open scoped Classical

variable {C ι : Type} [Fintype ι]

/-- The class size `n_r`, as a real number. -/
noncomputable def ncl (cls : ι → C) (r : C) : ℝ := ∑ i, if cls i = r then (1 : ℝ) else 0

/-- The class sum `U_r = Σ_{r_i = r} u_i` of a function. -/
noncomputable def ucl (cls : ι → C) (u : ι → ℝ) (r : C) : ℝ := ∑ i, if cls i = r then u i else 0

/-- `[a = b]` as a real number. -/
noncomputable def ind (p : Prop) : ℝ := if p then 1 else 0

theorem ucl_erase (cls : ι → C) (u : ι → ℝ) (s : C) (i : ι) :
    ∑ j ∈ univ.erase i, (if cls j = s then u j else 0) =
      ucl cls u s - (if cls i = s then u i else 0) := by
  unfold ucl
  rw [← add_sum_erase _ _ (mem_univ i)]; ring

theorem ncl_erase (cls : ι → C) (s : C) (i : ι) :
    ∑ j ∈ univ.erase i, (if cls j = s then (1 : ℝ) else 0) = ncl cls s - ind (cls i = s) := by
  simpa [ucl, ncl, ind] using ucl_erase cls (fun _ => (1 : ℝ)) s i

theorem ucl_erase2 (cls : ι → C) (u : ι → ℝ) (t : C) {i j : ι} (hij : j ≠ i) :
    ∑ l ∈ (univ.erase i).erase j, (if cls l = t then u l else 0) =
      ucl cls u t - (if cls i = t then u i else 0) - (if cls j = t then u j else 0) := by
  rw [← ucl_erase cls u t i, ← add_sum_erase _ _ (mem_erase.2 ⟨hij, mem_univ j⟩)]; ring

theorem ncl_erase2 (cls : ι → C) (t : C) {i j : ι} (hij : j ≠ i) :
    ∑ l ∈ (univ.erase i).erase j, (if cls l = t then (1 : ℝ) else 0) =
      ncl cls t - ind (cls i = t) - ind (cls j = t) := by
  simpa [ucl, ncl, ind] using ucl_erase2 cls (fun _ => (1 : ℝ)) t hij

/-- The number of ordered pairs of type `(r, s)`: `n_r (n_s − [r = s])`. -/
theorem card_pairTuples (S : System C ι) (r s : C) :
    ((S.pairTuples r s).card : ℝ) = ncl S.cls r * (ncl S.cls s - ind (r = s)) := by
  have h := sum_pairTuples S r s (fun _ _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  rw [h]
  unfold sum2 ncl
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : S.cls i = r
  · subst hi
    have := ncl_erase S.cls s i
    simp only [ncl] at this
    simp only [true_and, ↓reduceIte, one_mul]
    rw [this]
  · simp [hi]

/-- `Σ_{(i, j) of type (r, s)} u_i = (n_s − [r = s]) U_r`. -/
theorem sum_pairTuples_fst (S : System C ι) (r s : C) (u : ι → ℝ) :
    ∑ p ∈ S.pairTuples r s, u p.1 = (ncl S.cls s - ind (r = s)) * ucl S.cls u r := by
  rw [sum_pairTuples S r s (fun i _ => u i)]
  unfold sum2 ucl
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : S.cls i = r
  · subst hi
    simp only [true_and, ↓reduceIte]
    have e : ∀ j, (if S.cls j = s then u (i : ι) else 0) =
        (if S.cls j = s then (1 : ℝ) else 0) * u i := by intro j; split_ifs <;> simp
    rw [sum_congr rfl fun j _ => e j, ← sum_mul, ncl_erase]
  · simp [hi]

/-! ## The main part of the pair rows -/

/-- The mean over the ordered pairs of type `(r, s)` of `f(x_ij, u_i, u_j)`. -/
noncomputable def meanP (S : System C ι) (f : ℝ → ℝ → ℝ → ℝ) (r s : C) (x : ι → E4)
    (u : ι → ℝ) : ℝ :=
  (∑ p ∈ S.pairTuples r s, f (inner ℝ (x p.1) (x p.2)) (u p.1) (u p.2)) /
    ((S.pairTuples r s).card : ℝ)

/-- The multiplicity `2` of a type `(r, r)`, `1` of a type `(r, s)` with `r ≠ s`. -/
noncomputable def mP (r s : C) : ℝ := if r = s then 2 else 1

/-- The row of type `(r, s)` that carries the pair part `G2` of a certificate:
`(N/m)(G2(r, s, x, a, b) + G2(s, r, x, b, a))`, `N` the number of ordered pairs of the type. -/
noncomputable def mainP (S : System C ι) (G2 : C → C → ℝ → ℝ → ℝ → ℝ) (r s : C) :
    ℝ → ℝ → ℝ → ℝ := fun x a b =>
  ((S.pairTuples r s).card : ℝ) / mP r s * (G2 r s x a b + G2 s r x b a)

/-- The weight with which the rows of the list `L` of types count an ordered pair of classes
`(a, b)`. -/
noncomputable def wP (L : List (C × C)) (a b : C) : ℝ :=
  (L.map fun rs => (ind (a = rs.1 ∧ b = rs.2) + ind (a = rs.2 ∧ b = rs.1)) / mP rs.1 rs.2).sum

theorem meanP_eq_sum2 (S : System C ι) (f : ℝ → ℝ → ℝ → ℝ) (r s : C) (x : ι → E4)
    (u : ι → ℝ) (c : ℝ) :
    meanP S (fun y a b => ((S.pairTuples r s).card : ℝ) * c * f y a b) r s x u =
      c * sum2 (fun i j => if S.cls i = r ∧ S.cls j = s then
        f (inner ℝ (x i) (x j)) (u i) (u j) else 0) := by
  unfold meanP
  rw [← sum_pairTuples S r s (fun i j => f (inner ℝ (x i) (x j)) (u i) (u j))]
  by_cases h0 : ((S.pairTuples r s).card : ℝ) = 0
  · have : S.pairTuples r s = ∅ := by
      rw [← card_eq_zero]; exact_mod_cast h0
    simp [this]
  · rw [← mul_sum]; field_simp

theorem pt_weight (a b r s : C) (g : C → C → ℝ) :
    1 / mP r s * ((if a = r ∧ b = s then g r s else 0) + (if b = r ∧ a = s then g s r else 0)) =
      (ind (a = r ∧ b = s) + ind (a = s ∧ b = r)) / mP r s * g a b := by
  by_cases hrs : r = s
  · subst hrs
    by_cases h : a = r ∧ b = r
    · obtain ⟨rfl, rfl⟩ := h
      simp only [ind, and_self, ↓reduceIte]; ring
    · have h' : ¬ (b = r ∧ a = r) := fun e => h ⟨e.2, e.1⟩
      simp only [ind, h, h', ↓reduceIte]; ring
  · by_cases h1 : a = r ∧ b = s
    · obtain ⟨rfl, rfl⟩ := h1
      have h2 : ¬ (b = a ∧ a = b) := fun e => hrs e.2
      have h3 : ¬ (a = b ∧ b = a) := fun e => hrs e.1
      simp only [ind, h2, h3, and_self, ↓reduceIte]; ring
    · by_cases h2 : b = r ∧ a = s
      · obtain ⟨rfl, rfl⟩ := h2
        have h3 : ¬ (a = b ∧ b = a) := fun e => hrs e.2
        simp only [ind, h1, h3, and_self, ↓reduceIte]; ring
      · have h3 : ¬ (a = s ∧ b = r) := fun e => h2 ⟨e.2, e.1⟩
        simp only [ind, h1, h2, h3, ↓reduceIte]; ring

/-- **The pair rows' main part.** If the rows of `L` count every ordered pair of classes that
occurs exactly once (`wP L a b = 1`), the means of their main parts add up to `Σ_{i ≠ j} G2`. -/
theorem sum_meanP_main (S : System C ι) (G2 : C → C → ℝ → ℝ → ℝ → ℝ) (L : List (C × C))
    (hW : ∀ i j, i ≠ j → wP L (S.cls i) (S.cls j) = 1) (x : ι → E4) (u : ι → ℝ) :
    (L.map fun rs => meanP S (mainP S G2 rs.1 rs.2) rs.1 rs.2 x u).sum =
      sum2 (fun i j => G2 (S.cls i) (S.cls j) (inner ℝ (x i) (x j)) (u i) (u j)) := by
  have step : ∀ rs : C × C, meanP S (mainP S G2 rs.1 rs.2) rs.1 rs.2 x u =
      sum2 (fun i j => (ind (S.cls i = rs.1 ∧ S.cls j = rs.2)
        + ind (S.cls i = rs.2 ∧ S.cls j = rs.1)) / mP rs.1 rs.2
          * G2 (S.cls i) (S.cls j) (inner ℝ (x i) (x j)) (u i) (u j)) := by
    rintro ⟨r, s⟩
    have e : mainP S G2 r s = fun y a b => ((S.pairTuples r s).card : ℝ) * (1 / mP r s) *
        (G2 r s y a b + G2 s r y b a) := by
      funext y a b; unfold mainP; ring
    simp only
    rw [e, meanP_eq_sum2]
    have hB : sum2 (fun i j => if S.cls i = r ∧ S.cls j = s then
        G2 s r (inner ℝ (x i) (x j)) (u j) (u i) else 0) =
        sum2 (fun i j => if S.cls j = r ∧ S.cls i = s then
          G2 s r (inner ℝ (x i) (x j)) (u i) (u j) else 0) := by
      rw [sum2_swap]
      congr 1; funext i j
      rw [real_inner_comm (x j) (x i)]
    have hsplit : sum2 (fun i j => if S.cls i = r ∧ S.cls j = s then
        G2 r s (inner ℝ (x i) (x j)) (u i) (u j) + G2 s r (inner ℝ (x i) (x j)) (u j) (u i)
          else 0) =
        sum2 (fun i j => if S.cls i = r ∧ S.cls j = s then
          G2 r s (inner ℝ (x i) (x j)) (u i) (u j) else 0)
        + sum2 (fun i j => if S.cls j = r ∧ S.cls i = s then
          G2 s r (inner ℝ (x i) (x j)) (u i) (u j) else 0) := by
      rw [← hB, ← sum2_add]
      congr 1; funext i j
      split_ifs <;> simp
    rw [hsplit, mul_add, sum2_eq_ite, sum2_eq_ite, sum2_eq_ite, mul_sum, mul_sum,
      ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases hij : i ≠ j
    · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte, ← mul_add]
      exact pt_weight (S.cls i) (S.cls j) r s
        (fun a b => G2 a b (inner ℝ (x i) (x j)) (u i) (u j))
    · simp [hij]
  rw [List.map_congr_left fun rs _ => step rs, sum2_list]
  unfold sum2
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
  have hij : i ≠ j := Ne.symm (ne_of_mem_erase hj)
  have := hW i j hij
  unfold wP at this
  dsimp only
  rw [List.sum_map_mul_right, this, one_mul]

end D4Packing.MarkedBridge
