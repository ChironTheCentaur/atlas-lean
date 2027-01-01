/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.Data

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false

/-!
# The marked-certificate bridge: means of the moved terms

The means over the pairs or triples of a type of the marks, and of a function of one side of a
triple (times the mark of the third point), in terms of means over pairs.
-/

namespace D4Packing.MarkedBridge

open Finset D4Packing.PackingBounds D4Packing.Marked
open scoped Classical

variable {C ι : Type} [Fintype ι]

theorem meanP_add (S : System C ι) (f g : ℝ → ℝ → ℝ → ℝ) (r s : C) (x : ι → E4) (u : ι → ℝ) :
    meanP S (fun y a b => f y a b + g y a b) r s x u = meanP S f r s x u + meanP S g r s x u := by
  unfold meanP; rw [sum_add_distrib, add_div]

theorem meanT_add (S : System C ι) (f g : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (r s t : C)
    (x : ι → E4) (u : ι → ℝ) :
    meanT S (fun X Y Z A B D => f X Y Z A B D + g X Y Z A B D) r s t x u =
      meanT S f r s t x u + meanT S g r s t x u := by
  unfold meanT; rw [sum_add_distrib, add_div]

theorem sum_pairTuples_swap (S : System C ι) (r s : C) (G : ι → ι → ℝ) :
    ∑ p ∈ S.pairTuples r s, G p.1 p.2 = ∑ p ∈ S.pairTuples s r, G p.2 p.1 := by
  rw [sum_pairTuples S r s G, sum_pairTuples S s r (fun i j => G j i), sum2_swap]
  congr 1; funext i j
  by_cases h : S.cls j = r ∧ S.cls i = s
  · simp [h]
  · have h' : ¬ (S.cls i = s ∧ S.cls j = r) := fun e => h ⟨e.2, e.1⟩
    simp only [h, h', ↓reduceIte]

/-- `Σ_{(i, j) of type (r, s)} u_j = (n_r − [r = s]) U_s`. -/
theorem sum_pairTuples_snd (S : System C ι) (r s : C) (u : ι → ℝ) :
    ∑ p ∈ S.pairTuples r s, u p.2 = (ncl S.cls r - ind (s = r)) * ucl S.cls u s := by
  rw [sum_pairTuples_swap S r s (fun _ j => u j)]
  exact sum_pairTuples_fst S s r u

/-- The number of ordered triples of type `(r, s, t)`. -/
theorem card_tripleTuples (S : System C ι) (r s t : C) :
    ((S.tripleTuples r s t).card : ℝ) =
      ((S.pairTuples r s).card : ℝ) * (ncl S.cls t - ind (r = t) - ind (s = t)) := by
  have h := sum_triple01 S r s t (fun _ _ => (1 : ℝ)) (fun _ => (1 : ℝ))
  simp only [mul_one, one_mul, sum_const, nsmul_eq_mul] at h
  rw [h]
  have : ucl S.cls (fun _ => (1 : ℝ)) t = ncl S.cls t := rfl
  rw [this]; simp [ind]

theorem ucl_one (cls : ι → C) (t : C) : ucl cls (fun _ => (1 : ℝ)) t = ncl cls t := rfl

/-- The mean over the triples of type `(r, s, t)` of a function of the side `01` is its mean
over the pairs of that side's type. -/
theorem meanT_side01 (S : System C ι) (f : ℝ → ℝ → ℝ → ℝ) (r s t : C) (x : ι → E4) (u : ι → ℝ)
    (hk : ((S.tripleTuples r s t).card : ℝ) ≠ 0) :
    meanT S (fun X _ _ A B _ => f X A B) r s t x u = meanP S f r s x u := by
  have h := sum_triple01 S r s t (fun i j => f (inner ℝ (x i) (x j)) (u i) (u j)) (fun _ => (1 : ℝ))
  simp only [mul_one, ucl_one] at h
  have hc := sum_triple01 S r s t (fun _ _ => (1 : ℝ)) (fun _ => (1 : ℝ))
  simp only [mul_one, one_mul, ucl_one, sum_const, nsmul_eq_mul] at hc
  unfold meanT meanP
  rw [h, ← sum_mul]
  rw [hc] at hk ⊢
  have hk2 := right_ne_zero_of_mul hk
  field_simp

/-- The mean over the triples of type `(r, s, t)` of a function of the side `02` is its mean
over the pairs of that side's type. -/
theorem meanT_side02 (S : System C ι) (f : ℝ → ℝ → ℝ → ℝ) (r s t : C) (x : ι → E4) (u : ι → ℝ)
    (hk : ((S.tripleTuples r s t).card : ℝ) ≠ 0) :
    meanT S (fun _ Y _ A _ D => f Y A D) r s t x u = meanP S f r t x u := by
  have h := sum_triple02 S r s t (fun i j => f (inner ℝ (x i) (x j)) (u i) (u j)) (fun _ => (1 : ℝ))
  simp only [mul_one, ucl_one] at h
  have hc := sum_triple02 S r s t (fun _ _ => (1 : ℝ)) (fun _ => (1 : ℝ))
  simp only [mul_one, one_mul, ucl_one, sum_const, nsmul_eq_mul] at hc
  unfold meanT meanP
  rw [h, ← sum_mul]
  rw [hc] at hk ⊢
  have hk2 := right_ne_zero_of_mul hk
  field_simp

/-- The mean over the triples of type `(r, s, t)` of a function of the side `12` is its mean
over the pairs of that side's type. -/
theorem meanT_side12 (S : System C ι) (f : ℝ → ℝ → ℝ → ℝ) (r s t : C) (x : ι → E4) (u : ι → ℝ)
    (hk : ((S.tripleTuples r s t).card : ℝ) ≠ 0) :
    meanT S (fun _ _ Z _ B D => f Z B D) r s t x u = meanP S f s t x u := by
  have h := sum_triple12 S r s t (fun i j => f (inner ℝ (x i) (x j)) (u i) (u j)) (fun _ => (1 : ℝ))
  simp only [mul_one, ucl_one] at h
  have hc := sum_triple12 S r s t (fun _ _ => (1 : ℝ)) (fun _ => (1 : ℝ))
  simp only [mul_one, one_mul, ucl_one, sum_const, nsmul_eq_mul] at hc
  unfold meanT meanP
  rw [h, ← sum_mul]
  rw [hc] at hk ⊢
  have hk2 := right_ne_zero_of_mul hk
  field_simp

/-- The mean over the triples of type `(r, s, t)` of a function of the side `01` times the
mark of the third point, as a mean over the pairs of the side's type. -/
theorem meanT_edge01 (S : System C ι) (g : ℝ → ℝ → ℝ → ℝ) (r s t : C) (x : ι → E4)
    (u : ι → ℝ) (hk : ((S.tripleTuples r s t).card : ℝ) ≠ 0) :
    meanT S (fun X _ _ A B D => g X A B * D) r s t x u =
      meanP S (fun y a b => g y a b * (ucl S.cls u t - (if r = t then a else 0)
        - (if s = t then b else 0))) r s x u
        / (ncl S.cls t - ind (r = t) - ind (s = t)) := by
  have h := sum_triple01 S r s t (fun i j => g (inner ℝ (x i) (x j)) (u i) (u j)) u
  have hc := sum_triple01 S r s t (fun _ _ => (1 : ℝ)) (fun _ => (1 : ℝ))
  simp only [mul_one, one_mul, ucl_one, sum_const, nsmul_eq_mul] at hc
  unfold meanT meanP
  rw [h]
  rw [hc] at hk ⊢
  have hk2 := right_ne_zero_of_mul hk
  have hk1 := left_ne_zero_of_mul hk
  unfold ind
  field_simp

/-- The mean over the triples of type `(r, s, t)` of a function of the side `02` times the
mark of the third point, as a mean over the pairs of the side's type. -/
theorem meanT_edge02 (S : System C ι) (g : ℝ → ℝ → ℝ → ℝ) (r s t : C) (x : ι → E4)
    (u : ι → ℝ) (hk : ((S.tripleTuples r s t).card : ℝ) ≠ 0) :
    meanT S (fun _ Y _ A B D => g Y A D * B) r s t x u =
      meanP S (fun y a b => g y a b * (ucl S.cls u s - (if r = s then a else 0)
        - (if t = s then b else 0))) r t x u
        / (ncl S.cls s - ind (r = s) - ind (t = s)) := by
  have h := sum_triple02 S r s t (fun i j => g (inner ℝ (x i) (x j)) (u i) (u j)) u
  have hc := sum_triple02 S r s t (fun _ _ => (1 : ℝ)) (fun _ => (1 : ℝ))
  simp only [mul_one, one_mul, ucl_one, sum_const, nsmul_eq_mul] at hc
  unfold meanT meanP
  rw [h]
  rw [hc] at hk ⊢
  have hk2 := right_ne_zero_of_mul hk
  have hk1 := left_ne_zero_of_mul hk
  unfold ind
  field_simp

/-- The mean over the triples of type `(r, s, t)` of a function of the side `12` times the
mark of the third point, as a mean over the pairs of the side's type. -/
theorem meanT_edge12 (S : System C ι) (g : ℝ → ℝ → ℝ → ℝ) (r s t : C) (x : ι → E4)
    (u : ι → ℝ) (hk : ((S.tripleTuples r s t).card : ℝ) ≠ 0) :
    meanT S (fun _ _ Z A B D => g Z B D * A) r s t x u =
      meanP S (fun y a b => g y a b * (ucl S.cls u r - (if s = r then a else 0)
        - (if t = r then b else 0))) s t x u
        / (ncl S.cls r - ind (s = r) - ind (t = r)) := by
  have h := sum_triple12 S r s t (fun i j => g (inner ℝ (x i) (x j)) (u i) (u j)) u
  have hc := sum_triple12 S r s t (fun _ _ => (1 : ℝ)) (fun _ => (1 : ℝ))
  simp only [mul_one, one_mul, ucl_one, sum_const, nsmul_eq_mul] at hc
  unfold meanT meanP
  rw [h]
  rw [hc] at hk ⊢
  have hk2 := right_ne_zero_of_mul hk
  have hk1 := left_ne_zero_of_mul hk
  unfold ind
  field_simp


/-- The mean mark of the first point of the pairs of type `(r, s)` is `U_r / n_r`. -/
theorem meanP_fst (S : System C ι) (r s : C) (x : ι → E4) (u : ι → ℝ)
    (hk : ((S.pairTuples r s).card : ℝ) ≠ 0) :
    meanP S (fun _ a _ => a) r s x u = ucl S.cls u r / ncl S.cls r := by
  unfold meanP
  rw [sum_pairTuples_fst]
  rw [card_pairTuples] at hk ⊢
  have h1 := left_ne_zero_of_mul hk
  have h2 := right_ne_zero_of_mul hk
  field_simp

/-- The mean mark of the second point of the pairs of type `(r, s)` is `U_s / n_s`. -/
theorem meanP_snd (S : System C ι) (r s : C) (x : ι → E4) (u : ι → ℝ)
    (hk : ((S.pairTuples r s).card : ℝ) ≠ 0) :
    meanP S (fun _ _ b => b) r s x u = ucl S.cls u s / ncl S.cls s := by
  unfold meanP
  rw [sum_pairTuples_snd]
  have hc : ((S.pairTuples r s).card : ℝ) = ncl S.cls s * (ncl S.cls r - ind (s = r)) := by
    have := sum_pairTuples_swap S r s (fun _ _ => (1 : ℝ))
    simp only [sum_const, nsmul_eq_mul, mul_one] at this
    rw [this, card_pairTuples]
  rw [hc] at hk ⊢
  have h1 := left_ne_zero_of_mul hk
  have h2 := right_ne_zero_of_mul hk
  field_simp

/-- The class sums of the marks add up to the sum of the marks. -/
theorem sum_ucl [Fintype C] (cls : ι → C) (u : ι → ℝ) : ∑ q, ucl cls u q = ∑ i, u i := by
  unfold ucl; rw [sum_comm]; exact sum_congr rfl fun i _ => by simp

/-- A sum over the points of a function of their class is a sum over the classes. -/
theorem sum_cls [Fintype C] (cls : ι → C) (f : C → ℝ) : ∑ i, f (cls i) = ∑ q, ncl cls q * f q := by
  unfold ncl; simp_rw [sum_mul]; rw [sum_comm]
  exact sum_congr rfl fun i _ => by simp

/-- A sum over the points of their mark times a function of their class. -/
theorem sum_cls_u [Fintype C] (cls : ι → C) (u : ι → ℝ) (f : C → ℝ) :
    ∑ i, u i * f (cls i) = ∑ q, ucl cls u q * f q := by
  unfold ucl; simp_rw [sum_mul]; rw [sum_comm]
  exact sum_congr rfl fun i _ => by simp

theorem meanP_sum {α : Type} (S : System C ι) (s0 : Finset α) (f : α → ℝ → ℝ → ℝ → ℝ)
    (r s : C) (x : ι → E4) (u : ι → ℝ) :
    meanP S (fun y a b => ∑ q ∈ s0, f q y a b) r s x u = ∑ q ∈ s0, meanP S (f q) r s x u := by
  unfold meanP; rw [sum_comm, sum_div]

/-- The edge split: on marks of sum `1`, `g (1 − a − b)` is the sum over the classes `q` of
`g (U_q − [r = q] a − [s = q] b)`. -/
theorem meanP_edge_split [Fintype C] (S : System C ι) (g : ℝ → ℝ → ℝ → ℝ) (r s : C)
    (x : ι → E4) (u : ι → ℝ) (hu : ∑ i, u i = 1) :
    meanP S (fun y a b => g y a b * (1 - a - b)) r s x u =
      ∑ q, meanP S (fun y a b => g y a b * (ucl S.cls u q - (if r = q then a else 0)
        - (if s = q then b else 0))) r s x u := by
  rw [← meanP_sum]
  unfold meanP
  congr 1
  refine sum_congr rfl fun p _ => ?_
  dsimp only
  rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, sum_ucl, hu, sum_ite_eq, sum_ite_eq]
  simp

/-- A class with no third point for the pairs of type `(r, s)` gives nothing. -/
theorem meanP_edge_zero (S : System C ι) (g : ℝ → ℝ → ℝ → ℝ) (r s q : C) (x : ι → E4)
    (u : ι → ℝ) (hk : ncl S.cls q - ind (r = q) - ind (s = q) = 0) :
    meanP S (fun y a b => g y a b * (ucl S.cls u q - (if r = q then a else 0)
      - (if s = q then b else 0))) r s x u = 0 := by
  unfold meanP
  rw [sum_eq_zero, zero_div]
  intro p hp
  unfold System.pairTuples at hp
  simp only [mem_filter, mem_univ, true_and] at hp
  obtain ⟨hne, hr, hs⟩ := hp
  have hji : p.2 ≠ p.1 := Ne.symm hne
  have h1 := ucl_erase2 S.cls u q hji
  have h0 := ncl_erase2 S.cls q hji
  rw [hr, hs, hk] at h0
  have hz : ∀ l ∈ (univ.erase p.1).erase p.2, (if S.cls l = q then (1 : ℝ) else 0) = 0 :=
    (sum_eq_zero_iff_of_nonneg fun l _ => by split_ifs <;> norm_num).mp h0
  have hz' : ∑ l ∈ (univ.erase p.1).erase p.2, (if S.cls l = q then u l else 0) = 0 := by
    refine sum_eq_zero fun l hl => ?_
    have := hz l hl
    split_ifs at this ⊢ with h
    · norm_num at this
    · rfl
  rw [hz', hr, hs] at h1
  dsimp only
  rw [← h1, mul_zero]

namespace FormData

variable (fd : FormData C)

omit [Fintype ι] in
/-- The one-point part is affine in the mark. -/
theorem G1_affine (S : System C ι) (r : C) (a : ℝ) :
    fd.G1 S r a = fd.G1 S r 0 + a * (fd.G1 S r 1 - fd.G1 S r 0) := by
  have key : ∀ a, fd.G1 S r a =
      (∑ k ∈ range fd.K, (fd.Q (k + 1) (r, false) (r, false) : ℝ)
        + ∑ α : Fin 2, ∑ k ∈ range (fd.nr α r),
          (if k = 0 then (if α = 0 then 1 else 0) * (fd.F α r 0 none none : ℝ) else 0))
      + a * (∑ k ∈ range fd.K, ((fd.Q (k + 1) (r, true) (r, true) : ℝ)
          - fd.Q (k + 1) (r, false) (r, false))
        + ∑ α : Fin 2, ∑ k ∈ range (fd.nr α r),
          (if k = 0 then (if α = 0 then -1 / S.h r else 1) * (fd.F α r 0 none none : ℝ)
            else 0)) := by
    intro a
    unfold G1 om
    rw [mul_add, mul_sum, mul_sum]
    simp_rw [mul_sum]
    rw [add_add_add_comm, ← sum_add_distrib, ← sum_add_distrib]
    congr 1
    · exact sum_congr rfl fun k _ => by ring
    · refine sum_congr rfl fun α _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
  rw [key a, key 0, key 1]; ring

end FormData

end D4Packing.MarkedBridge
