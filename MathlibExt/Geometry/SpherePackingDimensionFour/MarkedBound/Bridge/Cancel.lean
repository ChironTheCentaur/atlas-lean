/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.Rows

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false

/-!
# The marked-certificate bridge: the moved terms cancel

The means of the moved terms of the rows add up to `Σ_q (ν_q − μ_q) U_q / n_q`: the flows and
the edges of the pair rows are paid back by the sides of the triple rows, once every side type of a
triple type is a pair type exactly once and every pair type and class `q` with third points of
class `q` lie in the triple types with total weight `1`.
-/

namespace D4Packing.MarkedBridge

open Finset D4Packing.PackingBounds D4Packing.Marked
open scoped Classical

variable {C ι : Type} [Fintype ι]

theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num

theorem list_ind_nonneg {α : Type} (L : List α) (P : α → Prop) :
    0 ≤ (L.map fun p => ind (P p)).sum := by
  induction L with
  | nil => simp
  | cons b L ih => rw [List.map_cons, List.sum_cons]; exact add_nonneg (ind_nonneg _) ih

theorem list_ind_zero {α : Type} (L : List α) (a : α) (G : α → ℝ)
    (h : (L.map fun p => ind (a = p)).sum = 0) : (L.map fun p => ind (a = p) * G p).sum = 0 := by
  induction L with
  | nil => simp
  | cons b L ih =>
    rw [List.map_cons, List.sum_cons] at h ⊢
    have h1 := ind_nonneg (a = b)
    have h2 := list_ind_nonneg L (fun p => a = p)
    have e1 : ind (a = b) = 0 := by linarith
    rw [e1, zero_mul, zero_add]
    exact ih (by linarith)

/-- A list that holds `a` once picks out `G a`. -/
theorem list_ind_one {α : Type} (L : List α) (a : α) (G : α → ℝ)
    (h : (L.map fun p => ind (a = p)).sum = 1) : (L.map fun p => ind (a = p) * G p).sum = G a := by
  induction L with
  | nil => simp at h
  | cons b L ih =>
    rw [List.map_cons, List.sum_cons] at h ⊢
    by_cases hab : a = b
    · have e1 : ind (a = b) = 1 := by simp [ind, hab]
      rw [e1] at h
      rw [e1, one_mul, list_ind_zero L a G (by linarith), add_zero, hab]
    · have e1 : ind (a = b) = 0 := by simp [ind, hab]
      rw [e1] at h
      rw [e1, zero_mul, zero_add]
      exact ih (by linarith)

theorem list_sum_add {α : Type} (L : List α) (f g : α → ℝ) :
    (L.map fun a => f a + g a).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem list_sum_comm {α β : Type} (L : List α) (K : List β) (f : α → β → ℝ) :
    (L.map fun a => (K.map fun b => f a b).sum).sum =
      (K.map fun b => (L.map fun a => f a b).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, list_sum_add K (fun b => f a b) (fun b => (L.map fun a => f a b).sum)]

theorem list_sum_finset {α β : Type} (L : List α) (s : Finset β) (f : α → β → ℝ) :
    (L.map fun a => ∑ b ∈ s, f a b).sum = ∑ b ∈ s, (L.map fun a => f a b).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih, sum_add_distrib]

theorem list_sum_mul {α : Type} (L : List α) (f : α → ℝ) (c : ℝ) :
    (L.map fun a => f a * c).sum = (L.map f).sum * c := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- The flows of a triple type over the pair types are its side flows. -/
theorem flow_cancel (ps : List (C × C)) (t : C × C × C) (Fl : C × C → ℝ)
    (hside : ∀ e, (ps.map fun p => ind (sideT t e = p)).sum = 1) :
    (ps.map fun p => ind (cntS t p ≠ 0) * Fl p).sum =
      ∑ e : Fin 3, Fl (sideT t e) / cntS t (sideT t e) := by
  have step : ∀ e : Fin 3, Fl (sideT t e) / cntS t (sideT t e) =
      (ps.map fun p => ind (sideT t e = p) * (Fl p / cntS t p)).sum := fun e =>
    (list_ind_one ps (sideT t e) (fun p => Fl p / cntS t p) (hside e)).symm
  rw [sum_congr rfl fun e _ => step e, ← list_sum_finset]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  rw [← sum_mul]
  change ind (cntS t p ≠ 0) * Fl p = cntS t p * (Fl p / cntS t p)
  by_cases h : cntS t p = 0
  · simp [ind, h]
  · simp only [ind, h, ne_eq, not_false_eq_true, ↓reduceIte, one_mul]; field_simp

/-- The weight with which the sides of the triple types `ts` count the pair type `p` with third
class `q`. -/
noncomputable def wE (ts : List (C × C × C)) (p : C × C) (q : C) : ℝ :=
  (ts.map fun t => ∑ e : Fin 3, ind (sideT t e = p ∧ thirdT t e = q) / cntS t p).sum

/-- The edges of the pair types are the sides of the triple types. -/
theorem edge_cancel [Fintype C] (ps : List (C × C)) (ts : List (C × C × C)) (E : C × C → C → ℝ)
    (hside : ∀ t ∈ ts, ∀ e, (ps.map fun p => ind (sideT t e = p)).sum = 1)
    (hW : ∀ p ∈ ps, ∀ q, E p q = 0 ∨ wE ts p q = 1) :
    (ts.map fun t => ∑ e : Fin 3, E (sideT t e) (thirdT t e) / cntS t (sideT t e)).sum =
      (ps.map fun p => ∑ q, E p q).sum := by
  set f : C × C × C → Fin 3 → C × C → C → ℝ := fun t e p q =>
    ind (sideT t e = p ∧ thirdT t e = q) / cntS t p * E p q with hf
  have step1 : ∀ t ∈ ts, ∑ e : Fin 3, E (sideT t e) (thirdT t e) / cntS t (sideT t e) =
      ∑ e : Fin 3, (ps.map fun p => ∑ q, f t e p q).sum := by
    intro t ht
    refine sum_congr rfl fun e _ => ?_
    rw [← list_ind_one ps (sideT t e) (fun p => E p (thirdT t e) / cntS t p) (hside t ht e)]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    rw [hf]
    dsimp only
    have : ∀ q, ind (sideT t e = p ∧ thirdT t e = q) / cntS t p * E p q =
        ind (sideT t e = p) * (if thirdT t e = q then E p q / cntS t p else 0) := by
      intro q
      by_cases h1 : sideT t e = p <;> by_cases h2 : thirdT t e = q <;>
        simp [ind, h1, h2, div_eq_inv_mul]
    rw [sum_congr rfl fun q _ => this q, ← mul_sum, sum_ite_eq]
    simp
  rw [List.map_congr_left step1]
  calc (ts.map fun t => ∑ e : Fin 3, (ps.map fun p => ∑ q, f t e p q).sum).sum
      = (ts.map fun t => (ps.map fun p => ∑ e : Fin 3, ∑ q, f t e p q).sum).sum := by
        congr 1
        exact List.map_congr_left fun t _ =>
          (list_sum_finset ps univ (fun p e => ∑ q, f t e p q)).symm
    _ = (ps.map fun p => (ts.map fun t => ∑ e : Fin 3, ∑ q, f t e p q).sum).sum :=
        list_sum_comm _ _ _
    _ = (ps.map fun p => ∑ q, E p q).sum := by
        congr 1
        refine List.map_congr_left fun p hp => ?_
        have h1 : ∀ t, ∑ e : Fin 3, ∑ q, f t e p q = ∑ q, ∑ e : Fin 3, f t e p q :=
          fun t => sum_comm
        rw [List.map_congr_left fun t _ => h1 t, list_sum_finset]
        refine sum_congr rfl fun q _ => ?_
        have h2 : ∀ t, ∑ e : Fin 3, f t e p q =
            (∑ e : Fin 3, ind (sideT t e = p ∧ thirdT t e = q) / cntS t p) * E p q :=
          fun t => by rw [hf, sum_mul]
        rw [List.map_congr_left fun t _ => h2 t, list_sum_mul]
        change wE ts p q * E p q = E p q
        rcases hW p hp q with h | h
        · rw [h, mul_zero]
        · rw [h, one_mul]

theorem meanP_list {α : Type} (S : System C ι) (L : List α) (g : α → ℝ → ℝ → ℝ → ℝ) (r s : C)
    (x : ι → E4) (u : ι → ℝ) :
    meanP S (fun y a b => (L.map fun t => g t y a b).sum) r s x u =
      (L.map fun t => meanP S (g t) r s x u).sum := by
  induction L with
  | nil => simp [meanP]
  | cons t L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [meanP_add S (g t) (fun y a b => (L.map fun t => g t y a b).sum), ih]

/-- The edge mean `E_{p,q}`: the edge of `p` times the marks of the third points of class `q`. -/
noncomputable def edgeMean (M : MoveData C) (S : System C ι) (p : C × C) (q : C) (x : ι → E4)
    (u : ι → ℝ) : ℝ :=
  meanP S (fun y a b => M.edge p y * (ucl S.cls u q - (if p.1 = q then a else 0)
    - (if p.2 = q then b else 0))) p.1 p.2 x u

/-- The shares of the class `q` over the pair types. -/
noncomputable def shC (M : MoveData C) (q : C) : ℝ :=
  (M.ps.map fun p => ind (p.1 = q ∨ p.2 = q) * M.share q p).sum

/-- The margins of the class `q` over the triple types. -/
noncomputable def mgC (M : MoveData C) (q : C) : ℝ :=
  (M.ts.map fun t => ind (cntC t q ≠ 0) * M.marg t q).sum

theorem meanP_movP [Fintype C] (M : MoveData C) (S : System C ι) (p : C × C) (x : ι → E4)
    (u : ι → ℝ) (hp : (S.pairTuples p.1 p.2).Nonempty) (hu : ∑ i, u i = 1) :
    meanP S (M.movP p) p.1 p.2 x u =
      ∑ q, ind (p.1 = q ∨ p.2 = q) * M.share q p * (ucl S.cls u q / ncl S.cls q)
      + ∑ q, edgeMean M S p q x u
      + (M.ts.map fun t => ind (cntS t p ≠ 0) * meanP S (M.flow t p) p.1 p.2 x u).sum := by
  have hk : ((S.pairTuples p.1 p.2).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hp).ne'
  unfold MoveData.movP
  rw [meanP_add, meanP_add, meanP_edge_split S _ _ _ x u hu, meanP_list]
  simp only [meanP_const_mul]
  congr 2
  by_cases h : p.1 = p.2
  · simp only [h, ↓reduceIte]
    rw [h] at hk
    rw [meanP_const_mul S _ (fun _ a b => a + b),
      meanP_add S (fun _ a _ => a) (fun _ _ b => b), meanP_fst S _ _ x u hk,
      meanP_snd S _ _ x u hk]
    have e : ∀ q, ind (p.2 = q ∨ p.2 = q) * M.share q p * (ucl S.cls u q / ncl S.cls q) =
        if p.2 = q then M.share q p * (ucl S.cls u q / ncl S.cls q) else 0 := by
      intro q; by_cases hq : p.2 = q <;> simp [ind, hq]
    rw [sum_congr rfl fun q _ => e q, sum_ite_eq]
    simp only [mem_univ, ↓reduceIte]
    ring
  · simp only [h, ↓reduceIte]
    rw [meanP_add S (fun _ a _ => M.share p.1 p * a) (fun _ _ b => M.share p.2 p * b),
      meanP_const_mul S _ (fun _ a _ => a), meanP_const_mul S _ (fun _ _ b => b),
      meanP_fst S _ _ x u hk, meanP_snd S _ _ x u hk]
    have e : ∀ q, ind (p.1 = q ∨ p.2 = q) * M.share q p * (ucl S.cls u q / ncl S.cls q) =
        (if p.1 = q then M.share q p * (ucl S.cls u q / ncl S.cls q) else 0)
        + (if p.2 = q then M.share q p * (ucl S.cls u q / ncl S.cls q) else 0) := by
      intro q
      by_cases h1 : p.1 = q <;> by_cases h2 : p.2 = q
      · exact absurd (h1.trans h2.symm) h
      all_goals simp [ind, h1, h2]
    rw [sum_congr rfl fun q _ => e q, sum_add_distrib, sum_ite_eq, sum_ite_eq]
    simp only [mem_univ, ↓reduceIte]

theorem marg_regroup [Fintype C] (M : MoveData C) (t : C × C × C) (X : C → ℝ) :
    M.marg t t.1 / cntC t t.1 * X t.1 + M.marg t t.2.1 / cntC t t.2.1 * X t.2.1
        + M.marg t t.2.2 / cntC t t.2.2 * X t.2.2 =
      ∑ q, ind (cntC t q ≠ 0) * M.marg t q * X q := by
  have e : ∀ q, ind (cntC t q ≠ 0) * M.marg t q * X q =
      ∑ a : Fin 3, ind (posT t a = q) * (M.marg t q / cntC t q * X q) := by
    intro q
    rw [← sum_mul]
    change _ = cntC t q * _
    by_cases h : cntC t q = 0
    · simp [ind, h]
    · simp only [ind, h, ne_eq, not_false_eq_true, ↓reduceIte, one_mul]; field_simp
  rw [sum_congr rfl fun q _ => e q, sum_comm]
  have e2 : ∀ a : Fin 3, ∑ q, ind (posT t a = q) * (M.marg t q / cntC t q * X q) =
      M.marg t (posT t a) / cntC t (posT t a) * X (posT t a) := by
    intro a
    simp only [ind, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
  rw [sum_congr rfl fun a _ => e2 a, Fin.sum_univ_three]
  simp [posT]

/-- **The moved terms cancel** up to `Σ_q (ν_q − μ_q) U_q / n_q`. -/
theorem moved_total [Fintype C] (M : MoveData C) (S : System C ι) (x : ι → E4) (u : ι → ℝ)
    (hP : ∀ p ∈ M.ps, (S.pairTuples p.1 p.2).Nonempty)
    (hT : ∀ t ∈ M.ts, (S.tripleTuples t.1 t.2.1 t.2.2).Nonempty)
    (hside : ∀ t ∈ M.ts, ∀ e, (M.ps.map fun p => ind (sideT t e = p)).sum = 1)
    (hW : ∀ p ∈ M.ps, ∀ q, ncl S.cls q - ind (p.1 = q) - ind (p.2 = q) = 0 ∨ wE M.ts p q = 1)
    (hu : ∑ i, u i = 1) :
    (M.ps.map fun p => meanP S (M.movP p) p.1 p.2 x u).sum
      + (M.ts.map fun t => meanT S (M.movT S t) t.1 t.2.1 t.2.2 x u).sum =
      ∑ q, (shC M q - mgC M q) * (ucl S.cls u q / ncl S.cls q) := by
  set X : C → ℝ := fun q => ucl S.cls u q / ncl S.cls q with hX
  set Fl : C × C × C → C × C → ℝ := fun t p => meanP S (M.flow t p) p.1 p.2 x u with hFl
  set E : C × C → C → ℝ := fun p q => edgeMean M S p q x u with hE
  have hp1 : ∀ p ∈ M.ps, meanP S (M.movP p) p.1 p.2 x u =
      ∑ q, ind (p.1 = q ∨ p.2 = q) * M.share q p * X q + ∑ q, E p q
        + (M.ts.map fun t => ind (cntS t p ≠ 0) * Fl t p).sum :=
    fun p hp => meanP_movP M S p x u (hP p hp) hu
  have ht1 : ∀ t ∈ M.ts, meanT S (M.movT S t) t.1 t.2.1 t.2.2 x u =
      -(∑ q, ind (cntC t q ≠ 0) * M.marg t q * X q)
        - (∑ e : Fin 3, Fl t (sideT t e) / cntS t (sideT t e)
          + ∑ e : Fin 3, E (sideT t e) (thirdT t e) / cntS t (sideT t e)) := by
    intro t ht
    rw [meanT_movT M S t x u (hT t ht), ← marg_regroup M t X, ← sum_add_distrib,
      Fin.sum_univ_three]
    unfold sideMean
    simp only [add_div, hX, hFl, hE, edgeMean]
  rw [List.map_congr_left hp1, List.map_congr_left ht1, list_sum_add, list_sum_add]
  have hneg : ∀ (L : List (C × C × C)) (f g : C × C × C → ℝ),
      (L.map fun t => -f t - g t).sum = -(L.map f).sum - (L.map g).sum := by
    intro L f g
    induction L with
    | nil => simp
    | cons a L ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [hneg, List.map_congr_left fun t _ => (rfl : _ = (_ : ℝ) + _), list_sum_add]
  -- flows
  have hC : (M.ps.map fun p => (M.ts.map fun t => ind (cntS t p ≠ 0) * Fl t p).sum).sum =
      (M.ts.map fun t => ∑ e : Fin 3, Fl t (sideT t e) / cntS t (sideT t e)).sum := by
    rw [list_sum_comm]
    exact congrArg List.sum (List.map_congr_left fun t ht => flow_cancel M.ps t (Fl t) (hside t ht))
  -- edges
  have hB : (M.ps.map fun p => ∑ q, E p q).sum =
      (M.ts.map fun t => ∑ e : Fin 3, E (sideT t e) (thirdT t e) / cntS t (sideT t e)).sum := by
    refine (edge_cancel M.ps M.ts E hside fun p hp q => ?_).symm
    rcases hW p hp q with h | h
    · left
      simp only [hE, edgeMean]
      exact meanP_edge_zero S _ p.1 p.2 q x u h
    · exact Or.inr h
  -- shares and margins
  have hA : (M.ps.map fun p => ∑ q, ind (p.1 = q ∨ p.2 = q) * M.share q p * X q).sum =
      ∑ q, shC M q * X q := by
    rw [list_sum_finset]
    exact sum_congr rfl fun q _ => by rw [shC, list_sum_mul]
  have hD : (M.ts.map fun t => ∑ q, ind (cntC t q ≠ 0) * M.marg t q * X q).sum =
      ∑ q, mgC M q * X q := by
    rw [list_sum_finset]
    exact sum_congr rfl fun q _ => by rw [mgC, list_sum_mul]
  rw [hA, hB, hC, hD]
  simp only [sub_mul, sum_sub_distrib]
  ring

end D4Packing.MarkedBridge
