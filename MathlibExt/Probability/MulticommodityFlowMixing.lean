/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MulticommodityFlow

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sinclair's Theorem 8: Rapid Mixing Yields a Low-Congestion Multicommodity Flow

Proves **Sinclair's Theorem 8** (A. Sinclair, *Combin. Probab. Comput.* **1** (1992), 351–370):
if a finite reversible Markov chain `(π, P)` with `π > 0` is `1/4`-mixed in total variation for all
times `t ≥ τ`, then there exists a `MulticommodityFlow π P` whose edge load satisfies
`F.load u v ≤ 16 * τ * (π u * P u v)` on every oriented edge `(u, v)`.

## Proof outline

1. **Loop erasure (`loopErase`)**: recursively erases cycles from any walk `x :: l`, producing a
   simple path from `x` with the same endpoint `pathEnd` whose edge list
   `pathEdges x (loopErase x l)` is a `List.Sublist` of `pathEdges x l` (so every edge has positive
   capacity and edge multiplicities do not increase).
2. **Trajectory probability (`walkProb`)**: for `m := 2 * τ`, the sum of
   `walkProb P x (List.ofFn w)` over all `w : Fin m → S` ending at `y` equals `(P ^ m) x y`, which
   is at least `π y / 8 > 0` by Sinclair's Lemma 7 (`div_eight_le_pow_apply`).
3. **Edge-load accounting**: routing `π x * π y * walkProb P x (List.ofFn w) / (P ^ m) x y` along
   `loopErase x (List.ofFn w)` for each positive-probability `m`-step walk `w` from `x` to `y`
   satisfies the demand `π x * π y` and bounds each oriented edge load by
   `8 * ∑ x, π x * ∑ w, walkProb P x (ofFn w) * count (u, v) = 8 * m * π u * P u v`
   `= 16 * τ * Q(u, v)` using stationarity `π P = π`.
-/

@[expose] public section

set_option autoImplicit false

open Finset Matrix
open MathlibExt.Probability.CanonicalPaths MathlibExt.Probability.MarkovMixing
open MathlibExt.Probability.Flows ProbabilityTheory

namespace MathlibExt.Probability.Flows

section LoopErasure

variable {S : Type*}

/-- Oriented edges of a vertex list `v₀ :: v₁ :: … :: v_k`. -/
private def edgesOf : List S → List (S × S)
  | [] => []
  | [_] => []
  | a :: b :: l => (a, b) :: edgesOf (b :: l)

private lemma edgesOf_cons (x : S) (l : List S) : edgesOf (x :: l) = pathEdges x l := by
  induction l generalizing x with
  | nil => rfl
  | cons v l ih => simp [edgesOf, pathEdges, ih]

variable [DecidableEq S]

/-- Drop the prefix of a list strictly preceding the first occurrence of `a`. -/
def dropTo (a : S) : List S → List S
  | [] => []
  | b :: l => if b = a then b :: l else dropTo a l

private lemma dropTo_sublist (a : S) (l : List S) : List.Sublist (dropTo a l) l := by
  induction l with
  | nil => simp [dropTo]
  | cons b l ih =>
    unfold dropTo
    split_ifs
    · exact List.Sublist.refl _
    · exact ih.trans (List.sublist_cons_self b l)

private lemma edgesOf_dropTo_sublist (a : S) (l : List S) :
    List.Sublist (edgesOf (dropTo a l)) (edgesOf l) := by
  induction l with
  | nil => simp [dropTo, edgesOf]
  | cons b l ih =>
    cases l with
    | nil =>
      unfold dropTo
      split_ifs <;> simp [dropTo, edgesOf]
    | cons c t =>
      unfold dropTo
      split_ifs
      · exact List.Sublist.refl _
      · exact ih.trans (List.sublist_cons_self (b, c) (edgesOf (c :: t)))

private lemma dropTo_eq_cons_of_mem {a b : S} {l : List S} (h : a ∈ b :: l) :
    ∃ t : List S, dropTo a (b :: l) = a :: t ∧ pathEnd a t = pathEnd b l := by
  induction l generalizing b with
  | nil =>
    simp only [List.mem_singleton] at h
    subst h
    exact ⟨[], by simp [dropTo], rfl⟩
  | cons c t ih =>
    unfold dropTo
    by_cases hba : b = a
    · subst hba
      exact ⟨c :: t, by simp, rfl⟩
    · simp only [hba, ↓reduceIte]
      have hmem : a ∈ c :: t := by
        simpa [Ne.symm hba] using h
      obtain ⟨r, hr, hend⟩ := ih hmem
      exact ⟨r, hr, hend⟩

/-- Erase loops from the walk `x :: l`, returning the tail of a simple path starting at `x`
with the same endpoint and a sublist of the original oriented edges. -/
def loopErase : S → List S → List S
  | _, [] => []
  | x, v :: l =>
    let r := loopErase v l
    if x ∈ v :: r then (dropTo x (v :: r)).tail else v :: r

private lemma cons_loopErase_eq_dropTo {x v : S} {l : List S}
    (hx : x ∈ v :: loopErase v l) :
    x :: loopErase x (v :: l) = dropTo x (v :: loopErase v l) := by
  obtain ⟨t, ht, _⟩ := dropTo_eq_cons_of_mem hx
  simp [loopErase, hx, ht]

theorem pathEnd_loopErase (x : S) (l : List S) :
    pathEnd x (loopErase x l) = pathEnd x l := by
  induction l generalizing x with
  | nil => rfl
  | cons v l ih =>
    set r := loopErase v l
    have ihr : pathEnd v r = pathEnd v l := ih v
    by_cases hx : x ∈ v :: r
    · obtain ⟨t, ht, hend⟩ := dropTo_eq_cons_of_mem hx
      have heq : loopErase x (v :: l) = t := by simp [loopErase, r, hx, ht]
      rw [heq, hend, ihr]
      rfl
    · have heq : loopErase x (v :: l) = v :: r := by simp [loopErase, r, hx]
      rw [heq, pathEnd, ihr]
      rfl

theorem nodup_cons_loopErase (x : S) (l : List S) : (x :: loopErase x l).Nodup := by
  induction l generalizing x with
  | nil => simp [loopErase]
  | cons v l ih =>
    by_cases hx : x ∈ v :: loopErase v l
    · rw [cons_loopErase_eq_dropTo hx]
      exact (ih v).sublist (dropTo_sublist x _)
    · have heq : loopErase x (v :: l) = v :: loopErase v l := by simp [loopErase, hx]
      rw [heq]
      exact List.nodup_cons.mpr ⟨hx, ih v⟩

theorem pathEdges_loopErase_sublist (x : S) (l : List S) :
    List.Sublist (pathEdges x (loopErase x l)) (pathEdges x l) := by
  induction l generalizing x with
  | nil => simp [loopErase, pathEdges]
  | cons v l ih =>
    by_cases hx : x ∈ v :: loopErase v l
    · rw [← edgesOf_cons, cons_loopErase_eq_dropTo hx]
      have h1 : List.Sublist (edgesOf (dropTo x (v :: loopErase v l)))
          (edgesOf (v :: loopErase v l)) := edgesOf_dropTo_sublist x _
      rw [edgesOf_cons] at h1
      exact h1.trans ((ih v).trans (List.sublist_cons_self _ _))
    · have heq : loopErase x (v :: l) = v :: loopErase v l := by simp [loopErase, hx]
      rw [heq, pathEdges, pathEdges]
      exact (ih v).cons_cons (x, v)

end LoopErasure

section WalkProbabilities

variable {S : Type*}

/-- Probability of following the trajectory `x :: l` under transition matrix `P`. -/
def walkProb (P : Matrix S S ℝ) : S → List S → ℝ
  | _, [] => 1
  | x, v :: l => P x v * walkProb P v l

private lemma walkProb_nonneg {P : Matrix S S ℝ} (hP : ∀ u v, 0 ≤ P u v)
    (x : S) (l : List S) : 0 ≤ walkProb P x l := by
  induction l generalizing x with
  | nil => simp [walkProb]
  | cons v l ih => exact mul_nonneg (hP x v) (ih v)

private lemma edge_pos_of_walkProb_pos {P : Matrix S S ℝ} (hP : ∀ u v, 0 ≤ P u v)
    {x : S} {l : List S} (hpos : 0 < walkProb P x l) :
    ∀ e ∈ pathEdges x l, 0 < P e.1 e.2 := by
  induction l generalizing x with
  | nil => intro _ he; simp [pathEdges] at he
  | cons v l ih =>
    simp only [walkProb] at hpos
    have hv_nn : 0 ≤ walkProb P v l := walkProb_nonneg hP v l
    have hxv : 0 < P x v := pos_of_mul_pos_left hpos hv_nn
    have hrem : 0 < walkProb P v l := pos_of_mul_pos_right hpos (hP x v)
    intro e he
    simp only [pathEdges, List.mem_cons] at he
    rcases he with rfl | he
    · exact hxv
    · exact ih hrem e he

private lemma ofFn_finCons {m : ℕ} (v : S) (w : Fin m → S) :
    List.ofFn (Fin.cons v w : Fin (m + 1) → S) = v :: List.ofFn w := by
  rw [List.ofFn_succ]
  rfl

variable [Fintype S] [DecidableEq S]

private lemma sum_walkProb_eq_pow (P : Matrix S S ℝ) (m : ℕ) (x y : S) :
    ∑ w : Fin m → S, (if pathEnd x (List.ofFn w) = y then walkProb P x (List.ofFn w) else 0) =
      (P ^ m) x y := by
  induction m generalizing x with
  | zero =>
    have h1 : ∀ w : Fin 0 → S, List.ofFn w = [] := fun w => by simp
    simp only [h1, pathEnd, walkProb, pow_zero, Matrix.one_apply, Fintype.sum_unique]
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply]
    have hsplit := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) => S))
      (fun p : S × (Fin m → S) =>
        if pathEnd x (List.ofFn (Fin.cons p.1 p.2)) = y then
          walkProb P x (List.ofFn (Fin.cons p.1 p.2))
        else 0)
      (fun w : Fin (m + 1) → S =>
        if pathEnd x (List.ofFn w) = y then walkProb P x (List.ofFn w) else 0)
      (fun _ => rfl)
    rw [← hsplit, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [ofFn_finCons, pathEnd, walkProb]
    rw [← ih v, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> ring

private lemma sum_walkProb_eq_one {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S)
    (m : ℕ) (x : S) :
    ∑ w : Fin m → S, walkProb P x (List.ofFn w) = 1 := by
  induction m generalizing x with
  | zero => simp [walkProb]
  | succ m ih =>
    have hsplit := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) => S))
      (fun p : S × (Fin m → S) => walkProb P x (List.ofFn (Fin.cons p.1 p.2)))
      (fun w : Fin (m + 1) → S => walkProb P x (List.ofFn w))
      (fun _ => rfl)
    rw [← hsplit, Fintype.sum_prod_type]
    calc ∑ v : S, ∑ w : Fin m → S, walkProb P x (List.ofFn (Fin.cons v w))
        = ∑ v : S, P x v * ∑ w : Fin m → S, walkProb P v (List.ofFn w) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          simp only [ofFn_finCons, walkProb, ← Finset.mul_sum]
      _ = ∑ v : S, P x v := by simp [ih]
      _ = 1 := sum_row_of_mem_rowStochastic hP x

private lemma sum_pi_walkProb_count {π : S → ℝ} {P : Matrix S S ℝ}
    (hP : P ∈ rowStochastic ℝ S) (hstat : ∀ v, ∑ x, π x * P x v = π v)
    (m : ℕ) (u v : S) :
    ∑ x : S, π x * ∑ w : Fin m → S,
        walkProb P x (List.ofFn w) * ((pathEdges x (List.ofFn w)).count (u, v) : ℝ) =
      (m : ℝ) * (π u * P u v) := by
  induction m with
  | zero => simp [pathEdges]
  | succ m ih =>
    have hstep : ∀ x : S,
        ∑ w : Fin (m + 1) → S,
          walkProb P x (List.ofFn w) * ((pathEdges x (List.ofFn w)).count (u, v) : ℝ) =
        (if x = u then P u v else 0) +
          ∑ v₀ : S, P x v₀ * ∑ w : Fin m → S,
            walkProb P v₀ (List.ofFn w) * ((pathEdges v₀ (List.ofFn w)).count (u, v) : ℝ) := by
      intro x
      have hsplit := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) => S))
        (fun p : S × (Fin m → S) =>
          walkProb P x (List.ofFn (Fin.cons p.1 p.2)) *
            ((pathEdges x (List.ofFn (Fin.cons p.1 p.2))).count (u, v) : ℝ))
        (fun w : Fin (m + 1) → S =>
          walkProb P x (List.ofFn w) * ((pathEdges x (List.ofFn w)).count (u, v) : ℝ))
        (fun _ => rfl)
      rw [← hsplit, Fintype.sum_prod_type]
      have hadd : ∀ v₀ : S,
          ∑ w : Fin m → S,
            walkProb P x (List.ofFn (Fin.cons v₀ w)) *
              ((pathEdges x (List.ofFn (Fin.cons v₀ w))).count (u, v) : ℝ) =
          (if (x, v₀) = (u, v) then P x v₀ else 0) +
            P x v₀ * ∑ w : Fin m → S,
              walkProb P v₀ (List.ofFn w) * ((pathEdges v₀ (List.ofFn w)).count (u, v) : ℝ) := by
        intro v₀
        have hterm : ∀ w : Fin m → S,
            walkProb P x (List.ofFn (Fin.cons v₀ w)) *
              ((pathEdges x (List.ofFn (Fin.cons v₀ w))).count (u, v) : ℝ) =
            (if (x, v₀) = (u, v) then P x v₀ * walkProb P v₀ (List.ofFn w) else 0) +
              P x v₀ * (walkProb P v₀ (List.ofFn w) *
                ((pathEdges v₀ (List.ofFn w)).count (u, v) : ℝ)) := by
          intro w
          simp only [ofFn_finCons, walkProb, pathEdges, List.count_cons, beq_iff_eq]
          split_ifs with h <;> push_cast <;> ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        split_ifs
        · rw [← Finset.mul_sum, sum_walkProb_eq_one hP m v₀, mul_one]
        · simp
      simp_rw [hadd, Finset.sum_add_distrib]
      congr 1
      by_cases hxu : x = u
      · subst hxu
        simp only [↓reduceIte, Prod.mk.injEq, true_and]
        rw [Finset.sum_ite_eq' Finset.univ v (fun z => P x z)]
        simp
      · simp [hxu]
    simp_rw [hstep, mul_add, Finset.sum_add_distrib]
    have hfirst : ∑ x : S, π x * (if x = u then P u v else 0) = π u * P u v := by
      have : ∀ x : S, π x * (if x = u then P u v else 0) = if x = u then π u * P u v else 0 := by
        intro x; split_ifs with h <;> simp [h]
      simp_rw [this]
      simp
    have hsecond :
        ∑ x : S, π x * ∑ v₀ : S, P x v₀ * ∑ w : Fin m → S,
          walkProb P v₀ (List.ofFn w) * ((pathEdges v₀ (List.ofFn w)).count (u, v) : ℝ) =
        (m : ℝ) * (π u * P u v) := by
      calc ∑ x : S, π x * ∑ v₀ : S, P x v₀ * ∑ w : Fin m → S,
              walkProb P v₀ (List.ofFn w) * ((pathEdges v₀ (List.ofFn w)).count (u, v) : ℝ)
          = ∑ x : S, ∑ v₀ : S, (π x * P x v₀) * ∑ w : Fin m → S,
              walkProb P v₀ (List.ofFn w) * ((pathEdges v₀ (List.ofFn w)).count (u, v) : ℝ) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v₀ _ => by ring
        _ = ∑ v₀ : S, (∑ x : S, π x * P x v₀) * ∑ w : Fin m → S,
              walkProb P v₀ (List.ofFn w) * ((pathEdges v₀ (List.ofFn w)).count (u, v) : ℝ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v₀ _ => by rw [Finset.sum_mul]
        _ = ∑ v₀ : S, π v₀ * ∑ w : Fin m → S,
              walkProb P v₀ (List.ofFn w) * ((pathEdges v₀ (List.ofFn w)).count (u, v) : ℝ) := by
            refine Finset.sum_congr rfl fun v₀ _ => by rw [hstat v₀]
        _ = (m : ℝ) * (π u * P u v) := ih
    rw [hfirst, hsecond]
    push_cast
    ring

end WalkProbabilities

section SinclairTheorem8

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **Sinclair's Theorem 8: rapid mixing implies a low-congestion multicommodity flow**
(A. Sinclair, *Combin. Probab. Comput.* **1** (1992), Theorem 8: `ρ ≤ 16 τ`).

Let `P` be a row-stochastic matrix satisfying detailed balance with respect to a positive
probability distribution `π`, and suppose `d_TV(Pᵗ(x, ·), π) ≤ 1/4` for all `x` and `t ≥ τ`.
Then there exists a `MulticommodityFlow π P` whose edge load on every oriented edge `(u, v)` is at
most `16 * τ * (π u * P u v)`. -/
theorem exists_multicommodityFlow_load_le_sixteen_mul {π : S → ℝ} (hπ : ∀ x, 0 < π x)
    (hπ1 : ∑ x, π x = 1) {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S)
    (hrev : IsDetailedBalance π P) {τ : ℕ}
    (hτ : ∀ x, ∀ t, τ ≤ t → tvDist (fun y => (P ^ t) x y) π ≤ 1 / 4) :
    ∃ F : MulticommodityFlow π P, ∀ u v, F.load u v ≤ 16 * (τ : ℝ) * (π u * P u v) := by
  classical
  set m : ℕ := 2 * τ
  have hPnn : ∀ u v, 0 ≤ P u v := fun u v => nonneg_of_mem_rowStochastic hP
  have hstat : ∀ v, ∑ x, π x * P x v = π v := fun v => by
    calc ∑ x, π x * P x v = ∑ x, π v * P v x := Finset.sum_congr rfl fun x _ => hrev x v
      _ = π v * ∑ x, P v x := (Finset.mul_sum _ _ _).symm
      _ = π v := by rw [sum_row_of_mem_rowStochastic hP v, mul_one]
  have hL7 : ∀ x y, π y / 8 ≤ (P ^ m) x y :=
    fun x y => div_eight_le_pow_apply hπ hπ1 hP hrev hτ le_rfl x y
  have hPm_pos : ∀ x y, 0 < (P ^ m) x y := fun x y => by
    have := hL7 x y
    linarith [hπ y]
  let W : S → S → Finset (Fin m → S) := fun x y =>
    Finset.univ.filter fun w => pathEnd x (List.ofFn w) = y ∧ 0 < walkProb P x (List.ofFn w)
  have hW_sum : ∀ x y, ∑ w ∈ W x y, walkProb P x (List.ofFn w) = (P ^ m) x y := by
    intro x y
    rw [← sum_walkProb_eq_pow P m x y, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hend : pathEnd x (List.ofFn w) = y
    · by_cases hpos : 0 < walkProb P x (List.ofFn w)
      · simp [hend, hpos]
      · have hzero : walkProb P x (List.ofFn w) = 0 :=
          le_antisymm (not_lt.mp hpos) (walkProb_nonneg hPnn x _)
        simp [hend, hzero]
    · simp [hend]
  let F : MulticommodityFlow π P :=
    { paths := fun x y => (W x y).image fun w => loopErase x (List.ofFn w)
      weight := fun x y p =>
        (π x * π y / (P ^ m) x y) *
          ∑ w ∈ (W x y).filter (fun w => loopErase x (List.ofFn w) = p),
            walkProb P x (List.ofFn w)
      weight_nonneg := fun x y p => by
        refine mul_nonneg (div_nonneg (mul_nonneg (hπ x).le (hπ y).le) (hPm_pos x y).le) ?_
        exact Finset.sum_nonneg fun w _ => walkProb_nonneg hPnn x _
      pathEnd_eq := fun x y _ p hp => by
        rcases Finset.mem_image.mp hp with ⟨w, hw, rfl⟩
        rw [pathEnd_loopErase]
        exact (Finset.mem_filter.mp hw).2.1
      nodup := fun x y _ p hp => by
        rcases Finset.mem_image.mp hp with ⟨w, _, rfl⟩
        exact nodup_cons_loopErase x _
      edge_pos := fun x y _ p hp e he => by
        rcases Finset.mem_image.mp hp with ⟨w, hw, rfl⟩
        have hwpos : 0 < walkProb P x (List.ofFn w) := (Finset.mem_filter.mp hw).2.2
        have he' : e ∈ pathEdges x (List.ofFn w) :=
          (pathEdges_loopErase_sublist x (List.ofFn w)).subset he
        exact mul_pos (hπ e.1) (edge_pos_of_walkProb_pos hPnn hwpos e he')
      demand := fun x y _ => by
        rw [← Finset.mul_sum]
        have hfib :
            ∑ p ∈ (W x y).image (fun w => loopErase x (List.ofFn w)),
              ∑ w ∈ (W x y).filter (fun w => loopErase x (List.ofFn w) = p),
                walkProb P x (List.ofFn w) =
            ∑ w ∈ W x y, walkProb P x (List.ofFn w) :=
          Finset.sum_fiberwise_of_maps_to (fun _ hw => Finset.mem_image_of_mem _ hw) _
        rw [hfib, hW_sum x y]
        have hne : (P ^ m) x y ≠ 0 := (hPm_pos x y).ne'
        field_simp [hne] }
  refine ⟨F, fun u v => ?_⟩
  have hratio : ∀ x y, π x * π y / (P ^ m) x y ≤ 8 * π x := by
    intro x y
    rw [div_le_iff₀ (hPm_pos x y)]
    have h7 := hL7 x y
    have hπx := (hπ x).le
    nlinarith
  have hxy_le : ∀ x y,
      (if x = y then (0 : ℝ) else
        ∑ p ∈ F.paths x y, F.weight x y p * ((pathEdges x p).count (u, v) : ℝ)) ≤
      8 * π x * ∑ w ∈ W x y,
        walkProb P x (List.ofFn w) * ((pathEdges x (List.ofFn w)).count (u, v) : ℝ) := by
    intro x y
    split_ifs with hxy
    · exact mul_nonneg (by linarith [hπ x])
        (Finset.sum_nonneg fun w _ => mul_nonneg (walkProb_nonneg hPnn x _) (Nat.cast_nonneg _))
    · have hinner :
          ∑ p ∈ F.paths x y, F.weight x y p * ((pathEdges x p).count (u, v) : ℝ) =
          (π x * π y / (P ^ m) x y) *
            ∑ w ∈ W x y, walkProb P x (List.ofFn w) *
              ((pathEdges x (loopErase x (List.ofFn w))).count (u, v) : ℝ) := by
        have hre : ∀ p ∈ F.paths x y,
            F.weight x y p * ((pathEdges x p).count (u, v) : ℝ) =
            (π x * π y / (P ^ m) x y) *
              ∑ w ∈ (W x y).filter (fun w => loopErase x (List.ofFn w) = p),
                walkProb P x (List.ofFn w) *
                  ((pathEdges x (loopErase x (List.ofFn w))).count (u, v) : ℝ) := by
          intro p _
          dsimp only [F]
          rw [mul_assoc, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun w hw => ?_
          rw [(Finset.mem_filter.mp hw).2]
        rw [Finset.sum_congr rfl hre, ← Finset.mul_sum]
        congr 1
        exact Finset.sum_fiberwise_of_maps_to (fun _ hw => Finset.mem_image_of_mem _ hw) _
      rw [hinner]
      have hsub_sum :
          ∑ w ∈ W x y, walkProb P x (List.ofFn w) *
            ((pathEdges x (loopErase x (List.ofFn w))).count (u, v) : ℝ) ≤
          ∑ w ∈ W x y, walkProb P x (List.ofFn w) *
            ((pathEdges x (List.ofFn w)).count (u, v) : ℝ) := by
        refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (walkProb_nonneg hPnn x _)
        exact_mod_cast (pathEdges_loopErase_sublist x (List.ofFn w)).count_le (u, v)
      have hcoeff_nn : 0 ≤ π x * π y / (P ^ m) x y :=
        div_nonneg (mul_nonneg (hπ x).le (hπ y).le) (hPm_pos x y).le
      have hsum_nn : 0 ≤ ∑ w ∈ W x y,
          walkProb P x (List.ofFn w) * ((pathEdges x (List.ofFn w)).count (u, v) : ℝ) :=
        Finset.sum_nonneg fun w _ => mul_nonneg (walkProb_nonneg hPnn x _) (Nat.cast_nonneg _)
      calc (π x * π y / (P ^ m) x y) *
              ∑ w ∈ W x y, walkProb P x (List.ofFn w) *
                ((pathEdges x (loopErase x (List.ofFn w))).count (u, v) : ℝ)
          ≤ (π x * π y / (P ^ m) x y) *
              ∑ w ∈ W x y, walkProb P x (List.ofFn w) *
                ((pathEdges x (List.ofFn w)).count (u, v) : ℝ) :=
            mul_le_mul_of_nonneg_left hsub_sum hcoeff_nn
        _ ≤ (8 * π x) *
              ∑ w ∈ W x y, walkProb P x (List.ofFn w) *
                ((pathEdges x (List.ofFn w)).count (u, v) : ℝ) :=
            mul_le_mul_of_nonneg_right (hratio x y) hsum_nn
  have hsum_y : ∀ x : S,
      ∑ y : S, ∑ w ∈ W x y,
        walkProb P x (List.ofFn w) * ((pathEdges x (List.ofFn w)).count (u, v) : ℝ) ≤
      ∑ w : Fin m → S,
        walkProb P x (List.ofFn w) * ((pathEdges x (List.ofFn w)).count (u, v) : ℝ) := by
    intro x
    have hdisj :
        ∑ y : S, ∑ w ∈ W x y,
          walkProb P x (List.ofFn w) * ((pathEdges x (List.ofFn w)).count (u, v) : ℝ) =
        ∑ w ∈ (Finset.univ : Finset (Fin m → S)).filter (fun w => 0 < walkProb P x (List.ofFn w)),
          walkProb P x (List.ofFn w) * ((pathEdges x (List.ofFn w)).count (u, v) : ℝ) := by
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (Fin m → S)).filter (fun w => 0 < walkProb P x (List.ofFn w)))
        (t := (Finset.univ : Finset S))
        (g := fun w : Fin m → S => pathEnd x (List.ofFn w))
        (fun _ _ => Finset.mem_univ _)
        (fun w => walkProb P x (List.ofFn w) * ((pathEdges x (List.ofFn w)).count (u, v) : ℝ))
      rw [← hfib]
      refine Finset.sum_congr rfl fun y _ => ?_
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext w
      simp [W, and_comm]
    rw [hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun w _ _ => mul_nonneg (walkProb_nonneg hPnn x _) (Nat.cast_nonneg _)
  calc F.load u v
      ≤ ∑ x : S, ∑ y : S, 8 * π x * ∑ w ∈ W x y,
          walkProb P x (List.ofFn w) * ((pathEdges x (List.ofFn w)).count (u, v) : ℝ) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hxy_le x y
    _ = 8 * ∑ x : S, π x * ∑ y : S, ∑ w ∈ W x y,
          walkProb P x (List.ofFn w) * ((pathEdges x (List.ofFn w)).count (u, v) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.mul_sum, mul_assoc]
    _ ≤ 8 * ∑ x : S, π x * ∑ w : Fin m → S,
          walkProb P x (List.ofFn w) * ((pathEdges x (List.ofFn w)).count (u, v) : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hsum_y x) (hπ x).le
    _ = 8 * ((m : ℝ) * (π u * P u v)) := by
        rw [sum_pi_walkProb_count hP hstat m u v]
    _ = 16 * (τ : ℝ) * (π u * P u v) := by
        simp only [m, Nat.cast_mul, Nat.cast_ofNat]
        ring

end SinclairTheorem8

end MathlibExt.Probability.Flows
