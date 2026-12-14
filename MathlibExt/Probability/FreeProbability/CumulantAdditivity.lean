/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FreeProbability.FreeCumulants
public import MathlibExt.Probability.FreeProbability.Freeness

import MathlibExt.Combinatorics.Finpartition.Comap
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.SuccPred
import Mathlib.Tactic.FinCases

/-!
# Additivity of free cumulants for free random variables

In a noncommutative probability space `(A, φ)` with `φ 1 = 1`, the multivariate free cumulants
`mvCumulant φ (x₁, …, xₙ)` are defined recursively from the noncrossing moment-cumulant formula
`φ(x₁ ⋯ xₙ) = ∑_{π ∈ NC(n)} ∏_{V ∈ π} κ_{|V|}(x|_V)`. This file proves:

1. **Multilinearity** (`mvCumulant_update_add`, `mvCumulant_update_smul`, `mvCumulant_const_add`).
2. **Vanishing with scalars & centering invariance** (`mvCumulant_eq_zero_of_one`,
   `mvCumulant_center`).
3. **Interval blocks in noncrossing partitions** (`exists_interval_block`).
4. **One-step adjacent product formula** (`mvCumulant_mergeTuple`): expressing the cumulant of
   `(x₀, …, x_r · x_{r+1}, …, x_m)` as the sum over all `π ∈ NC(m + 1)` whose adjacent merge at
   `(r, r + 1)` is the indiscrete partition `⊤`.
5. **Vanishing of mixed cumulants** (`mvCumulant_eq_zero_of_mixed`, Anderson–Guionnet–Zeitouni
   Theorem 5.3.15).
6. **Additivity of free cumulants** (`freeCumulant_add_of_areFree`, Anderson–Guionnet–Zeitouni
   Lemma 5.3.21): if `a` and `b` are free, then `κₙ(a + b) = κₙ(a) + κₙ(b)` for every `n ≥ 1`.

## References

* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  Studies in Advanced Mathematics 118, Cambridge University Press, 2010 (manuscript §5.3.2:
  Theorem 5.3.15 and Lemma 5.3.21).
-/

@[expose] public section

open Finset NoncrossingPartition

namespace MathlibExt.Probability.FreeProbability

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-! ### Section 1: Tuple restriction, multivariate moments, and multivariate free cumulants -/

/-- Restrict a tuple `x : Fin n → A` to a subset `V ⊆ Fin n` in increasing order. -/
noncomputable def restrictTuple {n : ℕ} (x : Fin n → A) (V : Finset (Fin n)) :
    Fin V.card → A :=
  fun i => x (V.orderEmbOfFin rfl i)

/-- The multivariate moment `φ(x₀ x₁ ⋯ x_{n-1})`. -/
def mvMoment (φ : A →ₗ[ℂ] ℂ) {n : ℕ} (x : Fin n → A) : ℂ :=
  φ (List.ofFn x).prod

/-- **Multivariate free cumulants** defined recursively by inverting the noncrossing
moment-cumulant formula `mvMoment φ x = ∑_{π ∈ NC(n)} ∏_{V ∈ π} mvCumulant φ (restrictTuple x V)`.
-/
noncomputable def mvCumulant (φ : A →ₗ[ℂ] ℂ) : {n : ℕ} → (Fin n → A) → ℂ
  | n, x =>
    mvMoment φ x - ∑ π ∈ (univ : Finset (_root_.NoncrossingPartition n)).erase ⊤,
      ∏ V ∈ π.val.parts,
        if _h : V.card < n then mvCumulant φ (restrictTuple x V) else 0
termination_by n _ => n

private lemma mvCumulant_congr (φ : A →ₗ[ℂ] ℂ) {n m : ℕ} (h : n = m)
    {x : Fin n → A} {y : Fin m → A} (hxy : ∀ i : Fin n, x i = y (Fin.cast h i)) :
    mvCumulant φ x = mvCumulant φ y := by
  subst h
  congr 1
  ext i
  exact hxy i

private lemma orderEmbOfFin_univ_eq_cast (n : ℕ) :
    (Finset.univ : Finset (Fin n)).orderEmbOfFin rfl =
      (Fin.castOrderIso (by simp : (Finset.univ : Finset (Fin n)).card = n)).toOrderEmbedding := by
  have h := Finset.orderEmbOfFin_unique' (s := (Finset.univ : Finset (Fin n))) rfl
    (f := (Fin.castOrderIso (by simp : (Finset.univ : Finset (Fin n)).card = n)).toOrderEmbedding)
    (fun _ => mem_univ _)
  exact h.symm

private lemma restrictTuple_univ_cumulant (φ : A →ₗ[ℂ] ℂ) {n : ℕ} (x : Fin n → A) :
    mvCumulant φ (restrictTuple x (Finset.univ : Finset (Fin n))) = mvCumulant φ x := by
  refine mvCumulant_congr φ (by simp) fun i => ?_
  have h := congrArg (fun e : Fin (Finset.univ : Finset (Fin n)).card ↪o Fin n => e i)
    (orderEmbOfFin_univ_eq_cast n)
  exact congrArg x h

private lemma orderEmbOfFin_map {m n : ℕ} (e : Fin m ↪o Fin n) (W : Finset (Fin m)) :
    ∀ k : Fin (W.map e.toEmbedding).card,
      (W.map e.toEmbedding).orderEmbOfFin rfl k =
        e (W.orderEmbOfFin rfl (Fin.cast (Finset.card_map e.toEmbedding) k)) := by
  let f : Fin (W.map e.toEmbedding).card → Fin n :=
    fun k => e (W.orderEmbOfFin rfl (Fin.cast (Finset.card_map e.toEmbedding) k))
  have hf_mem : ∀ k, f k ∈ W.map e.toEmbedding := fun k => by
    rw [Finset.mem_map]
    exact ⟨W.orderEmbOfFin rfl _, Finset.orderEmbOfFin_mem W rfl _, rfl⟩
  have hf_mono : StrictMono f := fun a b hab =>
    e.strictMono ((W.orderEmbOfFin rfl).strictMono
      (show (Fin.cast (Finset.card_map e.toEmbedding) a : ℕ) <
        (Fin.cast (Finset.card_map e.toEmbedding) b : ℕ) from hab))
  have heq := Finset.orderEmbOfFin_unique (s := W.map e.toEmbedding) rfl hf_mem hf_mono
  intro k
  exact (congr_fun heq k).symm

private lemma mvCumulant_restrictTuple_map (φ : A →ₗ[ℂ] ℂ) {m n : ℕ} (e : Fin m ↪o Fin n)
    (x : Fin n → A) (W : Finset (Fin m)) :
    mvCumulant φ (restrictTuple x (W.map e.toEmbedding)) =
      mvCumulant φ (restrictTuple (x ∘ e) W) := by
  refine mvCumulant_congr φ (Finset.card_map e.toEmbedding) fun k => ?_
  simp only [restrictTuple, Function.comp_apply]
  rw [orderEmbOfFin_map e W k]

private lemma mvMoment_eq_sum_mvCumulant (φ : A →ₗ[ℂ] ℂ) {n : ℕ} (hn : 0 < n) (x : Fin n → A) :
    mvMoment φ x =
      ∑ π : _root_.NoncrossingPartition n,
        ∏ V ∈ π.val.parts, mvCumulant φ (restrictTuple x V) := by
  rw [← add_sum_erase _ _ (mem_univ (⊤ : _root_.NoncrossingPartition n))]
  have htop : ∏ V ∈ (⊤ : _root_.NoncrossingPartition n).val.parts,
      mvCumulant φ (restrictTuple x V) = mvCumulant φ x := by
    change ∏ V ∈ (indiscrete n).val.parts, mvCumulant φ (restrictTuple x V) = _
    rw [indiscrete_parts_pos hn, prod_singleton, restrictTuple_univ_cumulant]
  have hrest : ∑ π ∈ (univ : Finset (_root_.NoncrossingPartition n)).erase ⊤,
      ∏ V ∈ π.val.parts, mvCumulant φ (restrictTuple x V) =
      ∑ π ∈ (univ : Finset (_root_.NoncrossingPartition n)).erase ⊤,
      ∏ V ∈ π.val.parts, if h : V.card < n then mvCumulant φ (restrictTuple x V) else 0 := by
    refine sum_congr rfl fun π hπ => prod_congr rfl fun V hV => ?_
    rw [dite_eq_left (card_lt_of_mem_parts_of_ne_top (ne_of_mem_erase hπ) hV)]
  rw [htop, hrest, mvCumulant]
  ring

private lemma mvCumulant_one (φ : A →ₗ[ℂ] ℂ) (x : Fin 1 → A) :
    mvCumulant φ x = φ (x 0) := by
  rw [mvCumulant]
  have hempty : (univ : Finset (_root_.NoncrossingPartition 1)).erase ⊤ = ∅ := by
    rw [erase_eq_empty_iff]
    right
    ext P
    simp only [mem_univ, mem_singleton, true_iff]
    exact Subsingleton.elim P ⊤
  rw [hempty, sum_empty, sub_zero, mvMoment]
  simp [List.ofFn_succ]

private lemma mvCumulant_singleton (φ : A →ₗ[ℂ] ℂ) {n : ℕ} (x : Fin n → A) (a : Fin n) :
    mvCumulant φ (restrictTuple x {a}) = φ (x a) := by
  have hcard : ({a} : Finset (Fin n)).card = 1 := card_singleton a
  have hmem : ({a} : Finset (Fin n)).orderEmbOfFin rfl ⟨0, by rw [hcard]; exact zero_lt_one⟩ = a :=
    mem_singleton.mp (Finset.orderEmbOfFin_mem {a} rfl _)
  have hcongr := mvCumulant_congr φ hcard (x := restrictTuple x {a}) (y := fun _ : Fin 1 => x a)
    (fun i => by
      have hi0 : i = ⟨0, by rw [hcard]; exact zero_lt_one⟩ := by
        ext; have := i.isLt; omega
      subst hi0
      simp [restrictTuple, hmem])
  rw [hcongr, mvCumulant_one]

private lemma mvCumulant_const (φ : A →ₗ[ℂ] ℂ) (a : A) :
    ∀ n : ℕ, mvCumulant φ (fun _ : Fin n => a) = freeCumulant (fun k => φ (a ^ k)) n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [mvCumulant, freeCumulant]
    have hmom : mvMoment φ (fun _ : Fin n => a) = φ (a ^ n) := by
      simp [mvMoment, List.ofFn_const, List.prod_replicate]
    rw [hmom]
    congr 1
    refine sum_congr rfl fun π hπ => prod_congr rfl fun V hV => ?_
    have hlt := card_lt_of_mem_parts_of_ne_top (ne_of_mem_erase hπ) hV
    rw [dite_eq_left hlt, dite_eq_left hlt]
    exact ih V.card hlt

/-! ### Section 2: Multilinearity of multivariate free cumulants -/

omit [Algebra ℂ A] in
private lemma prod_list_ofFn_update_add {n : ℕ} (x : Fin n → A) (i : Fin n) (u v : A) :
    (List.ofFn (Function.update x i (u + v))).prod =
      (List.ofFn (Function.update x i u)).prod + (List.ofFn (Function.update x i v)).prod := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      List.prod_cons]
    refine Fin.cases ?_ ?_ i
    · simp only [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _)]
      rw [add_mul]
    · intro j
      have h0 : (0 : Fin (n + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      simp only [Function.update_of_ne h0]
      have htail : ∀ w : A,
          (fun k : Fin n => Function.update x j.succ w k.succ) =
            Function.update (fun k : Fin n => x k.succ) j w := fun w => by
        ext k
        by_cases hkj : k = j
        · subst hkj; simp
        · have hne : k.succ ≠ j.succ := fun h => hkj (Fin.succ_injective _ h)
          simp [hkj, hne]
      rw [htail (u + v), htail u, htail v, ih (fun k => x k.succ) j, mul_add]

private lemma prod_list_ofFn_update_smul {n : ℕ} (x : Fin n → A) (i : Fin n) (c : ℂ) (u : A) :
    (List.ofFn (Function.update x i (c • u))).prod =
      c • (List.ofFn (Function.update x i u)).prod := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    refine Fin.cases ?_ ?_ i
    · simp only [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _)]
      rw [smul_mul_assoc]
    · intro j
      have h0 : (0 : Fin (n + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      simp only [Function.update_of_ne h0]
      have htail : ∀ w : A,
          (fun k : Fin n => Function.update x j.succ w k.succ) =
            Function.update (fun k : Fin n => x k.succ) j w := fun w => by
        ext k
        by_cases hkj : k = j
        · subst hkj; simp
        · have hne : k.succ ≠ j.succ := fun h => hkj (Fin.succ_injective _ h)
          simp [hkj, hne]
      rw [htail (c • u), htail u, ih (fun k => x k.succ) j, mul_smul_comm]

omit [Ring A] [Algebra ℂ A] in
private lemma restrictTuple_update_of_notMem {n : ℕ} (x : Fin n → A) (i : Fin n) (v : A)
    {V : Finset (Fin n)} (hi : i ∉ V) :
    restrictTuple (Function.update x i v) V = restrictTuple x V := by
  ext k
  have hne : V.orderEmbOfFin rfl k ≠ i := fun h => hi (h ▸ Finset.orderEmbOfFin_mem V rfl k)
  simp [restrictTuple, Function.update_of_ne hne]

omit [Ring A] [Algebra ℂ A] in
private lemma exists_restrictTuple_update_of_mem {n : ℕ} (x : Fin n → A) (i : Fin n)
    {V : Finset (Fin n)} (hi : i ∈ V) :
    ∃ j : Fin V.card, ∀ v : A,
      restrictTuple (Function.update x i v) V = Function.update (restrictTuple x V) j v := by
  have hrange : i ∈ Set.range (V.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hi
  obtain ⟨j, hj⟩ := hrange
  refine ⟨j, fun v => ?_⟩
  ext k
  by_cases hkj : k = j
  · subst hkj
    simp [restrictTuple, hj]
  · have hne : V.orderEmbOfFin rfl k ≠ i := fun h =>
      hkj ((V.orderEmbOfFin rfl).injective (h.trans hj.symm))
    simp [restrictTuple, Function.update_of_ne hne, Function.update_of_ne hkj]

private lemma mvCumulant_update_add (φ : A →ₗ[ℂ] ℂ) :
    ∀ {n : ℕ} (x : Fin n → A) (i : Fin n) (u v : A),
      mvCumulant φ (Function.update x i (u + v)) =
        mvCumulant φ (Function.update x i u) + mvCumulant φ (Function.update x i v) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x i u v
    rw [mvCumulant, mvCumulant, mvCumulant]
    have hmom : mvMoment φ (Function.update x i (u + v)) =
        mvMoment φ (Function.update x i u) + mvMoment φ (Function.update x i v) := by
      simp only [mvMoment, prod_list_ofFn_update_add, map_add]
    rw [hmom]
    have hsum :
        (∑ π ∈ (univ : Finset (_root_.NoncrossingPartition n)).erase ⊤,
          ∏ V ∈ π.val.parts,
            if _h : V.card < n then mvCumulant φ (restrictTuple (Function.update x i (u + v)) V)
            else 0) =
        (∑ π ∈ (univ : Finset (_root_.NoncrossingPartition n)).erase ⊤,
          ∏ V ∈ π.val.parts,
            if _h : V.card < n then mvCumulant φ (restrictTuple (Function.update x i u) V)
            else 0) +
        (∑ π ∈ (univ : Finset (_root_.NoncrossingPartition n)).erase ⊤,
          ∏ V ∈ π.val.parts,
            if _h : V.card < n then mvCumulant φ (restrictTuple (Function.update x i v) V)
            else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun π hπ => ?_
      let W : Finset (Fin n) := π.block i
      have hW_mem : W ∈ π.val.parts := block_mem_parts π i
      have hW_lt : W.card < n := card_lt_of_mem_parts_of_ne_top (ne_of_mem_erase hπ) hW_mem
      have hi_mem : i ∈ W := mem_block_self π i
      obtain ⟨j, hj⟩ := exists_restrictTuple_update_of_mem x i hi_mem
      have hother : ∀ w : A,
          ∏ V ∈ π.val.parts.erase W,
            (if _h : V.card < n then mvCumulant φ (restrictTuple (Function.update x i w) V)
              else 0) =
          ∏ V ∈ π.val.parts.erase W,
            (if _h : V.card < n then mvCumulant φ (restrictTuple x V) else 0) := fun w => by
        refine Finset.prod_congr rfl fun V hV => ?_
        have hVne : V ≠ W := (mem_erase.mp hV).1
        have hVparts : V ∈ π.val.parts := (mem_erase.mp hV).2
        have hi_not : i ∉ V := fun hiV =>
          hVne (by rw [← π.val.part_eq_of_mem hVparts hiV]; rfl)
        rw [restrictTuple_update_of_notMem x i w hi_not]
      rw [← Finset.mul_prod_erase _ _ hW_mem, ← Finset.mul_prod_erase _ _ hW_mem,
        ← Finset.mul_prod_erase _ _ hW_mem, hother (u + v), hother u, hother v,
        dite_eq_left hW_lt, dite_eq_left hW_lt, dite_eq_left hW_lt,
        hj (u + v), hj u, hj v, ih W.card hW_lt (restrictTuple x W) j u v, add_mul]
    rw [hsum]
    ring

private lemma mvCumulant_update_smul (φ : A →ₗ[ℂ] ℂ) :
    ∀ {n : ℕ} (x : Fin n → A) (i : Fin n) (c : ℂ) (u : A),
      mvCumulant φ (Function.update x i (c • u)) =
        c * mvCumulant φ (Function.update x i u) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x i c u
    rw [mvCumulant, mvCumulant]
    have hmom : mvMoment φ (Function.update x i (c • u)) =
        c * mvMoment φ (Function.update x i u) := by
      simp only [mvMoment, prod_list_ofFn_update_smul, map_smul, smul_eq_mul]
    rw [hmom]
    have hsum :
        (∑ π ∈ (univ : Finset (_root_.NoncrossingPartition n)).erase ⊤,
          ∏ V ∈ π.val.parts,
            if _h : V.card < n then mvCumulant φ (restrictTuple (Function.update x i (c • u)) V)
            else 0) =
        c * (∑ π ∈ (univ : Finset (_root_.NoncrossingPartition n)).erase ⊤,
          ∏ V ∈ π.val.parts,
            if _h : V.card < n then mvCumulant φ (restrictTuple (Function.update x i u) V)
            else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun π hπ => ?_
      let W : Finset (Fin n) := π.block i
      have hW_mem : W ∈ π.val.parts := block_mem_parts π i
      have hW_lt : W.card < n := card_lt_of_mem_parts_of_ne_top (ne_of_mem_erase hπ) hW_mem
      have hi_mem : i ∈ W := mem_block_self π i
      obtain ⟨j, hj⟩ := exists_restrictTuple_update_of_mem x i hi_mem
      have hother : ∀ w : A,
          ∏ V ∈ π.val.parts.erase W,
            (if _h : V.card < n then mvCumulant φ (restrictTuple (Function.update x i w) V)
              else 0) =
          ∏ V ∈ π.val.parts.erase W,
            (if _h : V.card < n then mvCumulant φ (restrictTuple x V) else 0) := fun w => by
        refine Finset.prod_congr rfl fun V hV => ?_
        have hVne : V ≠ W := (mem_erase.mp hV).1
        have hVparts : V ∈ π.val.parts := (mem_erase.mp hV).2
        have hi_not : i ∉ V := fun hiV =>
          hVne (by rw [← π.val.part_eq_of_mem hVparts hiV]; rfl)
        rw [restrictTuple_update_of_notMem x i w hi_not]
      rw [← Finset.mul_prod_erase _ _ hW_mem, ← Finset.mul_prod_erase _ _ hW_mem,
        hother (c • u), hother u, dite_eq_left hW_lt, dite_eq_left hW_lt,
        hj (c • u), hj u, ih W.card hW_lt (restrictTuple x W) j c u, mul_assoc]
    rw [hsum]
    ring

private lemma mvCumulant_add_expand (φ : A →ₗ[ℂ] ℂ) {n : ℕ} (y z : Fin n → A) :
    mvCumulant φ (fun i => y i + z i) =
      ∑ ε : Fin n → Fin 2, mvCumulant φ (fun i => if ε i = 0 then y i else z i) := by
  suffices h : ∀ (k : ℕ) (_hk : k ≤ n) (y : Fin n → A),
      mvCumulant φ (fun i : Fin n => if (i : ℕ) < k then y i + z i else y i) =
        ∑ ε ∈ (Finset.univ : Finset (Fin n → Fin 2)).filter
            (fun ε => ∀ i : Fin n, k ≤ (i : ℕ) → ε i = 0),
          mvCumulant φ (fun i => if ε i = 0 then y i else z i) by
    have hfull := h n le_rfl y
    have hlhs : (fun i : Fin n => if (i : ℕ) < n then y i + z i else y i) =
        fun i => y i + z i := by
      ext i; simp [i.isLt]
    have hfilt : (Finset.univ : Finset (Fin n → Fin 2)).filter
        (fun ε => ∀ i : Fin n, n ≤ (i : ℕ) → ε i = 0) = Finset.univ := by
      ext ε
      simp only [mem_filter, mem_univ, true_and, iff_true]
      intro i hi
      exact absurd hi (not_le_of_gt i.isLt)
    rw [hlhs, hfilt] at hfull
    exact hfull
  intro k
  induction k with
  | zero =>
    intro _ y
    have hfilt : (Finset.univ : Finset (Fin n → Fin 2)).filter
        (fun ε => ∀ i : Fin n, 0 ≤ (i : ℕ) → ε i = 0) = {fun _ => 0} := by
      ext ε
      simp only [mem_filter, mem_univ, true_and, mem_singleton, funext_iff]
      constructor
      · intro h i; exact h i (Nat.zero_le _)
      · intro h i _; exact h i
    rw [hfilt, sum_singleton]
    simp
  | succ k ih =>
    intro hk y
    have hk_lt : k < n := Nat.lt_of_succ_le hk
    let j : Fin n := ⟨k, hk_lt⟩
    let base : Fin n → A := fun i => if (i : ℕ) < k then y i + z i else y i
    have hstep_eq : (fun i : Fin n => if (i : ℕ) < k + 1 then y i + z i else y i) =
        Function.update base j (y j + z j) := by
      ext i
      by_cases hij : i = j
      · subst hij; simp [j]
      · have hne : (i : ℕ) ≠ k := fun h => hij (Fin.ext h)
        have hiff : (i : ℕ) < k + 1 ↔ (i : ℕ) < k := by omega
        simp [Function.update_of_ne hij, base, hiff]
    have hbase_y : Function.update base j (y j) = base := by
      ext i
      by_cases hij : i = j
      · subst hij; simp [base, j]
      · simp [Function.update_of_ne hij]
    rw [hstep_eq, mvCumulant_update_add, hbase_y]
    let S := (Finset.univ : Finset (Fin n → Fin 2)).filter
      (fun ε => ∀ i : Fin n, k + 1 ≤ (i : ℕ) → ε i = 0)
    let S0 := S.filter (fun ε => ε j = 0)
    let S1 := S.filter (fun ε => ε j ≠ 0)
    have hS0 : S0 = (Finset.univ : Finset (Fin n → Fin 2)).filter
        (fun ε => ∀ i : Fin n, k ≤ (i : ℕ) → ε i = 0) := by
      ext ε
      simp only [S0, S, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩ i hi
        by_cases hik : (i : ℕ) = k
        · have hij : i = j := Fin.ext hik
          rwa [hij]
        · exact h1 i (by omega)
      · intro h
        exact ⟨fun i hi => h i (by omega), h j (by simp [j])⟩
    rw [← Finset.sum_filter_add_sum_filter_not S (fun ε => ε j = 0)]
    change mvCumulant φ base + mvCumulant φ (Function.update base j (z j)) =
      (∑ ε ∈ S0, mvCumulant φ (fun i => if ε i = 0 then y i else z i)) +
      (∑ ε ∈ S1, mvCumulant φ (fun i => if ε i = 0 then y i else z i))
    rw [hS0, ih (Nat.le_of_succ_le hk) y]
    congr 1
    let y' : Fin n → A := Function.update y j (z j)
    have hbase_z : Function.update base j (z j) =
        fun i : Fin n => if (i : ℕ) < k then y' i + z i else y' i := by
      ext i
      by_cases hij : i = j
      · subst hij; simp [y', j]
      · simp [Function.update_of_ne hij, base, y']
    rw [hbase_z, ih (Nat.le_of_succ_le hk) y', ← hS0]
    refine Finset.sum_bij (fun ε _ => Function.update ε j 1) ?_ ?_ ?_ ?_
    · intro ε hε
      have hεS : ε ∈ S := (mem_filter.mp hε).1
      rw [mem_filter]
      refine ⟨mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩, by simp⟩
      have hij : i ≠ j := fun h => by subst h; simp [j] at hi
      rw [Function.update_of_ne hij]
      exact (mem_filter.mp hεS).2 i hi
    · intro ε₁ hε₁ ε₂ hε₂ heq
      funext i
      by_cases hij : i = j
      · subst hij
        rw [(mem_filter.mp hε₁).2, (mem_filter.mp hε₂).2]
      · have := congr_fun heq i
        simpa [Function.update_of_ne hij] using this
    · intro ε hε
      have hεS : ε ∈ S := (mem_filter.mp hε).1
      have hεj : ε j ≠ 0 := (mem_filter.mp hε).2
      refine ⟨Function.update ε j 0, ?_, ?_⟩
      · rw [mem_filter]
        refine ⟨mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩, by simp⟩
        have hij : i ≠ j := fun h => by subst h; simp [j] at hi
        rw [Function.update_of_ne hij]
        exact (mem_filter.mp hεS).2 i hi
      · funext i
        by_cases hij : i = j
        · subst hij
          simp only [Function.update_self]
          have hlt := (ε j).isLt
          have h0 : (ε j : ℕ) ≠ 0 := fun h => hεj (Fin.ext h)
          exact Fin.ext (show (1 : ℕ) = (ε j : ℕ) by omega)
        · simp [Function.update_of_ne hij]
    · intro ε hε
      congr 1
      ext i
      by_cases hij : i = j
      · subst hij
        simp [y', (mem_filter.mp hε).2]
      · simp [y', Function.update_of_ne hij]

/-! ### Section 3: Vanishing when an entry is `1` and centering invariance -/

private lemma comap_part_eq_iff {m n : ℕ} (f : Fin m → Fin n) (P : SetPartition n) (u v : Fin m) :
    (P.comap f).part u = (P.comap f).part v ↔ P.part (f u) = P.part (f v) := by
  have hu_mem : u ∈ (P.comap f).part u := mem_part_self (P.comap f) u
  have hparts_u : (P.comap f).part u ∈ (P.comap f).parts := part_mem_parts (P.comap f) u
  obtain ⟨-, B, hB, hBu⟩ := Finpartition.mem_comap_parts.mp hparts_u
  have hfuB : f u ∈ B := by
    have : u ∈ univ.filter (fun t => f t ∈ B) := hBu.symm ▸ hu_mem
    exact (mem_filter.mp this).2
  have hBeq : B = P.part (f u) := (P.part_eq_of_mem hB hfuB).symm
  constructor
  · intro huv
    have hv_mem : v ∈ (P.comap f).part u := huv ▸ mem_part_self (P.comap f) v
    have hfvB : f v ∈ B := by
      have : v ∈ univ.filter (fun t => f t ∈ B) := hBu.symm ▸ hv_mem
      exact (mem_filter.mp this).2
    rw [hBeq] at hfvB
    exact (P.part_eq_of_mem (part_mem_parts P (f u)) hfvB).symm
  · intro hfuv
    have hv_in : v ∈ (P.comap f).part u := by
      rw [← hBu, mem_filter]
      exact ⟨mem_univ v, by rw [hBeq, hfuv]; exact mem_part_self P (f v)⟩
    exact (Finpartition.part_eq_of_mem _ hparts_u hv_in).symm

/-- Pull back a noncrossing partition along a strictly monotone map `f : Fin m → Fin n`. -/
private def comapNC {m n : ℕ} (f : Fin m → Fin n) (hf : StrictMono f)
    (π : _root_.NoncrossingPartition n) : _root_.NoncrossingPartition m :=
  ⟨π.val.comap f, by
    intro ⟨a, b, c, d, hab, hbc, hcd, hac, hbd, hne⟩
    exact π.property ⟨f a, f b, f c, f d, hf hab, hf hbc, hf hcd,
      (comap_part_eq_iff f π.val a c).mp hac, (comap_part_eq_iff f π.val b d).mp hbd,
      fun h => hne ((comap_part_eq_iff f π.val a b).mpr h)⟩⟩

private lemma comapNC_block_eq_iff {m n : ℕ} (f : Fin m → Fin n) (hf : StrictMono f)
    (π : _root_.NoncrossingPartition n) (u v : Fin m) :
    (comapNC f hf π).block u = (comapNC f hf π).block v ↔ π.block (f u) = π.block (f v) :=
  comap_part_eq_iff f π.val u v

private lemma ofSetoid_part_eq_iff {α : Type*} [Fintype α] [DecidableEq α]
    (s : Setoid α) [DecidableRel s.r] (x y : α) :
    (Finpartition.ofSetoid s).part x = (Finpartition.ofSetoid s).part y ↔ s.r x y := by
  constructor
  · intro h
    have hy : y ∈ (Finpartition.ofSetoid s).part x :=
      h ▸ (Finpartition.mem_part_self _).mpr (mem_univ y)
    exact (Finpartition.mem_part_ofSetoid_iff_rel (s := s)).mp hy
  · intro h
    have hy : y ∈ (Finpartition.ofSetoid s).part x :=
      (Finpartition.mem_part_ofSetoid_iff_rel (s := s)).mpr h
    exact (Finpartition.part_eq_of_mem _ ((Finpartition.part_mem _).mpr (mem_univ x)) hy).symm

/-- Insert a singleton block `{i₀}` into a noncrossing partition `σ ∈ NC(m)`. -/
private def insertSingletonRel {m : ℕ} (i₀ : Fin (m + 1)) (σ : _root_.NoncrossingPartition m) :
    Setoid (Fin (m + 1)) where
  r x y := (x = i₀ ∧ y = i₀) ∨
    ∃ (u v : Fin m), Fin.succAbove i₀ u = x ∧ Fin.succAbove i₀ v = y ∧ σ.block u = σ.block v
  iseqv :=
    { refl := fun x => by
        by_cases hx : x = i₀
        · exact Or.inl ⟨hx, hx⟩
        · obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hx
          exact Or.inr ⟨u, u, rfl, rfl, rfl⟩
      symm := fun h => by
        rcases h with ⟨h1, h2⟩ | ⟨u, v, hu, hv, hb⟩
        · exact Or.inl ⟨h2, h1⟩
        · exact Or.inr ⟨v, u, hv, hu, hb.symm⟩
      trans := fun hxy hyz => by
        rcases hxy with ⟨hx0, hy0⟩ | ⟨u, v, hu, hv, hb1⟩
        · rcases hyz with ⟨_, hz0⟩ | ⟨u', _, hu', _, _⟩
          · exact Or.inl ⟨hx0, hz0⟩
          · exact absurd (hu'.trans hy0) (Fin.succAbove_ne i₀ u')
        · rcases hyz with ⟨hy0, _⟩ | ⟨v', w, hv', hw, hb2⟩
          · exact absurd (hv.trans hy0) (Fin.succAbove_ne i₀ v)
          · have hvv' : v = v' := Fin.succAbove_right_injective (hv.trans hv'.symm)
            subst hvv'
            exact Or.inr ⟨u, w, hu, hw, hb1.trans hb2⟩ }

private instance {m : ℕ} (i₀ : Fin (m + 1)) (σ : _root_.NoncrossingPartition m) :
    DecidableRel (insertSingletonRel i₀ σ).r :=
  fun x y => show Decidable ((x = i₀ ∧ y = i₀) ∨
    ∃ (u v : Fin m), Fin.succAbove i₀ u = x ∧ Fin.succAbove i₀ v = y ∧ σ.block u = σ.block v) from
    inferInstance

private def insertSingletonNC {m : ℕ} (i₀ : Fin (m + 1)) (σ : _root_.NoncrossingPartition m) :
    _root_.NoncrossingPartition (m + 1) :=
  ⟨Finpartition.ofSetoid (insertSingletonRel i₀ σ), by
    intro ⟨a, b, c, d, hab, hbc, hcd, hac, hbd, hne⟩
    have hrac := (ofSetoid_part_eq_iff (insertSingletonRel i₀ σ) a c).mp hac
    have hrbd := (ofSetoid_part_eq_iff (insertSingletonRel i₀ σ) b d).mp hbd
    rcases hrac with ⟨ha0, hc0⟩ | ⟨a', c', ha', hc', hbac⟩
    · have : a = c := ha0.trans hc0.symm
      exact absurd (this ▸ lt_trans hab hbc) (lt_irrefl _)
    · rcases hrbd with ⟨hb0, hd0⟩ | ⟨b', d', hb', hd', hbbd⟩
      · have : b = d := hb0.trans hd0.symm
        exact absurd (this ▸ lt_trans hbc hcd) (lt_irrefl _)
      · have hsm := Fin.strictMono_succAbove i₀
        have hab' : a' < b' := hsm.lt_iff_lt.mp (by rw [ha', hb']; exact hab)
        have hbc' : b' < c' := hsm.lt_iff_lt.mp (by rw [hb', hc']; exact hbc)
        have hcd' : c' < d' := hsm.lt_iff_lt.mp (by rw [hc', hd']; exact hcd)
        have hne' : σ.block a' ≠ σ.block b' := fun he =>
          hne ((ofSetoid_part_eq_iff (insertSingletonRel i₀ σ) a b).mpr
            (Or.inr ⟨a', b', ha', hb', he⟩))
        exact σ.property ⟨a', b', c', d', hab', hbc', hcd', hbac, hbbd, hne'⟩⟩

private lemma insertSingletonNC_block_self {m : ℕ} (i₀ : Fin (m + 1))
    (σ : _root_.NoncrossingPartition m) :
    (insertSingletonNC i₀ σ).block i₀ = {i₀} := by
  ext y
  change y ∈ (Finpartition.ofSetoid (insertSingletonRel i₀ σ)).part i₀ ↔ y ∈ ({i₀} : Finset _)
  rw [Finpartition.mem_part_ofSetoid_iff_rel, mem_singleton]
  change ((i₀ = i₀ ∧ y = i₀) ∨
    ∃ u v : Fin m, Fin.succAbove i₀ u = i₀ ∧ Fin.succAbove i₀ v = y ∧ σ.block u = σ.block v) ↔
    y = i₀
  constructor
  · rintro (⟨_, hy⟩ | ⟨u, _, hu, _, _⟩)
    · exact hy
    · exact absurd hu (Fin.succAbove_ne i₀ u)
  · rintro rfl
    exact Or.inl ⟨rfl, rfl⟩

private lemma insertSingletonNC_block_succAbove {m : ℕ} (i₀ : Fin (m + 1))
    (σ : _root_.NoncrossingPartition m) (u : Fin m) :
    (insertSingletonNC i₀ σ).block (Fin.succAbove i₀ u) =
      (σ.block u).map (Fin.succAboveEmb i₀) := by
  ext y
  change y ∈ (Finpartition.ofSetoid (insertSingletonRel i₀ σ)).part (Fin.succAbove i₀ u) ↔ _
  rw [Finpartition.mem_part_ofSetoid_iff_rel, mem_map]
  change ((Fin.succAbove i₀ u = i₀ ∧ y = i₀) ∨
    ∃ u' v : Fin m, Fin.succAbove i₀ u' = Fin.succAbove i₀ u ∧ Fin.succAbove i₀ v = y ∧
      σ.block u' = σ.block v) ↔ _
  constructor
  · rintro (⟨h1, _⟩ | ⟨u', v, hu', hv, hb⟩)
    · exact absurd h1 (Fin.succAbove_ne i₀ u)
    · have huu' : u' = u := Fin.succAbove_right_injective hu'
      subst huu'
      refine ⟨v, ?_, hv⟩
      rw [hb]
      exact mem_block_self σ v
  · rintro ⟨v, hv, rfl⟩
    refine Or.inr ⟨u, v, rfl, rfl, ?_⟩
    exact (σ.val.part_eq_of_mem (block_mem_parts σ u) hv).symm

private lemma insertSingletonNC_parts {m : ℕ} (i₀ : Fin (m + 1))
    (σ : _root_.NoncrossingPartition m) :
    (insertSingletonNC i₀ σ).val.parts =
      insert ({i₀} : Finset (Fin (m + 1)))
        (σ.val.parts.map (Finset.mapEmbedding (Fin.succAboveEmb i₀)).toEmbedding) := by
  ext V
  simp only [mem_insert, mem_map, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]
  constructor
  · intro hV
    obtain ⟨x, hx⟩ := (insertSingletonNC i₀ σ).val.nonempty_of_mem_parts hV
    have hVeq : V = (insertSingletonNC i₀ σ).block x :=
      ((insertSingletonNC i₀ σ).val.part_eq_of_mem hV hx).symm
    by_cases hx0 : x = i₀
    · left; rw [hVeq, hx0, insertSingletonNC_block_self]
    · right
      obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hx0
      exact ⟨σ.block u, block_mem_parts σ u, by rw [hVeq, insertSingletonNC_block_succAbove]⟩
  · rintro (rfl | ⟨W, hW, rfl⟩)
    · rw [← insertSingletonNC_block_self i₀ σ]
      exact block_mem_parts _ i₀
    · obtain ⟨u, hu⟩ := σ.val.nonempty_of_mem_parts hW
      have hWeq : W = σ.block u := (σ.val.part_eq_of_mem hW hu).symm
      rw [hWeq, ← insertSingletonNC_block_succAbove i₀ σ u]
      exact block_mem_parts _ _

private lemma comapNC_insertSingletonNC {m : ℕ} (i₀ : Fin (m + 1))
    (σ : _root_.NoncrossingPartition m) :
    comapNC (Fin.succAbove i₀) (Fin.strictMono_succAbove i₀) (insertSingletonNC i₀ σ) = σ := by
  ext V
  have hblocks : ∀ u v : Fin m,
      (comapNC (Fin.succAbove i₀) (Fin.strictMono_succAbove i₀) (insertSingletonNC i₀ σ)).block u =
        (comapNC (Fin.succAbove i₀) (Fin.strictMono_succAbove i₀) (insertSingletonNC i₀ σ)).block v
      ↔ σ.block u = σ.block v := fun u v => by
    rw [comapNC_block_eq_iff, insertSingletonNC_block_succAbove, insertSingletonNC_block_succAbove]
    exact ⟨fun h => Finset.map_injective (Fin.succAboveEmb i₀) h, fun h => by rw [h]⟩
  have hpart_eq : ∀ u : Fin m,
      (comapNC (Fin.succAbove i₀) (Fin.strictMono_succAbove i₀) (insertSingletonNC i₀ σ)).block u =
        σ.block u := fun u => by
    ext v
    have h1 : v ∈ (comapNC (Fin.succAbove i₀) (Fin.strictMono_succAbove i₀)
        (insertSingletonNC i₀ σ)).block u ↔
        (comapNC (Fin.succAbove i₀) (Fin.strictMono_succAbove i₀) (insertSingletonNC i₀ σ)).block u
          = (comapNC (Fin.succAbove i₀) (Fin.strictMono_succAbove i₀)
            (insertSingletonNC i₀ σ)).block v :=
      ⟨fun hv => (Finpartition.part_eq_of_mem _ (block_mem_parts _ u) hv).symm,
       fun he => he ▸ mem_block_self _ v⟩
    have h2 : v ∈ σ.block u ↔ σ.block u = σ.block v :=
      ⟨fun hv => (Finpartition.part_eq_of_mem _ (block_mem_parts σ u) hv).symm,
       fun he => he ▸ mem_block_self σ v⟩
    rw [h1, h2, hblocks]
  change V ∈ (comapNC _ _ _).val.parts ↔ V ∈ σ.val.parts
  constructor
  · intro hV
    obtain ⟨u, hu⟩ := (comapNC _ _ _).val.nonempty_of_mem_parts hV
    have hVeq : V = (comapNC _ _ _).block u := (Finpartition.part_eq_of_mem _ hV hu).symm
    rw [hVeq, hpart_eq u]
    exact block_mem_parts σ u
  · intro hV
    obtain ⟨u, hu⟩ := σ.val.nonempty_of_mem_parts hV
    have hVeq : V = σ.block u := (Finpartition.part_eq_of_mem _ hV hu).symm
    rw [hVeq, ← hpart_eq u]
    exact block_mem_parts _ u

private lemma insertSingletonNC_comapNC {m : ℕ} (i₀ : Fin (m + 1))
    (π : _root_.NoncrossingPartition (m + 1)) (hπ : π.block i₀ = {i₀}) :
    insertSingletonNC i₀ (comapNC (Fin.succAbove i₀) (Fin.strictMono_succAbove i₀) π) = π := by
  let σ := comapNC (Fin.succAbove i₀) (Fin.strictMono_succAbove i₀) π
  have hpart_eq : ∀ x : Fin (m + 1), (insertSingletonNC i₀ σ).block x = π.block x := by
    intro x
    by_cases hx : x = i₀
    · subst hx; rw [insertSingletonNC_block_self, hπ]
    · obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hx
      rw [insertSingletonNC_block_succAbove]
      ext y
      rw [mem_map]
      constructor
      · rintro ⟨v, hv, rfl⟩
        have hbuv : σ.block u = σ.block v :=
          (Finpartition.part_eq_of_mem _ (block_mem_parts σ u) hv).symm
        have hpuv : π.block (Fin.succAbove i₀ u) = π.block (Fin.succAbove i₀ v) :=
          (comapNC_block_eq_iff _ _ π u v).mp hbuv
        rw [hpuv]
        exact mem_block_self π _
      · intro hy
        have hyne : y ≠ i₀ := by
          intro hy0
          rw [hy0] at hy
          have heq : π.block (Fin.succAbove i₀ u) = π.block i₀ :=
            (π.val.part_eq_of_mem (block_mem_parts π _) hy).symm
          rw [hπ] at heq
          have : Fin.succAbove i₀ u ∈ ({i₀} : Finset _) := heq ▸ mem_block_self π _
          exact Fin.succAbove_ne i₀ u (mem_singleton.mp this)
        obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq hyne
        refine ⟨v, ?_, rfl⟩
        have hpuv : π.block (Fin.succAbove i₀ u) = π.block (Fin.succAbove i₀ v) :=
          (π.val.part_eq_of_mem (block_mem_parts π _) hy).symm
        have hbuv : σ.block u = σ.block v := (comapNC_block_eq_iff _ _ π u v).mpr hpuv
        rw [hbuv]
        exact mem_block_self σ v
  ext V
  change V ∈ (insertSingletonNC i₀ σ).val.parts ↔ V ∈ π.val.parts
  constructor
  · intro hV
    obtain ⟨x, hx⟩ := (insertSingletonNC i₀ σ).val.nonempty_of_mem_parts hV
    have hVeq : V = (insertSingletonNC i₀ σ).block x := (Finpartition.part_eq_of_mem _ hV hx).symm
    rw [hVeq, hpart_eq x]
    exact block_mem_parts π x
  · intro hV
    obtain ⟨x, hx⟩ := π.val.nonempty_of_mem_parts hV
    have hVeq : V = π.block x := (Finpartition.part_eq_of_mem _ hV hx).symm
    rw [hVeq, ← hpart_eq x]
    exact block_mem_parts _ x

omit [Algebra ℂ A] in
private lemma prod_list_ofFn_succAbove_of_one {m : ℕ} (x : Fin (m + 1) → A) (i₀ : Fin (m + 1))
    (h1 : x i₀ = 1) :
    (List.ofFn (x ∘ Fin.succAbove i₀)).prod = (List.ofFn x).prod := by
  induction m with
  | zero =>
    have hi0 : i₀ = 0 := Fin.ext (by have := i₀.isLt; omega)
    subst hi0
    simp [List.ofFn_succ, h1]
  | succ m ih =>
    revert h1
    refine Fin.cases ?_ ?_ i₀
    · intro h1
      conv_rhs => rw [List.ofFn_succ, List.prod_cons, h1, one_mul]
      rfl
    · intro j h1
      rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
      have h0 : Fin.succAbove j.succ (0 : Fin (m + 1)) = 0 := by
        simp [Fin.succAbove]
      rw [Function.comp_apply, h0]
      congr 1
      have htail : (fun k : Fin m => (x ∘ Fin.succAbove j.succ) k.succ) =
          (fun t : Fin (m + 1) => x t.succ) ∘ Fin.succAbove j := by
        ext k
        simp
      rw [htail]
      exact ih (fun t => x t.succ) j h1

private lemma mvCumulant_eq_zero_of_one (φ : A →ₗ[ℂ] ℂ) (hφ : φ 1 = 1) :
    ∀ {n : ℕ} (_hn : 2 ≤ n) (x : Fin n → A) (i₀ : Fin n),
      x i₀ = 1 → mvCumulant φ x = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn x i₀ hx1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hm_pos : 0 < m := by omega
    have hmom_eq : mvMoment φ x = mvMoment φ (x ∘ Fin.succAbove i₀) := by
      simp only [mvMoment, prod_list_ofFn_succAbove_of_one x i₀ hx1]
    have hsum_full := mvMoment_eq_sum_mvCumulant φ (Nat.succ_pos m) x
    rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (_root_.NoncrossingPartition (m + 1)))
      (fun π => π.block i₀ = {i₀})] at hsum_full
    -- The `π.block i₀ = {i₀}` sum equals `mvMoment φ (x ∘ Fin.succAbove i₀)`.
    have hsing :
        (∑ π ∈ univ.filter (fun π : _root_.NoncrossingPartition (m + 1) => π.block i₀ = {i₀}),
          ∏ V ∈ π.val.parts, mvCumulant φ (restrictTuple x V)) =
        mvMoment φ (x ∘ Fin.succAbove i₀) := by
      rw [mvMoment_eq_sum_mvCumulant φ hm_pos (x ∘ Fin.succAbove i₀)]
      refine Finset.sum_bij (fun π _ => comapNC (Fin.succAbove i₀) (Fin.strictMono_succAbove i₀) π)
        (fun _ _ => mem_univ _) ?_ ?_ ?_
      · intro π₁ hπ₁ π₂ hπ₂ heq
        have h1 : π₁.block i₀ = {i₀} := (mem_filter.mp hπ₁).2
        have h2 : π₂.block i₀ = {i₀} := (mem_filter.mp hπ₂).2
        calc π₁ = insertSingletonNC i₀
              (comapNC (Fin.succAbove i₀) (Fin.strictMono_succAbove i₀) π₁) :=
                (insertSingletonNC_comapNC i₀ π₁ h1).symm
          _ = insertSingletonNC i₀
              (comapNC (Fin.succAbove i₀) (Fin.strictMono_succAbove i₀) π₂) := by rw [heq]
          _ = π₂ := insertSingletonNC_comapNC i₀ π₂ h2
      · intro σ _
        exact ⟨insertSingletonNC i₀ σ,
          mem_filter.mpr ⟨mem_univ _, insertSingletonNC_block_self i₀ σ⟩,
          comapNC_insertSingletonNC i₀ σ⟩
      · intro π hπ
        have h1 : π.block i₀ = {i₀} := (mem_filter.mp hπ).2
        let σ := comapNC (Fin.succAbove i₀) (Fin.strictMono_succAbove i₀) π
        have hπeq : π = insertSingletonNC i₀ σ := (insertSingletonNC_comapNC i₀ π h1).symm
        have hnotmem : ({i₀} : Finset (Fin (m + 1))) ∉
            σ.val.parts.map (Finset.mapEmbedding (Fin.succAboveEmb i₀)).toEmbedding := by
          intro hmem
          rw [mem_map] at hmem
          obtain ⟨W, _, hWeq⟩ := hmem
          have : i₀ ∈ W.map (Fin.succAboveEmb i₀) := by
            change i₀ ∈ (Finset.mapEmbedding (Fin.succAboveEmb i₀)).toEmbedding W
            rw [hWeq]; exact mem_singleton_self i₀
          rw [mem_map] at this
          obtain ⟨u, _, hu⟩ := this
          exact Fin.succAbove_ne i₀ u hu
        conv_lhs => rw [hπeq, insertSingletonNC_parts]
        rw [prod_insert hnotmem, mvCumulant_singleton, hx1, hφ, one_mul, prod_map]
        refine prod_congr rfl fun W _ => ?_
        change mvCumulant φ (restrictTuple x (W.map (Fin.succAboveOrderEmb i₀).toEmbedding)) = _
        exact mvCumulant_restrictTuple_map φ (Fin.succAboveOrderEmb i₀) x W
    -- In the `π.block i₀ ≠ {i₀}` sum, every `π ≠ ⊤` vanishes by IH, leaving only `π = ⊤`!
    have htop_mem : (⊤ : _root_.NoncrossingPartition (m + 1)) ∈
        univ.filter (fun π : _root_.NoncrossingPartition (m + 1) => ¬ π.block i₀ = {i₀}) := by
      rw [mem_filter]
      refine ⟨mem_univ _, fun heq => ?_⟩
      change block (indiscrete (m + 1)) i₀ = {i₀} at heq
      rw [block_indiscrete] at heq
      have hcard := congrArg Finset.card heq
      simp at hcard
      omega
    have hbig :
        (∑ π ∈ univ.filter (fun π : _root_.NoncrossingPartition (m + 1) => ¬ π.block i₀ = {i₀}),
          ∏ V ∈ π.val.parts, mvCumulant φ (restrictTuple x V)) = mvCumulant φ x := by
      rw [← add_sum_erase _ _ htop_mem]
      have htop_val : ∏ V ∈ (⊤ : _root_.NoncrossingPartition (m + 1)).val.parts,
          mvCumulant φ (restrictTuple x V) = mvCumulant φ x := by
        change ∏ V ∈ (indiscrete (m + 1)).val.parts, mvCumulant φ (restrictTuple x V) = _
        rw [indiscrete_parts_pos (Nat.succ_pos m), prod_singleton, restrictTuple_univ_cumulant]
      have hzero :
          ∑ π ∈ (univ.filter (fun π : _root_.NoncrossingPartition (m + 1) =>
              ¬ π.block i₀ = {i₀})).erase ⊤,
            ∏ V ∈ π.val.parts, mvCumulant φ (restrictTuple x V) = 0 := by
        refine sum_eq_zero fun π hπ => ?_
        have hπne : π ≠ ⊤ := (mem_erase.mp hπ).1
        have hπbig : π.block i₀ ≠ {i₀} := (mem_filter.mp (mem_erase.mp hπ).2).2
        let W := π.block i₀
        have hW_mem : W ∈ π.val.parts := block_mem_parts π i₀
        have hW_lt : W.card < m + 1 := card_lt_of_mem_parts_of_ne_top hπne hW_mem
        have hi₀_W : i₀ ∈ W := mem_block_self π i₀
        have hW_ge2 : 2 ≤ W.card := by
          by_contra hlt2
          have hcard1 : W.card = 1 := by
            have := Finset.card_pos.mpr ⟨i₀, hi₀_W⟩
            omega
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
          have hai : a = i₀ := (mem_singleton.mp (ha ▸ hi₀_W)).symm
          exact hπbig (ha.trans (by rw [hai]))
        have hrange : i₀ ∈ Set.range (W.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hi₀_W
        obtain ⟨j, hj⟩ := hrange
        refine prod_eq_zero hW_mem ?_
        exact ih W.card hW_lt hW_ge2 (restrictTuple x W) j (by simp [restrictTuple, hj, hx1])
      rw [htop_val, hzero, add_zero]
    rw [hsing, hbig, ← hmom_eq] at hsum_full
    linear_combination -hsum_full

private lemma mvCumulant_center (φ : A →ₗ[ℂ] ℂ) (hφ : φ 1 = 1) {n : ℕ} (hn : 2 ≤ n)
    (x : Fin n → A) :
    mvCumulant φ (fun i => x i - φ (x i) • 1) = mvCumulant φ x := by
  suffices h : ∀ (k : ℕ) (hk : k ≤ n),
      mvCumulant φ (fun i : Fin n => if (i : ℕ) < k then x i - φ (x i) • 1 else x i) =
        mvCumulant φ x by
    have hfull := h n le_rfl
    have heq : (fun i : Fin n => if (i : ℕ) < n then x i - φ (x i) • 1 else x i) =
        fun i => x i - φ (x i) • 1 := by
      ext i; simp [i.isLt]
    rwa [heq] at hfull
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hk_lt : k < n := Nat.lt_of_succ_le hk
    let j : Fin n := ⟨k, hk_lt⟩
    let base : Fin n → A := fun i => if (i : ℕ) < k then x i - φ (x i) • 1 else x i
    have hstep : (fun i : Fin n => if (i : ℕ) < k + 1 then x i - φ (x i) • 1 else x i) =
        Function.update base j (x j + (-φ (x j)) • (1 : A)) := by
      ext i
      by_cases hij : i = j
      · subst hij; simp [j, sub_eq_add_neg]
      · have hne : (i : ℕ) ≠ k := fun h => hij (Fin.ext h)
        have hiff : (i : ℕ) < k + 1 ↔ (i : ℕ) < k := by omega
        simp [Function.update_of_ne hij, base, hiff]
    have hbase_eq : Function.update base j (x j) = base := by
      ext i
      by_cases hij : i = j
      · subst hij; simp [base, j]
      · simp [Function.update_of_ne hij]
    rw [hstep, mvCumulant_update_add, mvCumulant_update_smul, hbase_eq,
      mvCumulant_eq_zero_of_one φ hφ hn _ j (Function.update_self j 1 base), mul_zero, add_zero]
    exact ih (Nat.le_of_succ_le hk)

/-! ### Section 4: Every noncrossing partition of a nonempty set has an interval block -/

private lemma exists_interval_block {n : ℕ} (hn : 0 < n) (π : _root_.NoncrossingPartition n) :
    ∃ V ∈ π.val.parts, ∀ a ∈ V, ∀ b ∈ V, ∀ c : Fin n, a ≤ c → c ≤ b → c ∈ V := by
  have hne_parts : π.val.parts.Nonempty := ⟨π.block ⟨0, hn⟩, block_mem_parts π ⟨0, hn⟩⟩
  let span : Finset (Fin n) → ℕ := fun V =>
    if h : V.Nonempty then (V.max' h : ℕ) - (V.min' h : ℕ) else 0
  obtain ⟨V, hV_mem, hV_min⟩ := Finset.exists_min_image π.val.parts span hne_parts
  refine ⟨V, hV_mem, fun a ha b hb c hac hcb => ?_⟩
  by_contra hcV
  have hVne : V.Nonempty := ⟨a, ha⟩
  let W := π.block c
  have hW_mem : W ∈ π.val.parts := block_mem_parts π c
  have hWne : W.Nonempty := ⟨c, mem_block_self π c⟩
  have hWV : W ≠ V := fun h => hcV (h ▸ mem_block_self π c)
  have hdisj : Disjoint W V := π.val.disjoint hW_mem hV_mem hWV
  have hminV_le_a : V.min' hVne ≤ a := Finset.min'_le V a ha
  have hb_le_maxV : b ≤ V.max' hVne := Finset.le_max' V b hb
  have hminV_lt_c : V.min' hVne < c :=
    lt_of_le_of_ne (le_trans hminV_le_a hac) fun he => hcV (he ▸ Finset.min'_mem V hVne)
  have hc_lt_maxV : c < V.max' hVne :=
    lt_of_le_of_ne (le_trans hcb hb_le_maxV) fun he => hcV (he.symm ▸ Finset.max'_mem V hVne)
  have hW_inside : ∀ d ∈ W, V.min' hVne < d ∧ d < V.max' hVne := by
    intro d hd
    have hVpart : ∀ x ∈ V, π.val.part x = V := fun x hx => π.val.part_eq_of_mem hV_mem hx
    have hWpart : ∀ x ∈ W, π.val.part x = W := fun x hx => π.val.part_eq_of_mem hW_mem hx
    constructor
    · by_contra hle
      push Not at hle
      have hlt : d < V.min' hVne :=
        lt_of_le_of_ne hle fun he =>
          Finset.disjoint_left.mp hdisj hd (he.symm ▸ Finset.min'_mem V hVne)
      exact π.property ⟨d, V.min' hVne, c, V.max' hVne, hlt, hminV_lt_c, hc_lt_maxV,
        by rw [hWpart d hd, hWpart c (mem_block_self π c)],
        by rw [hVpart _ (Finset.min'_mem V hVne), hVpart _ (Finset.max'_mem V hVne)],
        by rw [hWpart d hd, hVpart _ (Finset.min'_mem V hVne)]; exact hWV⟩
    · by_contra hle
      push Not at hle
      have hlt : V.max' hVne < d :=
        lt_of_le_of_ne hle fun he =>
          Finset.disjoint_left.mp hdisj hd (he ▸ Finset.max'_mem V hVne)
      exact π.property ⟨V.min' hVne, c, V.max' hVne, d, hminV_lt_c, hc_lt_maxV, hlt,
        by rw [hVpart _ (Finset.min'_mem V hVne), hVpart _ (Finset.max'_mem V hVne)],
        by rw [hWpart c (mem_block_self π c), hWpart d hd],
        by rw [hVpart _ (Finset.min'_mem V hVne), hWpart c (mem_block_self π c)]; exact hWV.symm⟩
  have hW_min_gt : (V.min' hVne : ℕ) < (W.min' hWne : ℕ) :=
    (hW_inside _ (Finset.min'_mem W hWne)).1
  have hW_max_lt : (W.max' hWne : ℕ) < (V.max' hVne : ℕ) :=
    (hW_inside _ (Finset.max'_mem W hWne)).2
  have hspan_le := hV_min W hW_mem
  dsimp only [span] at hspan_le
  rw [dite_eq_left hVne, dite_eq_left hWne] at hspan_le
  have hW_order : (W.min' hWne : ℕ) ≤ (W.max' hWne : ℕ) :=
    Finset.min'_le W (W.max' hWne) (Finset.max'_mem W hWne)
  omega

/-! ### Section 5: Adjacent merge on `NC(m + 1)` and one-step product formula -/

/-- Collapse `Fin (m + 1)` to `Fin m` by merging `r.castSucc` and `r.succ` to `r`. -/
private def collapse {m : ℕ} (r : Fin m) (x : Fin (m + 1)) : Fin m :=
  if h : (x : ℕ) ≤ (r : ℕ) then ⟨(x : ℕ), by omega⟩ else ⟨(x : ℕ) - 1, by omega⟩

private lemma collapse_castSucc {m : ℕ} (r : Fin m) : collapse r r.castSucc = r := by
  ext; simp [collapse]

private lemma collapse_succ {m : ℕ} (r : Fin m) : collapse r r.succ = r := by
  ext; simp [collapse]

private lemma collapse_succAbove {m : ℕ} (r : Fin m) (i : Fin m) :
    collapse r (Fin.succAbove r.succ i) = i := by
  ext
  by_cases hi : i.castSucc < r.succ
  · rw [Fin.succAbove_of_castSucc_lt _ _ hi]
    have hle : (i : ℕ) ≤ (r : ℕ) := by
      have : (i : ℕ) < (r : ℕ) + 1 := hi
      omega
    simp [collapse, hle]
  · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hi)]
    have hgt : ¬ (i : ℕ) + 1 ≤ (r : ℕ) := by
      have : (r : ℕ) + 1 ≤ (i : ℕ) := not_lt.mp hi
      omega
    simp [collapse, hgt]

private lemma collapse_mono {m : ℕ} (r : Fin m) : Monotone (collapse r) := by
  intro x y hxy
  change (collapse r x : ℕ) ≤ (collapse r y : ℕ)
  unfold collapse
  split_ifs <;> simp <;> omega

private lemma succAbove_collapse_eq {m : ℕ} (r : Fin m) (x : Fin (m + 1)) :
    Fin.succAbove r.succ (collapse r x) = if x = r.succ then r.castSucc else x := by
  by_cases hx : x = r.succ
  · subst hx
    rw [ite_eq_left rfl, collapse_succ]
    exact Fin.succAbove_of_castSucc_lt r.succ r (Fin.castSucc_lt_succ (i := r))
  · rw [ite_eq_right hx]
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hx
    rw [collapse_succAbove]

private lemma collapse_eq_iff {m : ℕ} (r : Fin m) (x y : Fin (m + 1)) :
    collapse r x = collapse r y ↔
      x = y ∨ (x = r.castSucc ∧ y = r.succ) ∨ (x = r.succ ∧ y = r.castSucc) := by
  constructor
  · intro h
    simp only [collapse, Fin.ext_iff] at h
    simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    split_ifs at h <;> simp only at h <;> omega
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · rw [collapse_castSucc, collapse_succ]
    · rw [collapse_succ, collapse_castSucc]

/-- Merge the two blocks containing `r.castSucc` and `r.succ` in `π ∈ NC(m + 1)`. -/
private def mergeSetoid {m : ℕ} (r : Fin m) (π : _root_.NoncrossingPartition (m + 1)) :
    Setoid (Fin (m + 1)) where
  r x y := π.block x = π.block y ∨
    (π.block x = π.block r.castSucc ∧ π.block y = π.block r.succ) ∨
    (π.block x = π.block r.succ ∧ π.block y = π.block r.castSucc)
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun h => by
        rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr ⟨h2, h1⟩)
        · exact Or.inr (Or.inl ⟨h2, h1⟩)
      trans := fun h1 h2 => by
        rcases h1 with h1 | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
        rcases h2 with h2 | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
        · exact Or.inl (h1.trans h2)
        · exact Or.inr (Or.inl ⟨h1.trans h2a, h2b⟩)
        · exact Or.inr (Or.inr ⟨h1.trans h2a, h2b⟩)
        · exact Or.inr (Or.inl ⟨h1a, h2.symm.trans h1b⟩)
        · exact Or.inr (Or.inl ⟨h1a, h2b⟩)
        · exact Or.inl (h1a.trans h2b.symm)
        · exact Or.inr (Or.inr ⟨h1a, h2.symm.trans h1b⟩)
        · exact Or.inl (h1a.trans h2b.symm)
        · exact Or.inr (Or.inr ⟨h1a, h2b⟩) }

private instance {m : ℕ} (r : Fin m) (π : _root_.NoncrossingPartition (m + 1)) :
    DecidableRel (mergeSetoid r π).r :=
  fun x y => show Decidable (π.block x = π.block y ∨
    (π.block x = π.block r.castSucc ∧ π.block y = π.block r.succ) ∨
    (π.block x = π.block r.succ ∧ π.block y = π.block r.castSucc)) from inferInstance

/-- Merging the blocks of two adjacent points `r.castSucc`, `r.succ` preserves noncrossingness. -/
private def coarsenAdj {m : ℕ} (r : Fin m) (π : _root_.NoncrossingPartition (m + 1)) :
    _root_.NoncrossingPartition (m + 1) :=
  ⟨Finpartition.ofSetoid (mergeSetoid r π), by
    intro ⟨a, b, c, d, hab, hbc, hcd, hac, hbd, hne⟩
    rw [ofSetoid_part_eq_iff] at hac hbd
    rw [ne_eq, ofSetoid_part_eq_iff] at hne
    have hside : ∀ {x q : Fin (m + 1)},
        x ≠ r.castSucc → x ≠ r.succ → (q = r.castSucc ∨ q = r.succ) →
          (q < x ↔ r.castSucc < x) ∧ (x < q ↔ x < r.castSucc) := by
      intro x q hx1 hx2 hq
      rcases hq with rfl | rfl
      · exact ⟨Iff.rfl, Iff.rfl⟩
      · constructor <;> simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc] <;>
          have h1 : (x : ℕ) ≠ (r : ℕ) := fun h => hx1 (Fin.ext h) <;>
          have h2 : (x : ℕ) ≠ (r : ℕ) + 1 := fun h => hx2 (Fin.ext h) <;> omega
    have hpick : ∀ {u : Fin (m + 1)},
        (π.block u = π.block r.castSucc ∨ π.block u = π.block r.succ) →
          ∃ q : Fin (m + 1), (q = r.castSucc ∨ q = r.succ) ∧ π.block q = π.block u := by
      intro u hu
      rcases hu with h | h
      · exact ⟨r.castSucc, Or.inl rfl, h.symm⟩
      · exact ⟨r.succ, Or.inr rfl, h.symm⟩
    have hnot_in : ∀ {x y : Fin (m + 1)}, ¬ (mergeSetoid r π).r x y →
        (π.block x = π.block r.castSucc ∨ π.block x = π.block r.succ) →
        y ≠ r.castSucc ∧ y ≠ r.succ ∧ π.block x ≠ π.block y ∧
          π.block y ≠ π.block r.castSucc ∧ π.block y ≠ π.block r.succ := by
      intro x y hxy hx
      refine ⟨fun h => ?_, fun h => ?_, fun h => hxy (Or.inl h), fun h => ?_, fun h => ?_⟩
      · subst h
        rcases hx with h | h
        · exact hxy (Or.inl h)
        · exact hxy (Or.inr (Or.inr ⟨h, rfl⟩))
      · subst h
        rcases hx with h | h
        · exact hxy (Or.inr (Or.inl ⟨h, rfl⟩))
        · exact hxy (Or.inl h)
      · rcases hx with h' | h'
        · exact hxy (Or.inl (h'.trans h.symm))
        · exact hxy (Or.inr (Or.inr ⟨h', h⟩))
      · rcases hx with h' | h'
        · exact hxy (Or.inr (Or.inl ⟨h', h⟩))
        · exact hxy (Or.inl (h'.trans h.symm))
    rcases hac with hac_eq | ⟨ha0, hc1⟩ | ⟨ha1, hc0⟩
    · rcases hbd with hbd_eq | ⟨hb0, hd1⟩ | ⟨hb1, hd0⟩
      · exact π.property ⟨a, b, c, d, hab, hbc, hcd, hac_eq, hbd_eq, fun h => hne (Or.inl h)⟩
      · have hne' : ¬ (mergeSetoid r π).r b a := fun h => hne ((mergeSetoid r π).symm h)
        obtain ⟨ha_ne0, ha_ne1, _, ha_b0, ha_b1⟩ := hnot_in hne' (Or.inl hb0)
        have hc_ne0 : c ≠ r.castSucc := fun h => ha_b0 (hac_eq.trans (h ▸ rfl))
        have hc_ne1 : c ≠ r.succ := fun h => ha_b1 (hac_eq.trans (h ▸ rfl))
        by_cases h1 : r.castSucc < a
        · obtain ⟨q, hq, hqb⟩ := hpick (Or.inl hb0)
          exact π.property ⟨q, a, b, c, ((hside ha_ne0 ha_ne1 hq).1.mpr h1), hab, hbc, hqb,
            hac_eq, fun h => ha_b0 (h.symm.trans hqb |>.trans hb0)⟩
        · have ha_lt : a < r.castSucc := lt_of_le_of_ne (not_lt.mp h1) ha_ne0
          by_cases h2 : r.castSucc < c
          · obtain ⟨q, hq, hqd⟩ := hpick (Or.inr hd1)
            exact π.property ⟨a, q, c, d, ((hside ha_ne0 ha_ne1 hq).2.mpr ha_lt),
              ((hside hc_ne0 hc_ne1 hq).1.mpr h2), hcd, hac_eq, hqd,
              fun h => ha_b1 (h.trans (hqd.trans hd1))⟩
          · have hc_lt : c < r.castSucc := lt_of_le_of_ne (not_lt.mp h2) hc_ne0
            obtain ⟨q, hq, hqb⟩ := hpick (Or.inl hb0)
            exact π.property ⟨a, b, c, q, hab, hbc, ((hside hc_ne0 hc_ne1 hq).2.mpr hc_lt),
              hac_eq, hqb.symm, fun h => ha_b0 (h.trans hb0)⟩
      · have hne' : ¬ (mergeSetoid r π).r b a := fun h => hne ((mergeSetoid r π).symm h)
        obtain ⟨ha_ne0, ha_ne1, _, ha_b0, ha_b1⟩ := hnot_in hne' (Or.inr hb1)
        have hc_ne0 : c ≠ r.castSucc := fun h => ha_b0 (hac_eq.trans (h ▸ rfl))
        have hc_ne1 : c ≠ r.succ := fun h => ha_b1 (hac_eq.trans (h ▸ rfl))
        by_cases h1 : r.castSucc < a
        · obtain ⟨q, hq, hqb⟩ := hpick (Or.inr hb1)
          exact π.property ⟨q, a, b, c, ((hside ha_ne0 ha_ne1 hq).1.mpr h1), hab, hbc, hqb,
            hac_eq, fun h => ha_b1 (h.symm.trans hqb |>.trans hb1)⟩
        · have ha_lt : a < r.castSucc := lt_of_le_of_ne (not_lt.mp h1) ha_ne0
          by_cases h2 : r.castSucc < c
          · obtain ⟨q, hq, hqd⟩ := hpick (Or.inl hd0)
            exact π.property ⟨a, q, c, d, ((hside ha_ne0 ha_ne1 hq).2.mpr ha_lt),
              ((hside hc_ne0 hc_ne1 hq).1.mpr h2), hcd, hac_eq, hqd,
              fun h => ha_b0 (h.trans (hqd.trans hd0))⟩
          · have hc_lt : c < r.castSucc := lt_of_le_of_ne (not_lt.mp h2) hc_ne0
            obtain ⟨q, hq, hqb⟩ := hpick (Or.inr hb1)
            exact π.property ⟨a, b, c, q, hab, hbc, ((hside hc_ne0 hc_ne1 hq).2.mpr hc_lt),
              hac_eq, hqb.symm, fun h => ha_b1 (h.trans hb1)⟩
    · obtain ⟨hb_ne0, hb_ne1, _, hb_b0, hb_b1⟩ := hnot_in hne (Or.inl ha0)
      have hbd_eq : π.block b = π.block d := by
        rcases hbd with h | ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exact absurd h hb_b0
        · exact absurd h hb_b1
      have hd_ne0 : d ≠ r.castSucc := fun h => hb_b0 (hbd_eq.trans (h ▸ rfl))
      have hd_ne1 : d ≠ r.succ := fun h => hb_b1 (hbd_eq.trans (h ▸ rfl))
      by_cases h1 : r.castSucc < b
      · obtain ⟨q, hq, hqc⟩ := hpick (Or.inr hc1)
        exact π.property ⟨q, b, c, d, ((hside hb_ne0 hb_ne1 hq).1.mpr h1), hbc, hcd, hqc,
          hbd_eq, fun h => hb_b1 (h.symm.trans (hqc.trans hc1))⟩
      · have hb_lt : b < r.castSucc := lt_of_le_of_ne (not_lt.mp h1) hb_ne0
        by_cases h2 : r.castSucc < d
        · obtain ⟨q, hq, hqa⟩ := hpick (Or.inl ha0)
          exact π.property ⟨a, b, q, d, hab, ((hside hb_ne0 hb_ne1 hq).2.mpr hb_lt),
            ((hside hd_ne0 hd_ne1 hq).1.mpr h2), hqa.symm, hbd_eq,
            fun h => hb_b0 (h.symm.trans ha0)⟩
        · have hd_lt : d < r.castSucc := lt_of_le_of_ne (not_lt.mp h2) hd_ne0
          obtain ⟨q, hq, hqc⟩ := hpick (Or.inr hc1)
          exact π.property ⟨b, c, d, q, hbc, hcd, ((hside hd_ne0 hd_ne1 hq).2.mpr hd_lt),
            hbd_eq, hqc.symm, fun h => hb_b1 (h.trans hc1)⟩
    · obtain ⟨hb_ne0, hb_ne1, _, hb_b0, hb_b1⟩ := hnot_in hne (Or.inr ha1)
      have hbd_eq : π.block b = π.block d := by
        rcases hbd with h | ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exact absurd h hb_b0
        · exact absurd h hb_b1
      have hd_ne0 : d ≠ r.castSucc := fun h => hb_b0 (hbd_eq.trans (h ▸ rfl))
      have hd_ne1 : d ≠ r.succ := fun h => hb_b1 (hbd_eq.trans (h ▸ rfl))
      by_cases h1 : r.castSucc < b
      · obtain ⟨q, hq, hqc⟩ := hpick (Or.inl hc0)
        exact π.property ⟨q, b, c, d, ((hside hb_ne0 hb_ne1 hq).1.mpr h1), hbc, hcd, hqc,
          hbd_eq, fun h => hb_b0 (h.symm.trans (hqc.trans hc0))⟩
      · have hb_lt : b < r.castSucc := lt_of_le_of_ne (not_lt.mp h1) hb_ne0
        by_cases h2 : r.castSucc < d
        · obtain ⟨q, hq, hqa⟩ := hpick (Or.inr ha1)
          exact π.property ⟨a, b, q, d, hab, ((hside hb_ne0 hb_ne1 hq).2.mpr hb_lt),
            ((hside hd_ne0 hd_ne1 hq).1.mpr h2), hqa.symm, hbd_eq,
            fun h => hb_b1 (h.symm.trans ha1)⟩
        · have hd_lt : d < r.castSucc := lt_of_le_of_ne (not_lt.mp h2) hd_ne0
          obtain ⟨q, hq, hqc⟩ := hpick (Or.inl hc0)
          exact π.property ⟨b, c, d, q, hbc, hcd, ((hside hd_ne0 hd_ne1 hq).2.mpr hd_lt),
            hbd_eq, hqc.symm, fun h => hb_b0 (h.trans hc0)⟩⟩

/-- Merge the adjacent points `r.castSucc` and `r.succ` in `π ∈ NC(m + 1)` to obtain a
noncrossing partition in `NC(m)`. -/
private def mergeAdj {m : ℕ} (r : Fin m) (π : _root_.NoncrossingPartition (m + 1)) :
    _root_.NoncrossingPartition m :=
  comapNC (Fin.succAbove r.succ) (Fin.strictMono_succAbove r.succ) (coarsenAdj r π)

private lemma mergeAdj_block_eq_iff {m : ℕ} (r : Fin m) (π : _root_.NoncrossingPartition (m + 1))
    (i j : Fin m) :
    (mergeAdj r π).block i = (mergeAdj r π).block j ↔
      (mergeSetoid r π).r (Fin.succAbove r.succ i) (Fin.succAbove r.succ j) := by
  unfold mergeAdj
  rw [comapNC_block_eq_iff]
  exact ofSetoid_part_eq_iff (mergeSetoid r π) _ _

private lemma mergeAdj_block_collapse_iff {m : ℕ} (r : Fin m)
    (π : _root_.NoncrossingPartition (m + 1)) (x y : Fin (m + 1)) :
    (mergeAdj r π).block (collapse r x) = (mergeAdj r π).block (collapse r y) ↔
      (mergeSetoid r π).r x y := by
  rw [mergeAdj_block_eq_iff, succAbove_collapse_eq, succAbove_collapse_eq]
  have hrel_self : ∀ z : Fin (m + 1),
      (mergeSetoid r π).r z (if z = r.succ then r.castSucc else z) := fun z => by
    by_cases hz : z = r.succ
    · subst hz; rw [ite_eq_left rfl]; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · rw [ite_eq_right hz]
  constructor
  · intro h
    exact (mergeSetoid r π).trans (hrel_self x)
      ((mergeSetoid r π).trans h ((mergeSetoid r π).symm (hrel_self y)))
  · intro h
    exact (mergeSetoid r π).trans ((mergeSetoid r π).symm (hrel_self x))
      ((mergeSetoid r π).trans h (hrel_self y))

private lemma mergeAdj_top {m : ℕ} (r : Fin m) :
    mergeAdj r (⊤ : _root_.NoncrossingPartition (m + 1)) = ⊤ := by
  refine eq_indiscrete_of_forall_block_eq_univ _ fun i => ?_
  ext j
  simp only [mem_univ, iff_true]
  have h : (mergeAdj r ⊤).block i = (mergeAdj r ⊤).block j := by
    rw [mergeAdj_block_eq_iff]
    left
    change block (indiscrete (m + 1)) _ = block (indiscrete (m + 1)) _
    rw [block_indiscrete, block_indiscrete]
  rw [h]
  exact mem_block_self _ j

private lemma mem_block_mergeAdj_eq_top {m : ℕ} (r : Fin m)
    {π : _root_.NoncrossingPartition (m + 1)} (hπ : mergeAdj r π = ⊤) (x : Fin (m + 1)) :
    π.block x = π.block r.castSucc ∨ π.block x = π.block r.succ := by
  have heq : (mergeAdj r π).block (collapse r x) =
      (mergeAdj r π).block (collapse r r.castSucc) := by
    rw [hπ]
    change block (indiscrete m) _ = block (indiscrete m) _
    rw [block_indiscrete, block_indiscrete]
  have hrel := (mergeAdj_block_collapse_iff r π x r.castSucc).mp heq
  rcases hrel with h | ⟨h, _⟩ | ⟨h, _⟩
  · exact Or.inl h
  · exact Or.inl h
  · exact Or.inr h

/-- Multiply adjacent entries `x r.castSucc * x r.succ` in `x : Fin (m + 1) → A`. -/
private def mergeTuple {m : ℕ} (r : Fin m) (x : Fin (m + 1) → A) : Fin m → A :=
  fun i => if i = r then x r.castSucc * x r.succ else x (Fin.succAbove r.succ i)

omit [Algebra ℂ A] in
private lemma prod_list_ofFn_mergeTuple {m : ℕ} (r : Fin m) (x : Fin (m + 1) → A) :
    (List.ofFn (mergeTuple r x)).prod = (List.ofFn x).prod := by
  induction m with
  | zero => exact Fin.elim0 r
  | succ m ih =>
    refine Fin.cases ?_ ?_ r
    · rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
        List.prod_cons]
      have h0 : mergeTuple (0 : Fin (m + 1)) x 0 = x 0 * x (Fin.succ 0) := by
        simp [mergeTuple]
      rw [h0, mul_assoc]
      rfl
    · intro r'
      rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
      have h0 : mergeTuple r'.succ x 0 = x 0 := by
        have hne : (0 : Fin (m + 1)) ≠ r'.succ := (Fin.succ_ne_zero r').symm
        have hsa : Fin.succAbove r'.succ.succ (0 : Fin (m + 1)) = 0 := by
          rw [Fin.succAbove_of_castSucc_lt, Fin.castSucc_zero]
          exact Nat.zero_lt_succ _
        simp [mergeTuple, hne, hsa]
      rw [h0]
      congr 1
      have htail : (fun k : Fin m => mergeTuple r'.succ x k.succ) =
          mergeTuple r' (fun t : Fin (m + 1) => x t.succ) := by
        ext k
        by_cases hkr : k = r'
        · subst hkr
          simp [mergeTuple]
        · have hne : k.succ ≠ r'.succ := fun h => hkr (Fin.succ_injective _ h)
          simp [mergeTuple, hkr, hne]
      rw [htail]
      exact ih r' (fun t => x t.succ)

/-- Preimage of a subset `W ⊆ Fin m` under `collapse r`. -/
private def preCollapse {m : ℕ} (r : Fin m) (W : Finset (Fin m)) : Finset (Fin (m + 1)) :=
  Finset.univ.filter fun x : Fin (m + 1) => collapse r x ∈ W

private lemma preCollapse_eq_map_of_notMem {m : ℕ} (r : Fin m) {W : Finset (Fin m)} (hr : r ∉ W) :
    preCollapse r W = W.map (Fin.succAboveEmb r.succ) := by
  ext x
  simp only [preCollapse, mem_filter, mem_univ, true_and, mem_map, Fin.succAboveEmb_apply]
  constructor
  · intro hx
    have hxne : x ≠ r.succ := fun h => hr (by rwa [h, collapse_succ] at hx)
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hxne
    rw [collapse_succAbove] at hx
    exact ⟨i, hx, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    rwa [collapse_succAbove]

private lemma preCollapse_eq_insert_of_mem {m : ℕ} (r : Fin m) {W : Finset (Fin m)} (hr : r ∈ W) :
    preCollapse r W = insert r.succ (W.map (Fin.succAboveEmb r.succ)) := by
  ext x
  simp only [preCollapse, mem_filter, mem_univ, true_and, mem_insert, mem_map,
    Fin.succAboveEmb_apply]
  constructor
  · intro hx
    by_cases hxr : x = r.succ
    · exact Or.inl hxr
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hxr
      rw [collapse_succAbove] at hx
      exact Or.inr ⟨i, hx, rfl⟩
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · rwa [collapse_succ]
    · rwa [collapse_succAbove]

private lemma card_preCollapse_of_mem {m : ℕ} (r : Fin m) {W : Finset (Fin m)} (hr : r ∈ W) :
    (preCollapse r W).card = W.card + 1 := by
  rw [preCollapse_eq_insert_of_mem r hr, card_insert_of_notMem, card_map]
  intro hmem
  rw [mem_map] at hmem
  obtain ⟨i, _, hi⟩ := hmem
  exact Fin.succAbove_ne r.succ i hi

/-- Canonical order embedding of `preCollapse r (σ.block r)` into `Fin (m + 1)`. -/
private noncomputable def preCollapseEmb {m : ℕ} (r : Fin m) (σ : _root_.NoncrossingPartition m) :
    Fin ((σ.block r).card + 1) ↪o Fin (m + 1) :=
  (preCollapse r (σ.block r)).orderEmbOfFin (card_preCollapse_of_mem r (mem_block_self σ r))

private lemma collapse_preCollapseEmb_mem {m : ℕ} (r : Fin m) (σ : _root_.NoncrossingPartition m)
    (a : Fin ((σ.block r).card + 1)) :
    collapse r (preCollapseEmb r σ a) ∈ σ.block r :=
  (mem_filter.mp (Finset.orderEmbOfFin_mem (preCollapse r (σ.block r))
    (card_preCollapse_of_mem r (mem_block_self σ r)) a)).2

private lemma mem_range_preCollapseEmb_of_mem {m : ℕ} (r : Fin m)
    (σ : _root_.NoncrossingPartition m) {x : Fin (m + 1)} (hx : collapse r x ∈ σ.block r) :
    x ∈ Set.range (preCollapseEmb r σ) := by
  dsimp only [preCollapseEmb]
  rw [Finset.range_orderEmbOfFin]
  exact mem_filter.mpr ⟨mem_univ x, hx⟩

/-- Index `j₀ : Fin W.card` of `r` inside `W` (when `r ∈ W`), and order-embedding compatibility
between `W` and `preCollapse r W`. -/
private lemma preCollapse_orderEmb_apply {m : ℕ} (r : Fin m) {W : Finset (Fin m)} (hr : r ∈ W)
    (j₀ : Fin W.card) (hj₀ : W.orderEmbOfFin rfl j₀ = r) :
    let eW := W.orderEmbOfFin rfl
    let eP := (preCollapse r W).orderEmbOfFin (card_preCollapse_of_mem r hr)
    eP j₀.castSucc = r.castSucc ∧ eP j₀.succ = r.succ ∧
      ∀ i : Fin W.card, eP (Fin.succAbove j₀.succ i) = Fin.succAbove r.succ (eW i) := by
  intro eW eP
  let g : Fin (W.card + 1) → Fin (m + 1) := fun t =>
    if h1 : (t : ℕ) ≤ (j₀ : ℕ) then (eW ⟨(t : ℕ), by omega⟩).castSucc
    else if h2 : (t : ℕ) = (j₀ : ℕ) + 1 then r.succ
    else (eW ⟨(t : ℕ) - 1, by omega⟩).succ
  have hg_mem : ∀ t : Fin (W.card + 1), g t ∈ preCollapse r W := by
    intro t
    rw [preCollapse_eq_insert_of_mem r hr, mem_insert, mem_map]
    dsimp only [g]
    split_ifs with h1 h2
    · right
      refine ⟨eW ⟨(t : ℕ), by omega⟩, Finset.orderEmbOfFin_mem W rfl _, ?_⟩
      have hle : eW ⟨(t : ℕ), by omega⟩ ≤ r := by
        rw [← hj₀]; exact eW.monotone h1
      have hlt : (eW ⟨(t : ℕ), by omega⟩).castSucc < r.succ := by
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
        have : (eW ⟨(t : ℕ), by omega⟩ : ℕ) ≤ (r : ℕ) := hle
        omega
      exact Fin.succAbove_of_castSucc_lt r.succ _ hlt
    · left; rfl
    · right
      refine ⟨eW ⟨(t : ℕ) - 1, by omega⟩, Finset.orderEmbOfFin_mem W rfl _, ?_⟩
      have hgt : r < eW ⟨(t : ℕ) - 1, by omega⟩ := by
        rw [← hj₀]
        exact eW.strictMono (show (j₀ : ℕ) < (t : ℕ) - 1 by omega)
      have hle : r.succ ≤ (eW ⟨(t : ℕ) - 1, by omega⟩).castSucc := by
        simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
        have : (r : ℕ) < (eW ⟨(t : ℕ) - 1, by omega⟩ : ℕ) := hgt
        omega
      exact Fin.succAbove_of_le_castSucc r.succ _ hle
  have hg_mono : StrictMono g := by
    intro a b hab
    change (g a : ℕ) < (g b : ℕ)
    dsimp only [g]
    split_ifs with ha1 ha2 hb1 hb2 hb1' hb2' hb1'' hb2''
    · exact eW.strictMono (show (a : ℕ) < (b : ℕ) from hab)
    · have hle : (eW ⟨(a : ℕ), by omega⟩ : ℕ) ≤ (r : ℕ) := by
        rw [← hj₀]; exact eW.monotone ha1
      simp; omega
    · have hlt : (eW ⟨(a : ℕ), by omega⟩ : ℕ) < (eW ⟨(b : ℕ) - 1, by omega⟩ : ℕ) :=
        eW.strictMono (show (a : ℕ) < (b : ℕ) - 1 by omega)
      simp; omega
    · omega
    · omega
    · have hlt : (r : ℕ) < (eW ⟨(b : ℕ) - 1, by omega⟩ : ℕ) := by
        rw [← hj₀]; exact eW.strictMono (show (j₀ : ℕ) < (b : ℕ) - 1 by omega)
      simp; omega
    · omega
    · omega
    · have hlt : (eW ⟨(a : ℕ) - 1, by omega⟩ : ℕ) < (eW ⟨(b : ℕ) - 1, by omega⟩ : ℕ) :=
        eW.strictMono (show (a : ℕ) - 1 < (b : ℕ) - 1 by omega)
      simp; omega
  have hgeq : g = eP :=
    Finset.orderEmbOfFin_unique (card_preCollapse_of_mem r hr) hg_mem hg_mono
  have heq : ∀ t, eP t = g t := fun t => (congr_fun hgeq t).symm
  refine ⟨?_, ?_, fun i => ?_⟩
  · rw [heq j₀.castSucc]
    simp only [g, Fin.val_castSucc, le_refl, ↓reduceDIte, Fin.eta]
    exact congrArg Fin.castSucc hj₀
  · rw [heq j₀.succ]
    simp [g]
  · by_cases hi : i.castSucc < j₀.succ
    · rw [Fin.succAbove_of_castSucc_lt _ _ hi, heq i.castSucc]
      have hle : (i : ℕ) ≤ (j₀ : ℕ) := by have : (i : ℕ) < (j₀ : ℕ) + 1 := hi; omega
      have hlt_r : (eW i).castSucc < r.succ := by
        have : (eW i : ℕ) ≤ (r : ℕ) := by rw [← hj₀]; exact eW.monotone hle
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt_r]
      simp [g, hle]
    · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hi), heq i.succ]
      have hgt : (j₀ : ℕ) < (i : ℕ) := by have : (j₀ : ℕ) + 1 ≤ (i : ℕ) := not_lt.mp hi; omega
      have hle_r : r.succ ≤ (eW i).castSucc := by
        have : (r : ℕ) < (eW i : ℕ) := by rw [← hj₀]; exact eW.strictMono hgt
        simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega
      rw [Fin.succAbove_of_le_castSucc _ _ hle_r]
      have h1 : ¬ (i : ℕ) + 1 ≤ (j₀ : ℕ) := by omega
      have h2 : (i : ℕ) + 1 ≠ (j₀ : ℕ) + 1 := by omega
      simp only [g, Fin.val_succ, h1, h2, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]

/-- Splice a partition `τ ∈ NC((σ.block r).card + 1)` into the `r`-block of `σ ∈ NC(m)` to
produce a partition in `NC(m + 1)` whose `mergeAdj r` is `σ`. -/
private def spliceRel {m : ℕ} (r : Fin m) (σ : _root_.NoncrossingPartition m)
    (τ : _root_.NoncrossingPartition ((σ.block r).card + 1)) :
    Setoid (Fin (m + 1)) where
  r x y :=
    (collapse r x ∉ σ.block r ∧ σ.block (collapse r x) = σ.block (collapse r y)) ∨
      ∃ a b : Fin ((σ.block r).card + 1),
        preCollapseEmb r σ a = x ∧ preCollapseEmb r σ b = y ∧ τ.block a = τ.block b
  iseqv :=
    { refl := fun x => by
        by_cases hx : collapse r x ∈ σ.block r
        · obtain ⟨a, ha⟩ := mem_range_preCollapseEmb_of_mem r σ hx
          exact Or.inr ⟨a, a, ha, ha, rfl⟩
        · exact Or.inl ⟨hx, rfl⟩
      symm := fun {x y} h => by
        rcases h with ⟨hx, hxy⟩ | ⟨a, b, ha, hb, hab⟩
        · refine Or.inl ⟨fun hy => hx ?_, hxy.symm⟩
          have : σ.block (collapse r y) = σ.block r :=
            σ.val.part_eq_of_mem (block_mem_parts σ r) hy
          rw [← hxy] at this
          rw [← this]
          exact mem_block_self σ _
        · exact Or.inr ⟨b, a, hb, ha, hab.symm⟩
      trans := fun {x y z} h1 h2 => by
        rcases h1 with ⟨hx, hxy⟩ | ⟨a, b, ha, hb, hab⟩
        · rcases h2 with ⟨_, hyz⟩ | ⟨b', _, hb', _, _⟩
          · exact Or.inl ⟨hx, hxy.trans hyz⟩
          · have hyW : collapse r y ∈ σ.block r :=
              hb' ▸ collapse_preCollapseEmb_mem r σ b'
            have : σ.block (collapse r y) = σ.block r :=
              σ.val.part_eq_of_mem (block_mem_parts σ r) hyW
            exact absurd (by rw [← this, ← hxy]; exact mem_block_self σ _) hx
        · rcases h2 with ⟨hy, _⟩ | ⟨b', c, hb', hc, hbc⟩
          · exact absurd (hb ▸ collapse_preCollapseEmb_mem r σ b) hy
          · have hbb' : b = b' := (preCollapseEmb r σ).injective (hb.trans hb'.symm)
            subst hbb'
            exact Or.inr ⟨a, c, ha, hc, hab.trans hbc⟩ }

private noncomputable instance {m : ℕ} (r : Fin m) (σ : _root_.NoncrossingPartition m)
    (τ : _root_.NoncrossingPartition ((σ.block r).card + 1)) :
    DecidableRel (spliceRel r σ τ).r :=
  fun x y => show Decidable
    ((collapse r x ∉ σ.block r ∧ σ.block (collapse r x) = σ.block (collapse r y)) ∨
      ∃ a b : Fin ((σ.block r).card + 1),
        preCollapseEmb r σ a = x ∧ preCollapseEmb r σ b = y ∧ τ.block a = τ.block b) from
    inferInstance

private noncomputable def spliceNC {m : ℕ} (r : Fin m) (σ : _root_.NoncrossingPartition m)
    (τ : _root_.NoncrossingPartition ((σ.block r).card + 1)) :
    _root_.NoncrossingPartition (m + 1) :=
  ⟨Finpartition.ofSetoid (spliceRel r σ τ), by
    intro ⟨a, b, c, d, hab, hbc, hcd, hac, hbd, hne⟩
    rw [ofSetoid_part_eq_iff] at hac hbd
    rw [ne_eq, ofSetoid_part_eq_iff] at hne
    have himp : ∀ u v : Fin (m + 1), (spliceRel r σ τ).r u v →
        σ.block (collapse r u) = σ.block (collapse r v) := by
      intro u v huv
      rcases huv with ⟨_, h⟩ | ⟨a', b', ha', hb', _⟩
      · exact h
      · have huW : collapse r u ∈ σ.block r := ha' ▸ collapse_preCollapseEmb_mem r σ a'
        have hvW : collapse r v ∈ σ.block r := hb' ▸ collapse_preCollapseEmb_mem r σ b'
        change σ.val.part (collapse r u) = σ.val.part (collapse r v)
        rw [σ.val.part_eq_of_mem (block_mem_parts σ r) huW,
          σ.val.part_eq_of_mem (block_mem_parts σ r) hvW]
    by_cases hsame : σ.block (collapse r a) = σ.block (collapse r b)
    · have haW : collapse r a ∈ σ.block r := by
        by_contra hnot
        exact hne (Or.inl ⟨hnot, hsame⟩)
      have hbW : collapse r b ∈ σ.block r := by
        have haeq : σ.block (collapse r a) = σ.block r :=
          σ.val.part_eq_of_mem (block_mem_parts σ r) haW
        rw [← haeq, hsame]; exact mem_block_self σ _
      rcases hac with ⟨ha_not, _⟩ | ⟨a', c', ha', hc', htac⟩
      · exact absurd haW ha_not
      · rcases hbd with ⟨hb_not, _⟩ | ⟨b', d', hb', hd', htbd⟩
        · exact absurd hbW hb_not
        · have hab' : a' < b' := (preCollapseEmb r σ).lt_iff_lt.mp (by rw [ha', hb']; exact hab)
          have hbc' : b' < c' := (preCollapseEmb r σ).lt_iff_lt.mp (by rw [hb', hc']; exact hbc)
          have hcd' : c' < d' := (preCollapseEmb r σ).lt_iff_lt.mp (by rw [hc', hd']; exact hcd)
          have hne' : τ.block a' ≠ τ.block b' := fun he =>
            hne (Or.inr ⟨a', b', ha', hb', he⟩)
          exact τ.property ⟨a', b', c', d', hab', hbc', hcd', htac, htbd, hne'⟩
    · have hsc_ac : σ.block (collapse r a) = σ.block (collapse r c) := himp a c hac
      have hsc_bd : σ.block (collapse r b) = σ.block (collapse r d) := himp b d hbd
      have hstrict : ∀ u v : Fin (m + 1), u < v →
          σ.block (collapse r u) ≠ σ.block (collapse r v) → collapse r u < collapse r v :=
        fun u v huv hneq => lt_of_le_of_ne (collapse_mono r huv.le) fun he =>
          hneq (by rw [he])
      exact σ.property ⟨collapse r a, collapse r b, collapse r c, collapse r d,
        hstrict a b hab hsame,
        hstrict b c hbc (fun h => hsame (hsc_ac.trans h.symm)),
        hstrict c d hcd (fun h => hsame (hsc_ac.trans (h.trans hsc_bd.symm))),
        hsc_ac, hsc_bd, hsame⟩⟩

private lemma mergeAdj_spliceNC {m : ℕ} (r : Fin m) (σ : _root_.NoncrossingPartition m)
    (j₀ : Fin (σ.block r).card) (hj₀ : (σ.block r).orderEmbOfFin rfl j₀ = r)
    (τ : _root_.NoncrossingPartition ((σ.block r).card + 1)) (hτ : mergeAdj j₀ τ = ⊤) :
    mergeAdj r (spliceNC r σ τ) = σ := by
  obtain ⟨heP0, heP1, _⟩ := preCollapse_orderEmb_apply r (mem_block_self σ r) j₀ hj₀
  change preCollapseEmb r σ j₀.castSucc = r.castSucc at heP0
  change preCollapseEmb r σ j₀.succ = r.succ at heP1
  have hsp_eq : ∀ u v : Fin (m + 1),
      (spliceNC r σ τ).block u = (spliceNC r σ τ).block v ↔ (spliceRel r σ τ).r u v :=
    fun u v => ofSetoid_part_eq_iff (spliceRel r σ τ) u v
  have hrel_iff : ∀ u v : Fin (m + 1),
      (mergeSetoid r (spliceNC r σ τ)).r u v ↔
        σ.block (collapse r u) = σ.block (collapse r v) := by
    intro u v
    constructor
    · intro h
      have hsp_imp : ∀ x y, (spliceNC r σ τ).block x = (spliceNC r σ τ).block y →
          σ.block (collapse r x) = σ.block (collapse r y) := by
        intro x y hxy
        rcases (hsp_eq x y).mp hxy with ⟨_, h'⟩ | ⟨a, b, ha, hb, _⟩
        · exact h'
        · have hxW : collapse r x ∈ σ.block r := ha ▸ collapse_preCollapseEmb_mem r σ a
          have hyW : collapse r y ∈ σ.block r := hb ▸ collapse_preCollapseEmb_mem r σ b
          change σ.val.part (collapse r x) = σ.val.part (collapse r y)
          rw [σ.val.part_eq_of_mem (block_mem_parts σ r) hxW,
            σ.val.part_eq_of_mem (block_mem_parts σ r) hyW]
      rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hsp_imp u v h
      · rw [hsp_imp u r.castSucc h1, hsp_imp v r.succ h2, collapse_castSucc, collapse_succ]
      · rw [hsp_imp u r.succ h1, hsp_imp v r.castSucc h2, collapse_succ, collapse_castSucc]
    · intro huv
      by_cases huW : collapse r u ∈ σ.block r
      · have hvW : collapse r v ∈ σ.block r := by
          have : σ.block (collapse r u) = σ.block r :=
            σ.val.part_eq_of_mem (block_mem_parts σ r) huW
          rw [← this, huv]; exact mem_block_self σ _
        obtain ⟨a, ha⟩ := mem_range_preCollapseEmb_of_mem r σ huW
        obtain ⟨b, hb⟩ := mem_range_preCollapseEmb_of_mem r σ hvW
        have hmem_a := mem_block_mergeAdj_eq_top j₀ hτ a
        have hmem_b := mem_block_mergeAdj_eq_top j₀ hτ b
        have ha_sp : (spliceNC r σ τ).block u = (spliceNC r σ τ).block r.castSucc ∨
            (spliceNC r σ τ).block u = (spliceNC r σ τ).block r.succ := by
          rcases hmem_a with h | h
          · exact Or.inl ((hsp_eq u r.castSucc).mpr (Or.inr ⟨a, j₀.castSucc, ha, heP0, h⟩))
          · exact Or.inr ((hsp_eq u r.succ).mpr (Or.inr ⟨a, j₀.succ, ha, heP1, h⟩))
        have hb_sp : (spliceNC r σ τ).block v = (spliceNC r σ τ).block r.castSucc ∨
            (spliceNC r σ τ).block v = (spliceNC r σ τ).block r.succ := by
          rcases hmem_b with h | h
          · exact Or.inl ((hsp_eq v r.castSucc).mpr (Or.inr ⟨b, j₀.castSucc, hb, heP0, h⟩))
          · exact Or.inr ((hsp_eq v r.succ).mpr (Or.inr ⟨b, j₀.succ, hb, heP1, h⟩))
        rcases ha_sp with ha' | ha' <;> rcases hb_sp with hb' | hb'
        · exact Or.inl (ha'.trans hb'.symm)
        · exact Or.inr (Or.inl ⟨ha', hb'⟩)
        · exact Or.inr (Or.inr ⟨ha', hb'⟩)
        · exact Or.inl (ha'.trans hb'.symm)
      · exact Or.inl ((hsp_eq u v).mpr (Or.inl ⟨huW, huv⟩))
  have hpart_eq : ∀ i : Fin m, (mergeAdj r (spliceNC r σ τ)).block i = σ.block i := fun i => by
    ext j
    have h1 : j ∈ (mergeAdj r (spliceNC r σ τ)).block i ↔
        (mergeAdj r (spliceNC r σ τ)).block i = (mergeAdj r (spliceNC r σ τ)).block j :=
      ⟨fun h => (Finpartition.part_eq_of_mem _ (block_mem_parts _ i) h).symm,
       fun h => h ▸ mem_block_self _ j⟩
    have h2 : j ∈ σ.block i ↔ σ.block i = σ.block j :=
      ⟨fun h => (Finpartition.part_eq_of_mem _ (block_mem_parts σ i) h).symm,
       fun h => h ▸ mem_block_self σ j⟩
    rw [h1, h2, mergeAdj_block_eq_iff, hrel_iff, collapse_succAbove, collapse_succAbove]
  ext V
  constructor
  · intro hV
    obtain ⟨i, hi⟩ := (mergeAdj r (spliceNC r σ τ)).val.nonempty_of_mem_parts hV
    have hVeq : V = (mergeAdj r (spliceNC r σ τ)).block i :=
      (Finpartition.part_eq_of_mem _ hV hi).symm
    rw [hVeq, hpart_eq i]
    exact block_mem_parts σ i
  · intro hV
    obtain ⟨i, hi⟩ := σ.val.nonempty_of_mem_parts hV
    have hVeq : V = σ.block i := (Finpartition.part_eq_of_mem _ hV hi).symm
    rw [hVeq, ← hpart_eq i]
    exact block_mem_parts _ i

private lemma comapNC_spliceNC {m : ℕ} (r : Fin m) (σ : _root_.NoncrossingPartition m)
    (τ : _root_.NoncrossingPartition ((σ.block r).card + 1)) :
    comapNC (preCollapseEmb r σ) (preCollapseEmb r σ).strictMono (spliceNC r σ τ) = τ := by
  have hpart_eq : ∀ a : Fin ((σ.block r).card + 1),
      (comapNC (preCollapseEmb r σ) (preCollapseEmb r σ).strictMono
        (spliceNC r σ τ)).block a = τ.block a := fun a => by
    ext b
    have h1 : b ∈ (comapNC (preCollapseEmb r σ) (preCollapseEmb r σ).strictMono
          (spliceNC r σ τ)).block a ↔
        (comapNC (preCollapseEmb r σ) (preCollapseEmb r σ).strictMono
          (spliceNC r σ τ)).block a =
        (comapNC (preCollapseEmb r σ) (preCollapseEmb r σ).strictMono
          (spliceNC r σ τ)).block b :=
      ⟨fun h => (Finpartition.part_eq_of_mem _ (block_mem_parts _ a) h).symm,
       fun h => h ▸ mem_block_self _ b⟩
    have h2 : b ∈ τ.block a ↔ τ.block a = τ.block b :=
      ⟨fun h => (Finpartition.part_eq_of_mem _ (block_mem_parts τ a) h).symm,
       fun h => h ▸ mem_block_self τ b⟩
    rw [h1, h2, comapNC_block_eq_iff]
    change (Finpartition.ofSetoid (spliceRel r σ τ)).part (preCollapseEmb r σ a) =
      (Finpartition.ofSetoid (spliceRel r σ τ)).part (preCollapseEmb r σ b) ↔
      τ.block a = τ.block b
    rw [ofSetoid_part_eq_iff]
    constructor
    · rintro (⟨hnot, _⟩ | ⟨a', b', ha', hb', hab⟩)
      · exact absurd (collapse_preCollapseEmb_mem r σ a) hnot
      · have ha : a' = a := (preCollapseEmb r σ).injective ha'
        have hb : b' = b := (preCollapseEmb r σ).injective hb'
        subst ha; subst hb; exact hab
    · intro hab
      exact Or.inr ⟨a, b, rfl, rfl, hab⟩
  ext V
  constructor
  · intro hV
    obtain ⟨a, ha⟩ := (comapNC (preCollapseEmb r σ) (preCollapseEmb r σ).strictMono
      (spliceNC r σ τ)).val.nonempty_of_mem_parts hV
    have hVeq : V = (comapNC (preCollapseEmb r σ) (preCollapseEmb r σ).strictMono
        (spliceNC r σ τ)).block a :=
      (Finpartition.part_eq_of_mem _ hV ha).symm
    rw [hVeq, hpart_eq a]
    exact block_mem_parts τ a
  · intro hV
    obtain ⟨a, ha⟩ := τ.val.nonempty_of_mem_parts hV
    have hVeq : V = τ.block a := (Finpartition.part_eq_of_mem _ hV ha).symm
    rw [hVeq, ← hpart_eq a]
    exact block_mem_parts _ a

private lemma spliceNC_comapNC {m : ℕ} (r : Fin m) (σ : _root_.NoncrossingPartition m)
    {π : _root_.NoncrossingPartition (m + 1)} (hπ : mergeAdj r π = σ) :
    spliceNC r σ (comapNC (preCollapseEmb r σ) (preCollapseEmb r σ).strictMono π) = π := by
  let τ := comapNC (preCollapseEmb r σ) (preCollapseEmb r σ).strictMono π
  have hrel_iff : ∀ x y : Fin (m + 1), (spliceRel r σ τ).r x y ↔ π.block x = π.block y := by
    intro x y
    constructor
    · rintro (⟨hx_not, hxy⟩ | ⟨a, b, ha, hb, hab⟩)
      · have hmerge : (mergeSetoid r π).r x y := by
          rw [← mergeAdj_block_collapse_iff, hπ]
          exact hxy
        have hx_ne0 : π.block x ≠ π.block r.castSucc := fun h => hx_not <| by
          have h1 : (mergeAdj r π).block (collapse r x) =
              (mergeAdj r π).block (collapse r r.castSucc) :=
            (mergeAdj_block_collapse_iff r π x r.castSucc).mpr (Or.inl h)
          rw [collapse_castSucc, hπ] at h1
          rw [← h1]; exact mem_block_self σ _
        have hx_ne1 : π.block x ≠ π.block r.succ := fun h => hx_not <| by
          have h1 : (mergeAdj r π).block (collapse r x) =
              (mergeAdj r π).block (collapse r r.succ) :=
            (mergeAdj_block_collapse_iff r π x r.succ).mpr (Or.inl h)
          rw [collapse_succ, hπ] at h1
          rw [← h1]; exact mem_block_self σ _
        rcases hmerge with h | ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exact absurd h hx_ne0
        · exact absurd h hx_ne1
      · have := (comapNC_block_eq_iff (preCollapseEmb r σ)
          (preCollapseEmb r σ).strictMono π a b).mp hab
        rwa [ha, hb] at this
    · intro hxy
      by_cases hxW : collapse r x ∈ σ.block r
      · have hmerge : σ.block (collapse r x) = σ.block (collapse r y) := by
          rw [← hπ, mergeAdj_block_collapse_iff]
          exact Or.inl hxy
        have hyW : collapse r y ∈ σ.block r := by
          have : σ.block (collapse r x) = σ.block r :=
            σ.val.part_eq_of_mem (block_mem_parts σ r) hxW
          rw [← this, hmerge]; exact mem_block_self σ _
        obtain ⟨a, ha⟩ := mem_range_preCollapseEmb_of_mem r σ hxW
        obtain ⟨b, hb⟩ := mem_range_preCollapseEmb_of_mem r σ hyW
        refine Or.inr ⟨a, b, ha, hb, ?_⟩
        rw [comapNC_block_eq_iff, ha, hb]
        exact hxy
      · refine Or.inl ⟨hxW, ?_⟩
        rw [← hπ, mergeAdj_block_collapse_iff]
        exact Or.inl hxy
  have hpart_eq : ∀ x : Fin (m + 1), (spliceNC r σ τ).block x = π.block x := fun x => by
    ext y
    have h1 : y ∈ (spliceNC r σ τ).block x ↔ (spliceNC r σ τ).block x = (spliceNC r σ τ).block y :=
      ⟨fun h => (Finpartition.part_eq_of_mem _ (block_mem_parts _ x) h).symm,
       fun h => h ▸ mem_block_self _ y⟩
    have h2 : y ∈ π.block x ↔ π.block x = π.block y :=
      ⟨fun h => (Finpartition.part_eq_of_mem _ (block_mem_parts π x) h).symm,
       fun h => h ▸ mem_block_self π y⟩
    rw [h1, h2]
    change (Finpartition.ofSetoid (spliceRel r σ τ)).part x =
      (Finpartition.ofSetoid (spliceRel r σ τ)).part y ↔ π.block x = π.block y
    rw [ofSetoid_part_eq_iff, hrel_iff]
  ext V
  change V ∈ (spliceNC r σ τ).val.parts ↔ V ∈ π.val.parts
  constructor
  · intro hV
    obtain ⟨x, hx⟩ := (spliceNC r σ τ).val.nonempty_of_mem_parts hV
    have hVeq : V = (spliceNC r σ τ).block x := (Finpartition.part_eq_of_mem _ hV hx).symm
    rw [hVeq, hpart_eq x]
    exact block_mem_parts π x
  · intro hV
    obtain ⟨x, hx⟩ := π.val.nonempty_of_mem_parts hV
    have hVeq : V = π.block x := (Finpartition.part_eq_of_mem _ hV hx).symm
    rw [hVeq, ← hpart_eq x]
    exact block_mem_parts _ x

private lemma mergeAdj_comapNC_eq_top {m : ℕ} (r : Fin m) (σ : _root_.NoncrossingPartition m)
    (j₀ : Fin (σ.block r).card) (hj₀ : (σ.block r).orderEmbOfFin rfl j₀ = r)
    {π : _root_.NoncrossingPartition (m + 1)} (hπ : mergeAdj r π = σ) :
    mergeAdj j₀ (comapNC (preCollapseEmb r σ) (preCollapseEmb r σ).strictMono π) = ⊤ := by
  obtain ⟨heP0, heP1, _⟩ := preCollapse_orderEmb_apply r (mem_block_self σ r) j₀ hj₀
  change preCollapseEmb r σ j₀.castSucc = r.castSucc at heP0
  change preCollapseEmb r σ j₀.succ = r.succ at heP1
  let τ := comapNC (preCollapseEmb r σ) (preCollapseEmb r σ).strictMono π
  refine eq_indiscrete_of_forall_block_eq_univ (mergeAdj j₀ τ) fun i => ?_
  ext k
  simp only [mem_univ, iff_true]
  suffices h : (mergeAdj j₀ τ).block i = (mergeAdj j₀ τ).block k by
    rw [h]; exact mem_block_self _ k
  rw [mergeAdj_block_eq_iff]
  have hmem : ∀ t : Fin ((σ.block r).card + 1),
      τ.block t = τ.block j₀.castSucc ∨ τ.block t = τ.block j₀.succ := by
    intro t
    have htW : collapse r (preCollapseEmb r σ t) ∈ σ.block r :=
      collapse_preCollapseEmb_mem r σ t
    have hmerge : (mergeAdj r π).block (collapse r (preCollapseEmb r σ t)) =
        (mergeAdj r π).block (collapse r r.castSucc) := by
      rw [hπ, collapse_castSucc]
      exact σ.val.part_eq_of_mem (block_mem_parts σ r) htW
    have hrel := (mergeAdj_block_collapse_iff r π (preCollapseEmb r σ t) r.castSucc).mp hmerge
    rcases hrel with h | ⟨h, _⟩ | ⟨h, _⟩
    · left
      rw [← heP0] at h
      exact (comapNC_block_eq_iff _ _ π t j₀.castSucc).mpr h
    · left
      rw [← heP0] at h
      exact (comapNC_block_eq_iff _ _ π t j₀.castSucc).mpr h
    · right
      rw [← heP1] at h
      exact (comapNC_block_eq_iff _ _ π t j₀.succ).mpr h
  rcases hmem (Fin.succAbove j₀.succ i) with hi | hi <;>
  rcases hmem (Fin.succAbove j₀.succ k) with hk | hk
  · exact Or.inl (hi.trans hk.symm)
  · exact Or.inr (Or.inl ⟨hi, hk⟩)
  · exact Or.inr (Or.inr ⟨hi, hk⟩)
  · exact Or.inl (hi.trans hk.symm)

private lemma spliceNC_parts {m : ℕ} (r : Fin m) (σ : _root_.NoncrossingPartition m)
    (τ : _root_.NoncrossingPartition ((σ.block r).card + 1)) :
    (spliceNC r σ τ).val.parts =
      ((σ.val.parts.erase (σ.block r)).map
          (Finset.mapEmbedding (Fin.succAboveEmb r.succ)).toEmbedding)
        ∪ (τ.val.parts.map
          (Finset.mapEmbedding (preCollapseEmb r σ).toEmbedding).toEmbedding) := by
  have hblk_out : ∀ i : Fin m, i ∉ σ.block r →
      (spliceNC r σ τ).block (Fin.succAbove r.succ i) =
        (σ.block i).map (Fin.succAboveEmb r.succ) := by
    intro i hi
    ext y
    change y ∈ (Finpartition.ofSetoid (spliceRel r σ τ)).part (Fin.succAbove r.succ i) ↔ _
    rw [Finpartition.mem_part_ofSetoid_iff_rel, mem_map]
    change ((collapse r (Fin.succAbove r.succ i) ∉ σ.block r ∧
        σ.block (collapse r (Fin.succAbove r.succ i)) = σ.block (collapse r y)) ∨
      ∃ a b : Fin ((σ.block r).card + 1),
        preCollapseEmb r σ a = Fin.succAbove r.succ i ∧
        preCollapseEmb r σ b = y ∧ τ.block a = τ.block b) ↔ _
    rw [collapse_succAbove]
    constructor
    · rintro (⟨_, hxy⟩ | ⟨a, _, ha, _, _⟩)
      · have hy_not : collapse r y ∉ σ.block r := fun hyW => hi <| by
          have : σ.block (collapse r y) = σ.block r :=
            σ.val.part_eq_of_mem (block_mem_parts σ r) hyW
          rw [← this, ← hxy]; exact mem_block_self σ i
        have hyne : y ≠ r.succ := fun h =>
          hy_not (by rw [h, collapse_succ]; exact mem_block_self σ r)
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hyne
        rw [collapse_succAbove] at hxy
        exact ⟨j, hxy ▸ mem_block_self σ j, rfl⟩
      · have hia : collapse r (Fin.succAbove r.succ i) ∈ σ.block r :=
          ha ▸ collapse_preCollapseEmb_mem r σ a
        rw [collapse_succAbove] at hia
        exact absurd hia hi
    · rintro ⟨j, hj, rfl⟩
      refine Or.inl ⟨hi, ?_⟩
      rw [Fin.succAboveEmb_apply, collapse_succAbove]
      exact (σ.val.part_eq_of_mem (block_mem_parts σ i) hj).symm
  have hblk_in : ∀ a : Fin ((σ.block r).card + 1),
      (spliceNC r σ τ).block (preCollapseEmb r σ a) =
        (τ.block a).map (preCollapseEmb r σ).toEmbedding := by
    intro a
    ext y
    change y ∈ (Finpartition.ofSetoid (spliceRel r σ τ)).part (preCollapseEmb r σ a) ↔ _
    rw [Finpartition.mem_part_ofSetoid_iff_rel, mem_map]
    change ((collapse r (preCollapseEmb r σ a) ∉ σ.block r ∧
        σ.block (collapse r (preCollapseEmb r σ a)) = σ.block (collapse r y)) ∨
      ∃ a' b : Fin ((σ.block r).card + 1),
        preCollapseEmb r σ a' = preCollapseEmb r σ a ∧
        preCollapseEmb r σ b = y ∧ τ.block a' = τ.block b) ↔ _
    constructor
    · rintro (⟨hnot, _⟩ | ⟨a', b, ha', hb, hab⟩)
      · exact absurd (collapse_preCollapseEmb_mem r σ a) hnot
      · have ha : a' = a := (preCollapseEmb r σ).injective ha'
        subst ha
        exact ⟨b, hab ▸ mem_block_self τ b, hb⟩
    · rintro ⟨b, hb, rfl⟩
      exact Or.inr ⟨a, b, rfl, rfl, (τ.val.part_eq_of_mem (block_mem_parts τ a) hb).symm⟩
  ext V
  simp only [mem_union, mem_map, mem_erase, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]
  constructor
  · intro hV
    obtain ⟨x, hx⟩ := (spliceNC r σ τ).val.nonempty_of_mem_parts hV
    have hVeq : V = (spliceNC r σ τ).block x := (Finpartition.part_eq_of_mem _ hV hx).symm
    by_cases hxW : collapse r x ∈ σ.block r
    · right
      obtain ⟨a, rfl⟩ := mem_range_preCollapseEmb_of_mem r σ hxW
      exact ⟨τ.block a, block_mem_parts τ a, by rw [hVeq, hblk_in a]⟩
    · left
      have hxne : x ≠ r.succ := fun h =>
        hxW (by rw [h, collapse_succ]; exact mem_block_self σ r)
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hxne
      rw [collapse_succAbove] at hxW
      have hne : σ.block i ≠ σ.block r := fun h => hxW (h ▸ mem_block_self σ i)
      exact ⟨σ.block i, ⟨hne, block_mem_parts σ i⟩, by rw [hVeq, hblk_out i hxW]⟩
  · rintro (⟨W, ⟨hWne, hWmem⟩, rfl⟩ | ⟨U, hUmem, rfl⟩)
    · obtain ⟨i, hi⟩ := σ.val.nonempty_of_mem_parts hWmem
      have hWeq : W = σ.block i := (σ.val.part_eq_of_mem hWmem hi).symm
      have hiW₀ : i ∉ σ.block r := fun h =>
        hWne (hWeq.trans (σ.val.part_eq_of_mem (block_mem_parts σ r) h))
      rw [hWeq, ← hblk_out i hiW₀]
      exact block_mem_parts _ _
    · obtain ⟨a, ha⟩ := τ.val.nonempty_of_mem_parts hUmem
      have hUeq : U = τ.block a := (τ.val.part_eq_of_mem hUmem ha).symm
      rw [hUeq, ← hblk_in a]
      exact block_mem_parts _ _

private lemma prod_spliceNC_cumulant (φ : A →ₗ[ℂ] ℂ) {m : ℕ} (r : Fin m)
    (x : Fin (m + 1) → A) (σ : _root_.NoncrossingPartition m)
    (τ : _root_.NoncrossingPartition ((σ.block r).card + 1)) :
    (∏ V ∈ (spliceNC r σ τ).val.parts, mvCumulant φ (restrictTuple x V)) =
      (∏ W ∈ σ.val.parts.erase (σ.block r), mvCumulant φ (restrictTuple (mergeTuple r x) W)) *
        (∏ U ∈ τ.val.parts, mvCumulant φ (restrictTuple (x ∘ preCollapseEmb r σ) U)) := by
  rw [spliceNC_parts r σ τ]
  have hdisj : Disjoint
      ((σ.val.parts.erase (σ.block r)).map
        (Finset.mapEmbedding (Fin.succAboveEmb r.succ)).toEmbedding)
      (τ.val.parts.map
        (Finset.mapEmbedding (preCollapseEmb r σ).toEmbedding).toEmbedding) := by
    rw [Finset.disjoint_left]
    intro V hV1 hV2
    rw [mem_map] at hV1 hV2
    obtain ⟨W, hW, rfl⟩ := hV1
    obtain ⟨U, hU, hWU⟩ := hV2
    obtain ⟨a, ha⟩ := τ.val.nonempty_of_mem_parts hU
    have hePa : preCollapseEmb r σ a ∈ W.map (Fin.succAboveEmb r.succ) := by
      have : preCollapseEmb r σ a ∈ U.map (preCollapseEmb r σ).toEmbedding :=
        mem_map.mpr ⟨a, ha, rfl⟩
      change preCollapseEmb r σ a ∈ (Finset.mapEmbedding (Fin.succAboveEmb r.succ)).toEmbedding W
      rw [← hWU]; exact this
    rw [mem_map] at hePa
    obtain ⟨i, hiW, hi_eq⟩ := hePa
    have hci : collapse r (preCollapseEmb r σ a) ∈ σ.block r :=
      collapse_preCollapseEmb_mem r σ a
    rw [← hi_eq, Fin.succAboveEmb_apply, collapse_succAbove] at hci
    have hWeq : W = σ.block r := by
      have h1 := σ.val.part_eq_of_mem (mem_erase.mp hW).2 hiW
      have h2 := σ.val.part_eq_of_mem (block_mem_parts σ r) hci
      exact h1.symm.trans h2
    exact (mem_erase.mp hW).1 hWeq
  rw [Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]
  congr 1
  · refine Finset.prod_congr rfl fun W hW => ?_
    have hrW : r ∉ W := fun hr =>
      (mem_erase.mp hW).1 (σ.val.part_eq_of_mem (mem_erase.mp hW).2 hr).symm
    change mvCumulant φ (restrictTuple x (W.map (Fin.succAboveOrderEmb r.succ).toEmbedding)) = _
    rw [mvCumulant_restrictTuple_map φ (Fin.succAboveOrderEmb r.succ) x W]
    refine mvCumulant_congr φ rfl fun k => ?_
    have hne : W.orderEmbOfFin rfl k ≠ r := fun h => hrW (h ▸ Finset.orderEmbOfFin_mem W rfl k)
    simp [restrictTuple, mergeTuple, hne]
  · refine Finset.prod_congr rfl fun U _ => ?_
    change mvCumulant φ (restrictTuple x (U.map (preCollapseEmb r σ).toEmbedding)) = _
    exact mvCumulant_restrictTuple_map φ (preCollapseEmb r σ) x U

/-- **One-step adjacent product formula for multivariate free cumulants.** -/
private lemma mvCumulant_mergeTuple (φ : A →ₗ[ℂ] ℂ) :
    ∀ {m : ℕ} (r : Fin m) (x : Fin (m + 1) → A),
      mvCumulant φ (mergeTuple r x) =
        ∑ π ∈ (univ : Finset (_root_.NoncrossingPartition (m + 1))).filter
            (fun π => mergeAdj r π = ⊤),
          ∏ V ∈ π.val.parts, mvCumulant φ (restrictTuple x V) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro r x
    have hm_pos : 0 < m := Fin.pos r
    have hmom_eq : mvMoment φ (mergeTuple r x) = mvMoment φ x := by
      simp only [mvMoment, prod_list_ofFn_mergeTuple]
    have h1 := mvMoment_eq_sum_mvCumulant φ hm_pos (mergeTuple r x)
    have h2 := mvMoment_eq_sum_mvCumulant φ (Nat.succ_pos m) x
    rw [hmom_eq, h2] at h1
    -- Group the RHS of `h1` by fibers `σ = mergeAdj r π`.
    rw [← Finset.sum_fiberwise_of_maps_to (g := mergeAdj r)
      (t := (univ : Finset (_root_.NoncrossingPartition m))) (fun _ _ => mem_univ _)] at h1
    rw [← add_sum_erase _ _ (mem_univ (⊤ : _root_.NoncrossingPartition m))] at h1
    conv_rhs at h1 => rw [← add_sum_erase _ _ (mem_univ (⊤ : _root_.NoncrossingPartition m))]
    have htop_lhs : ∏ V ∈ (⊤ : _root_.NoncrossingPartition m).val.parts,
        mvCumulant φ (restrictTuple (mergeTuple r x) V) = mvCumulant φ (mergeTuple r x) := by
      change ∏ V ∈ (indiscrete m).val.parts, mvCumulant φ (restrictTuple (mergeTuple r x) V) = _
      rw [indiscrete_parts_pos hm_pos, prod_singleton, restrictTuple_univ_cumulant]
    -- Show every fiber `σ ≠ ⊤` matches its single product term by IH!
    have hfibers :
        ∑ σ ∈ (univ : Finset (_root_.NoncrossingPartition m)).erase ⊤,
          ∏ V ∈ σ.val.parts, mvCumulant φ (restrictTuple (mergeTuple r x) V) =
        ∑ σ ∈ (univ : Finset (_root_.NoncrossingPartition m)).erase ⊤,
          ∑ π ∈ univ.filter (fun π : _root_.NoncrossingPartition (m + 1) => mergeAdj r π = σ),
            ∏ V ∈ π.val.parts, mvCumulant φ (restrictTuple x V) := by
      refine Finset.sum_congr rfl fun σ hσ => ?_
      have hW₀_mem : σ.block r ∈ σ.val.parts := block_mem_parts σ r
      have hW₀_lt : (σ.block r).card < m :=
        card_lt_of_mem_parts_of_ne_top (ne_of_mem_erase hσ) hW₀_mem
      have hrW₀ : r ∈ σ.block r := mem_block_self σ r
      have hrange : r ∈ Set.range ((σ.block r).orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hrW₀
      obtain ⟨j₀, hj₀⟩ := hrange
      obtain ⟨heP0, heP1, heP_succ⟩ := preCollapse_orderEmb_apply r hrW₀ j₀ hj₀
      change preCollapseEmb r σ j₀.castSucc = r.castSucc at heP0
      change preCollapseEmb r σ j₀.succ = r.succ at heP1
      change ∀ i : Fin (σ.block r).card,
        preCollapseEmb r σ (Fin.succAbove j₀.succ i) =
          Fin.succAbove r.succ ((σ.block r).orderEmbOfFin rfl i) at heP_succ
      have hmt_eq : mergeTuple j₀ (x ∘ preCollapseEmb r σ) =
          restrictTuple (mergeTuple r x) (σ.block r) := by
        ext i
        by_cases hij : i = j₀
        · subst hij
          simp only [mergeTuple, ↓reduceIte, Function.comp_apply, restrictTuple, hj₀]
          rw [heP0, heP1]
        · have hne_r : (σ.block r).orderEmbOfFin rfl i ≠ r := fun h =>
            hij (((σ.block r).orderEmbOfFin rfl).injective (h.trans hj₀.symm))
          simp only [mergeTuple, hij, ↓reduceIte, Function.comp_apply, restrictTuple, hne_r]
          rw [heP_succ i]
      have hih := ih (σ.block r).card hW₀_lt j₀ (x ∘ preCollapseEmb r σ)
      rw [hmt_eq] at hih
      rw [← Finset.mul_prod_erase _ _ hW₀_mem, mul_comm, hih, Finset.mul_sum]
      refine (Finset.sum_bij
        (fun π _ => comapNC (preCollapseEmb r σ) (preCollapseEmb r σ).strictMono π)
        ?_ ?_ ?_ ?_).symm
      · intro π hπ
        exact mem_filter.mpr
          ⟨mem_univ _, mergeAdj_comapNC_eq_top r σ j₀ hj₀ (mem_filter.mp hπ).2⟩
      · intro π₁ hπ₁ π₂ hπ₂ heq
        calc π₁ = spliceNC r σ
              (comapNC (preCollapseEmb r σ) (preCollapseEmb r σ).strictMono π₁) :=
                (spliceNC_comapNC r σ (mem_filter.mp hπ₁).2).symm
          _ = spliceNC r σ
              (comapNC (preCollapseEmb r σ) (preCollapseEmb r σ).strictMono π₂) := by rw [heq]
          _ = π₂ := spliceNC_comapNC r σ (mem_filter.mp hπ₂).2
      · intro τ hτ
        refine ⟨spliceNC r σ τ,
          mem_filter.mpr ⟨mem_univ _, mergeAdj_spliceNC r σ j₀ hj₀ τ (mem_filter.mp hτ).2⟩,
          comapNC_spliceNC r σ τ⟩
      · intro π hπ
        have hπ_eq : π = spliceNC r σ
            (comapNC (preCollapseEmb r σ) (preCollapseEmb r σ).strictMono π) :=
          (spliceNC_comapNC r σ (mem_filter.mp hπ).2).symm
        conv_lhs => rw [hπ_eq]
        exact prod_spliceNC_cumulant φ r x σ
          (comapNC (preCollapseEmb r σ) (preCollapseEmb r σ).strictMono π)
    rw [htop_lhs, hfibers] at h1
    exact (add_right_cancel h1).symm

/-! ### Section 6: Vanishing of mixed cumulants and additivity of free cumulants -/

/-- **Vanishing of mixed free cumulants** (Anderson, Guionnet and Zeitouni, Theorem 5.3.15):
if `B` is a freely independent family of unital subalgebras, `n ≥ 2`, `xᵢ ∈ B (k i)`, and `k` is
not constant, then `mvCumulant φ x = 0`. -/
theorem mvCumulant_eq_zero_of_mixed {ι : Type*} (φ : A →ₗ[ℂ] ℂ) (hφ : φ 1 = 1)
    {B : ι → Subalgebra ℂ A} (hfree : IsFreelyIndependent φ hφ B) :
    ∀ {n : ℕ} (_hn : 2 ≤ n) (k : Fin n → ι) (x : Fin n → A),
      (∀ i, x i ∈ B (k i)) → (∃ i j, k i ≠ k j) → mvCumulant φ x = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn k x hx hmix
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hm_pos : 0 < m := by omega
    by_cases hadj : ∃ r : Fin m, k r.castSucc = k r.succ
    · -- Case 1: two adjacent indices agree; collapse them via `mvCumulant_mergeTuple`.
      obtain ⟨r, hr⟩ := hadj
      let k' : Fin m → ι := fun i => k (Fin.succAbove r.succ i)
      have hk_collapse : ∀ z : Fin (m + 1), k' (collapse r z) = k z := fun z => by
        dsimp only [k']
        rw [succAbove_collapse_eq]
        split_ifs with hz
        · subst hz; exact hr
        · rfl
      obtain ⟨i₁, i₂, hi₁₂⟩ := hmix
      have hmix' : ∃ a b : Fin m, k' a ≠ k' b :=
        ⟨collapse r i₁, collapse r i₂, by rwa [hk_collapse, hk_collapse]⟩
      have hm_ge2 : 2 ≤ m := by
        obtain ⟨a, b, hab⟩ := hmix'
        by_contra hlt
        have : a = b := by ext; omega
        exact hab (by rw [this])
      have hx' : ∀ i : Fin m, mergeTuple r x i ∈ B (k' i) := fun i => by
        by_cases hir : i = r
        · subst i
          have hkr : k' r = k r.castSucc := by
            dsimp only [k']
            rw [Fin.succAbove_of_castSucc_lt r.succ r (Fin.castSucc_lt_succ (i := r))]
          rw [hkr]
          simp only [mergeTuple, ↓reduceIte]
          exact Subalgebra.mul_mem _ (hx r.castSucc) (hr ▸ hx r.succ)
        · simp only [mergeTuple, hir, ↓reduceIte]
          exact hx (Fin.succAbove r.succ i)
      have hlhs : mvCumulant φ (mergeTuple r x) = 0 :=
        ih m (Nat.lt_succ_self m) hm_ge2 k' (mergeTuple r x) hx' hmix'
      have hprod := mvCumulant_mergeTuple φ r x
      rw [hlhs] at hprod
      have htop_mem : (⊤ : _root_.NoncrossingPartition (m + 1)) ∈
          (univ : Finset (_root_.NoncrossingPartition (m + 1))).filter
            (fun π => mergeAdj r π = ⊤) :=
        mem_filter.mpr ⟨mem_univ _, mergeAdj_top r⟩
      rw [← add_sum_erase _ _ htop_mem] at hprod
      have htop_val : ∏ V ∈ (⊤ : _root_.NoncrossingPartition (m + 1)).val.parts,
          mvCumulant φ (restrictTuple x V) = mvCumulant φ x := by
        change ∏ V ∈ (indiscrete (m + 1)).val.parts, mvCumulant φ (restrictTuple x V) = _
        rw [indiscrete_parts_pos (Nat.succ_pos m), prod_singleton, restrictTuple_univ_cumulant]
      have hrest_zero :
          ∑ π ∈ ((univ : Finset (_root_.NoncrossingPartition (m + 1))).filter
              (fun π => mergeAdj r π = ⊤)).erase ⊤,
            ∏ V ∈ π.val.parts, mvCumulant φ (restrictTuple x V) = 0 := by
        refine sum_eq_zero fun π hπ => ?_
        have hπne : π ≠ ⊤ := (mem_erase.mp hπ).1
        have hπtop : mergeAdj r π = ⊤ := (mem_filter.mp (mem_erase.mp hπ).2).2
        have hex_diff : ∃ j : Fin (m + 1), k j ≠ k r.castSucc := by
          by_cases h1 : k i₁ = k r.castSucc
          · exact ⟨i₂, fun h2 => hi₁₂ (h1.trans h2.symm)⟩
          · exact ⟨i₁, h1⟩
        obtain ⟨j, hj⟩ := hex_diff
        let V := π.block j
        have hV_mem : V ∈ π.val.parts := block_mem_parts π j
        have hV_lt : V.card < m + 1 := card_lt_of_mem_parts_of_ne_top hπne hV_mem
        have hj_mem : j ∈ V := mem_block_self π j
        have hex_other : ∃ p ∈ V, k p ≠ k j := by
          rcases mem_block_mergeAdj_eq_top r hπtop j with h | h
          · exact ⟨r.castSucc, show r.castSucc ∈ π.block j from h ▸ mem_block_self π r.castSucc,
              hj.symm⟩
          · exact ⟨r.succ, show r.succ ∈ π.block j from h ▸ mem_block_self π r.succ,
              by rw [← hr]; exact hj.symm⟩
        obtain ⟨p, hp_mem, hpj⟩ := hex_other
        have hrange_j : j ∈ Set.range (V.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hj_mem
        have hrange_p : p ∈ Set.range (V.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hp_mem
        obtain ⟨aj, haj⟩ := hrange_j
        obtain ⟨ap, hap⟩ := hrange_p
        have hV_ge2 : 2 ≤ V.card := by
          have hne_ap_aj : ap ≠ aj := fun h => hpj (by rw [← hap, ← haj, h])
          have hcard := Fintype.one_lt_card_iff.mpr ⟨ap, aj, hne_ap_aj⟩
          rw [Fintype.card_fin] at hcard
          omega
        refine prod_eq_zero hV_mem ?_
        exact ih V.card hV_lt hV_ge2 (fun t => k (V.orderEmbOfFin rfl t)) (restrictTuple x V)
          (fun t => hx (V.orderEmbOfFin rfl t))
          ⟨ap, aj, by simpa [hap, haj] using hpj⟩
      rw [htop_val, hrest_zero, add_zero] at hprod
      exact hprod.symm
    · -- Case 2: strictly alternating indices; center all entries and use interval blocks.
      push Not at hadj
      rw [← mvCumulant_center φ hφ hn x]
      let x₀ : Fin (m + 1) → A := fun i => x i - φ (x i) • 1
      have hx₀_mem : ∀ i, x₀ i ∈ B (k i) := fun i =>
        Subalgebra.sub_mem _ (hx i)
          (by rw [← Algebra.algebraMap_eq_smul_one]; exact Subalgebra.algebraMap_mem _ _)
      have hx₀_cent : ∀ i, φ (x₀ i) = 0 := fun i => by
        simp [x₀, map_sub, map_smul, hφ]
      have hmom_zero : mvMoment φ x₀ = 0 := hfree m k x₀ hadj hx₀_mem hx₀_cent
      rw [mvCumulant, hmom_zero, zero_sub]
      suffices hsum :
          ∑ π ∈ (univ : Finset (_root_.NoncrossingPartition (m + 1))).erase ⊤,
            ∏ V ∈ π.val.parts,
              (if _h : V.card < m + 1 then mvCumulant φ (restrictTuple x₀ V) else 0) = 0 by
        rw [hsum, neg_zero]
      refine sum_eq_zero fun π hπ => ?_
      obtain ⟨V, hV_mem, hV_int⟩ := exists_interval_block (Nat.succ_pos m) π
      have hV_lt : V.card < m + 1 := card_lt_of_mem_parts_of_ne_top (ne_of_mem_erase hπ) hV_mem
      have hV_ne : V.Nonempty := π.val.nonempty_of_mem_parts hV_mem
      refine prod_eq_zero hV_mem ?_
      rw [dite_eq_left hV_lt]
      by_cases hV1 : V.card = 1
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hV1
        subst ha
        rw [mvCumulant_singleton, hx₀_cent a]
      · have hV_ge2 : 2 ≤ V.card := by
          have := Finset.card_pos.mpr hV_ne
          omega
        let a := V.min' hV_ne
        let b := V.max' hV_ne
        have hab : a < b := by
          by_contra hle
          push Not at hle
          have hsub : V ⊆ {a} := fun y hy => by
            rw [mem_singleton]
            exact le_antisymm (le_trans (Finset.le_max' V y hy) hle) (Finset.min'_le V y hy)
          have hcard_le : V.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
          omega
        let r : Fin m := ⟨(a : ℕ), by omega⟩
        have hra : r.castSucc = a := Fin.ext rfl
        have hr_mem : r.succ ∈ V := hV_int a (Finset.min'_mem V hV_ne) b (Finset.max'_mem V hV_ne)
          r.succ (show (a : ℕ) ≤ (a : ℕ) + 1 from Nat.le_succ _)
          (show (a : ℕ) + 1 ≤ (b : ℕ) from Nat.succ_le_of_lt hab)
        have hrange1 : r.castSucc ∈ Set.range (V.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin, hra]; exact Finset.min'_mem V hV_ne
        have hrange2 : r.succ ∈ Set.range (V.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hr_mem
        obtain ⟨t₁, ht₁⟩ := hrange1
        obtain ⟨t₂, ht₂⟩ := hrange2
        exact ih V.card hV_lt hV_ge2 (fun t => k (V.orderEmbOfFin rfl t)) (restrictTuple x₀ V)
          (fun t => hx₀_mem (V.orderEmbOfFin rfl t))
          ⟨t₁, t₂, by simpa [ht₁, ht₂] using hadj r⟩

/-- **Free cumulants are additive for free variables** (Anderson, Guionnet and Zeitouni,
Lemma 5.3.21). -/
theorem freeCumulant_add_of_areFree (φ : A →ₗ[ℂ] ℂ) (hφ : φ 1 = 1) (a b : A)
    (hfree : AreFree φ hφ ![a, b]) {n : ℕ} (hn : 1 ≤ n) :
    freeCumulant (fun k => φ ((a + b) ^ k)) n =
      freeCumulant (fun k => φ (a ^ k)) n + freeCumulant (fun k => φ (b ^ k)) n := by
  by_cases hn1 : n = 1
  · subst hn1
    simp [freeCumulant_one, map_add]
  have hn2 : 2 ≤ n := by omega
  rw [← mvCumulant_const φ (a + b) n, ← mvCumulant_const φ a n, ← mvCumulant_const φ b n]
  rw [mvCumulant_add_expand φ (fun _ : Fin n => a) (fun _ : Fin n => b)]
  let ε₀ : Fin n → Fin 2 := fun _ => 0
  let ε₁ : Fin n → Fin 2 := fun _ => 1
  have hne01 : ε₀ ≠ ε₁ := fun h => by
    have := congr_fun h ⟨0, by omega⟩
    simp [ε₀, ε₁] at this
  have h0_mem : ε₀ ∈ (Finset.univ : Finset (Fin n → Fin 2)) := mem_univ _
  have h1_mem : ε₁ ∈ (Finset.univ : Finset (Fin n → Fin 2)).erase ε₀ :=
    mem_erase.mpr ⟨hne01.symm, mem_univ _⟩
  rw [← add_sum_erase _ _ h0_mem, ← add_sum_erase _ _ h1_mem]
  have hrest :
      ∑ ε ∈ ((Finset.univ : Finset (Fin n → Fin 2)).erase ε₀).erase ε₁,
        mvCumulant φ (fun i => if ε i = 0 then a else b) = 0 := by
    refine sum_eq_zero fun ε hε => ?_
    have hne1 : ε ≠ ε₁ := (mem_erase.mp hε).1
    have hne0 : ε ≠ ε₀ := (mem_erase.mp (mem_erase.mp hε).2).1
    have hex0 : ∃ i : Fin n, ε i = 0 := by
      by_contra hall
      push Not at hall
      apply hne1
      funext i
      have hlt := (ε i).isLt
      have h0 : (ε i : ℕ) ≠ 0 := fun h => hall i (Fin.ext h)
      exact Fin.ext (show (ε i : ℕ) = 1 by omega)
    have hex1 : ∃ j : Fin n, ε j = 1 := by
      by_contra hall
      push Not at hall
      apply hne0
      funext i
      have hlt := (ε i).isLt
      have h1 : (ε i : ℕ) ≠ 1 := fun h => hall i (Fin.ext h)
      exact Fin.ext (show (ε i : ℕ) = 0 by omega)
    obtain ⟨i, hi⟩ := hex0
    obtain ⟨j, hj⟩ := hex1
    have hfun : (fun t : Fin n => if ε t = 0 then a else b) = fun t => ![a, b] (ε t) := by
      funext t
      by_cases ht : ε t = 0
      · simp [ht]
      · have hlt := (ε t).isLt
        have h0 : (ε t : ℕ) ≠ 0 := fun h => ht (Fin.ext h)
        have ht1 : ε t = 1 := Fin.ext (show (ε t : ℕ) = 1 by omega)
        simp [ht1]
    rw [hfun]
    exact mvCumulant_eq_zero_of_mixed φ hφ hfree hn2 ε (fun t => ![a, b] (ε t))
      (fun t => Algebra.subset_adjoin (Set.mem_singleton _))
      ⟨i, j, by rw [hi, hj]; decide⟩
  rw [hrest, add_zero]
  simp [ε₀, ε₁]

end MathlibExt.Probability.FreeProbability
