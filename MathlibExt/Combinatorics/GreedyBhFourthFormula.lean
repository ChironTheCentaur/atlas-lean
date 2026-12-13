/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.GreedyBhFourth
import Mathlib.Tactic.Linarith

/-!
# Exact formula for the fourth positive element of the greedy `B_h`-set

Proves `isFourthGreedyBh_fourthValue` (Nathanson and O'Bryant, *Journal of Integer Sequences* 27
(2024), Article 24.7.3, Theorem 1), combining the upper bound `isFourthGreedyBh_le_fourthValue`
and lower bound `fourthValue_le_of_isFourthGreedyBh` from `MathlibExt.Combinatorics.GreedyBhFourth`
with the first three greedy terms `1`, `h + 1`, `h² + h + 1` and existence of the fourth greedy
term via `Nat.find`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Combinatorics.GreedyBhFourthWanted

open AdditiveCombinatorics

private theorem sum_replicate_nat (k c : ℕ) : (List.replicate k c).sum = k * c := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih, Nat.succ_mul, add_comm]

private theorem sumNE_eq_sum (l : List ℕ) (hl : l ≠ []) : sumNE l hl = l.sum := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a t =>
    change t.foldl (· + ·) a = a + t.sum
    clear hl
    induction t generalizing a with
    | nil => simp
    | cons b t ih =>
      simp only [List.foldl_cons, List.sum_cons, ih]
      omega

private theorem count_mul_le_sum_and_sum_le {a M : ℕ} (l : List ℕ)
    (hl : ∀ x ∈ l, x = a ∨ x ≤ M) :
    l.count a * a ≤ l.sum ∧ l.sum ≤ l.count a * a + (l.length - l.count a) * M := by
  induction l with
  | nil => simp
  | cons x t ih =>
    have htl := ih (fun y hy => hl y (List.mem_cons_of_mem x hy))
    have hcl : t.count a ≤ t.length := List.count_le_length
    by_cases hxa : x = a
    · subst hxa
      simp only [List.count_cons_self, List.sum_cons, List.length_cons]
      have hsub : t.length + 1 - (t.count x + 1) = t.length - t.count x := by omega
      rw [hsub]
      constructor <;> nlinarith
    · have hxM : x ≤ M := (hl x (List.mem_cons_self ..)).resolve_left hxa
      have hne : (x == a) = false := beq_false_of_ne hxa
      simp only [List.count_cons, hne, Bool.false_eq_true, ↓reduceIte, add_zero, List.sum_cons,
        List.length_cons]
      have hsub : t.length + 1 - t.count a = (t.length - t.count a) + 1 := by omega
      rw [hsub]
      constructor <;> nlinarith

private theorem isBhSet_singleton_zero {h : ℕ} (hh : 0 < h) :
    IsBhSet ({0} : Set ℕ) h := by
  refine ⟨⟨0, rfl⟩, hh, ?_⟩
  intro l₁ l₂ hm₁ hm₂ hl₁ hl₂ _ _ _
  have h1 : l₁ = List.replicate h 0 := List.eq_replicate_iff.mpr ⟨hl₁, fun x hx => hm₁ x hx⟩
  have h2 : l₂ = List.replicate h 0 := List.eq_replicate_iff.mpr ⟨hl₂, fun x hx => hm₂ x hx⟩
  rw [h1, h2]

private theorem isBhSet_insert_of_gt_mul {h M a : ℕ} {S : Set ℕ}
    (hS : IsBhSet S h) (h0 : (0 : ℕ) ∈ S) (hM : ∀ x ∈ S, x ≤ M) (ha : h * M < a) :
    IsBhSet (insert a S) h := by
  have haS : a ∉ S := fun hmem => by have := hM a hmem; have := hS.2.1; nlinarith
  have ha0 : a ≠ 0 := by intro h0'; subst h0'; omega
  refine ⟨⟨0, Set.mem_insert_of_mem a h0⟩, hS.2.1, ?_⟩
  intro l₁ l₂ hm₁ hm₂ hl₁ hl₂ e₁ e₂ hsum
  rw [sumNE_eq_sum, sumNE_eq_sum] at hsum
  have hbound₁ := count_mul_le_sum_and_sum_le (a := a) (M := M) l₁ fun x hx => by
    rcases hm₁ x hx with rfl | hmem
    · exact Or.inl rfl
    · exact Or.inr (hM x hmem)
  have hbound₂ := count_mul_le_sum_and_sum_le (a := a) (M := M) l₂ fun x hx => by
    rcases hm₂ x hx with rfl | hmem
    · exact Or.inl rfl
    · exact Or.inr (hM x hmem)
  have hcnt : l₁.count a = l₂.count a := by
    have h1 : l₁.length - l₁.count a ≤ h := by omega
    have h2 : l₂.length - l₂.count a ≤ h := by omega
    have h1' : (l₁.length - l₁.count a) * M ≤ h * M := Nat.mul_le_mul_right M h1
    have h2' : (l₂.length - l₂.count a) * M ≤ h * M := Nat.mul_le_mul_right M h2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (l₁.count a + 1) * a ≤ l₂.count a * a := Nat.mul_le_mul_right a hlt
      nlinarith
    · have : (l₂.count a + 1) * a ≤ l₁.count a * a := Nat.mul_le_mul_right a hgt
      nlinarith
  let l₁' := l₁.filter (· != a) ++ List.replicate (l₁.count a) 0
  let l₂' := l₂.filter (· != a) ++ List.replicate (l₂.count a) 0
  have hfilter_len : ∀ l : List ℕ, (l.filter (· != a)).length + l.count a = l.length := by
    intro l
    induction l with
    | nil => simp
    | cons x t ih =>
      by_cases hxa : x = a
      · subst hxa; simp; omega
      · have hne : (x != a) = true := bne_iff_ne.mpr hxa
        have hbeq : (x == a) = false := beq_false_of_ne hxa
        simp [hne, List.count_cons, hbeq]; omega
  have hfilter_sum : ∀ l : List ℕ, (l.filter (· != a)).sum + l.count a * a = l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons x t ih =>
      by_cases hxa : x = a
      · subst hxa; simp [List.count_cons_self, List.sum_cons]; nlinarith
      · have hne : (x != a) = true := bne_iff_ne.mpr hxa
        have hbeq : (x == a) = false := beq_false_of_ne hxa
        simp [hne, List.count_cons, hbeq, List.sum_cons]; omega
  have hl₁'_len : l₁'.length = h := by
    simp only [l₁', List.length_append, List.length_replicate]
    have := hfilter_len l₁; omega
  have hl₂'_len : l₂'.length = h := by
    simp only [l₂', List.length_append, List.length_replicate]
    have := hfilter_len l₂; omega
  have hl₁'_mem : ∀ x ∈ l₁', x ∈ S := by
    intro x hx
    simp only [l₁', List.mem_append, List.mem_filter, bne_iff_ne, List.mem_replicate] at hx
    rcases hx with ⟨hmem, hne⟩ | ⟨_, rfl⟩
    · exact (hm₁ x hmem).resolve_left hne
    · exact h0
  have hl₂'_mem : ∀ x ∈ l₂', x ∈ S := by
    intro x hx
    simp only [l₂', List.mem_append, List.mem_filter, bne_iff_ne, List.mem_replicate] at hx
    rcases hx with ⟨hmem, hne⟩ | ⟨_, rfl⟩
    · exact (hm₂ x hmem).resolve_left hne
    · exact h0
  have hl₁'_ne : l₁' ≠ [] := by
    intro he; rw [he] at hl₁'_len; simp at hl₁'_len; have := hS.2.1; omega
  have hl₂'_ne : l₂' ≠ [] := by
    intro he; rw [he] at hl₂'_len; simp at hl₂'_len; have := hS.2.1; omega
  have hsum' : sumNE l₁' hl₁'_ne = sumNE l₂' hl₂'_ne := by
    rw [sumNE_eq_sum, sumNE_eq_sum]
    simp only [l₁', l₂', List.sum_append, sum_replicate_nat, mul_zero, add_zero]
    have hs1 := hfilter_sum l₁
    have hs2 := hfilter_sum l₂
    rw [hcnt] at hs1
    omega
  have hperm' : l₁'.Perm l₂' :=
    hS.2.2 l₁' l₂' hl₁'_mem hl₂'_mem hl₁'_len hl₂'_len hl₁'_ne hl₂'_ne hsum'
  rw [List.perm_iff_count]
  intro x
  by_cases hxa : x = a
  · rw [hxa, hcnt]
  · have hcount_filter : ∀ l : List ℕ, (l.filter (· != a)).count x = l.count x := by
      intro l
      induction l with
      | nil => simp
      | cons y t ih =>
        by_cases hya : y = a
        · subst hya
          have hxy : (y == x) = false := beq_false_of_ne (Ne.symm hxa)
          simp [List.count_cons, hxy, ih]
        · have hne : (y != a) = true := bne_iff_ne.mpr hya
          simp [hne, List.count_cons, ih]
    have hpx := hperm'.count_eq x
    simp only [l₁', l₂', List.count_append, hcount_filter, List.count_replicate, hcnt] at hpx
    omega

private theorem isNextGreedyBh_one {h : ℕ} (hh : 0 < h) :
    IsNextGreedyBh h ({0} : Set ℕ) 1 := by
  refine ⟨fun x hx => by simp at hx; omega, ?_, fun b hb hlt => by have := hb 0 rfl; omega⟩
  exact isBhSet_insert_of_gt_mul (M := 0) (isBhSet_singleton_zero hh) rfl
    (fun x hx => by simp at hx; omega) (by omega)

private theorem isNextGreedyBh_h_add_one {h : ℕ} (hh : 0 < h) :
    IsNextGreedyBh h ({0, 1} : Set ℕ) (h + 1) := by
  have h01 : IsBhSet ({0, 1} : Set ℕ) h := by
    simpa [Set.pair_comm] using (isNextGreedyBh_one hh).2.1
  refine ⟨fun x hx => by rcases hx with rfl | rfl <;> omega, ?_, ?_⟩
  · exact isBhSet_insert_of_gt_mul (M := 1) h01 (by simp)
      (fun x hx => by rcases hx with rfl | rfl <;> omega) (by omega)
  · intro b hb hlt hbh
    have hb0 : 0 < b := hb 0 (by simp)
    have hb1 : 1 < b := hb 1 (by simp)
    let l₁ := b :: List.replicate (h - 1) 0
    let l₂ := List.replicate b 1 ++ List.replicate (h - b) 0
    have hl₁_mem : ∀ x ∈ l₁, x ∈ insert b ({0, 1} : Set ℕ) := by
      intro x hx
      simp only [l₁, List.mem_cons, List.mem_replicate] at hx
      rcases hx with rfl | ⟨_, rfl⟩ <;> simp
    have hl₂_mem : ∀ x ∈ l₂, x ∈ insert b ({0, 1} : Set ℕ) := by
      intro x hx
      simp only [l₂, List.mem_append, List.mem_replicate] at hx
      rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
    have hl₁_len : l₁.length = h := by simp [l₁]; omega
    have hl₂_len : l₂.length = h := by simp [l₂]; omega
    have hl₁_ne : l₁ ≠ [] := by simp [l₁]
    have hl₂_ne : l₂ ≠ [] := by intro he; rw [he] at hl₂_len; simp at hl₂_len; omega
    have hsum : sumNE l₁ hl₁_ne = sumNE l₂ hl₂_ne := by
      rw [sumNE_eq_sum, sumNE_eq_sum]
      simp [l₁, l₂]
    have hperm := hbh.2.2 l₁ l₂ hl₁_mem hl₂_mem hl₁_len hl₂_len hl₁_ne hl₂_ne hsum
    have hmem : b ∈ l₂ := hperm.mem_iff.mp (by simp [l₁])
    simp only [l₂, List.mem_append, List.mem_replicate] at hmem
    omega

private theorem isNextGreedyBh_third {h : ℕ} (hh : 0 < h) :
    IsNextGreedyBh h ({0, 1, h + 1} : Set ℕ) (h ^ 2 + h + 1) := by
  have h012 : IsBhSet ({0, 1, h + 1} : Set ℕ) h := by
    have hprev := (isNextGreedyBh_h_add_one hh).2.1
    have hset : insert (h + 1) ({0, 1} : Set ℕ) = {0, 1, h + 1} := by ext x; simp; tauto
    rwa [hset] at hprev
  refine ⟨fun x hx => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> nlinarith, ?_, ?_⟩
  · exact isBhSet_insert_of_gt_mul (M := h + 1) h012 (by simp)
      (fun x hx => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl <;> omega)
      (by nlinarith)
  · intro b hb hlt hbh
    have hb2 : h + 1 < b := hb (h + 1) (by simp)
    let q := b / (h + 1)
    let r := b % (h + 1)
    have hdiv : b = q * (h + 1) + r := by
      have := Nat.div_add_mod b (h + 1)
      dsimp only [q, r]; linarith
    have hr_lt : r < h + 1 := Nat.mod_lt b (by omega)
    have hq_le : q ≤ h := by nlinarith
    by_cases hqr : q + r ≤ h
    · let l₁ := b :: List.replicate (h - 1) 0
      let l₂ := List.replicate r 1 ++ List.replicate q (h + 1) ++ List.replicate (h - (r + q)) 0
      have hl₁_mem : ∀ x ∈ l₁, x ∈ insert b ({0, 1, h + 1} : Set ℕ) := by
        intro x hx; simp only [l₁, List.mem_cons, List.mem_replicate] at hx
        rcases hx with rfl | ⟨_, rfl⟩ <;> simp
      have hl₂_mem : ∀ x ∈ l₂, x ∈ insert b ({0, 1, h + 1} : Set ℕ) := by
        intro x hx; simp only [l₂, List.mem_append, List.mem_replicate] at hx
        rcases hx with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> simp
      have hl₁_len : l₁.length = h := by simp [l₁]; omega
      have hl₂_len : l₂.length = h := by simp [l₂]; omega
      have hl₁_ne : l₁ ≠ [] := by simp [l₁]
      have hl₂_ne : l₂ ≠ [] := by intro he; rw [he] at hl₂_len; simp at hl₂_len; omega
      have hsum : sumNE l₁ hl₁_ne = sumNE l₂ hl₂_ne := by
        rw [sumNE_eq_sum, sumNE_eq_sum]
        simp only [l₁, l₂, List.sum_cons, List.sum_append, sum_replicate_nat,
          mul_zero, mul_one, add_zero]
        omega
      have hperm := hbh.2.2 l₁ l₂ hl₁_mem hl₂_mem hl₁_len hl₂_len hl₁_ne hl₂_ne hsum
      have hmem : b ∈ l₂ := hperm.mem_iff.mp (by simp [l₁])
      simp only [l₂, List.mem_append, List.mem_replicate] at hmem
      omega
    · have hq_lt : q < h := by
        by_contra hge
        have hqh : q = h := by omega
        have hr0 : r = 0 := by nlinarith
        omega
      let r' := h + 1 - r
      let q' := q + 1
      have h1r' : 1 + r' ≤ h := by omega
      have hq'le : q' ≤ h := by omega
      let l₁ := b :: List.replicate r' 1 ++ List.replicate (h - (1 + r')) 0
      let l₂ := List.replicate q' (h + 1) ++ List.replicate (h - q') 0
      have hl₁_mem : ∀ x ∈ l₁, x ∈ insert b ({0, 1, h + 1} : Set ℕ) := by
        intro x hx; simp only [l₁, List.cons_append, List.mem_cons, List.mem_append,
          List.mem_replicate] at hx
        rcases hx with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
      have hl₂_mem : ∀ x ∈ l₂, x ∈ insert b ({0, 1, h + 1} : Set ℕ) := by
        intro x hx; simp only [l₂, List.mem_append, List.mem_replicate] at hx
        rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
      have hl₁_len : l₁.length = h := by simp [l₁]; omega
      have hl₂_len : l₂.length = h := by simp [l₂]; omega
      have hl₁_ne : l₁ ≠ [] := by simp [l₁]
      have hl₂_ne : l₂ ≠ [] := by intro he; rw [he] at hl₂_len; simp at hl₂_len; omega
      have hsum : sumNE l₁ hl₁_ne = sumNE l₂ hl₂_ne := by
        rw [sumNE_eq_sum, sumNE_eq_sum]
        simp only [l₁, l₂, List.cons_append, List.sum_cons, List.sum_append, sum_replicate_nat,
          mul_zero, mul_one, add_zero]
        have hr' : r' + r = h + 1 := by dsimp only [r']; omega
        dsimp only [q']
        nlinarith
      have hperm := hbh.2.2 l₁ l₂ hl₁_mem hl₂_mem hl₁_len hl₂_len hl₁_ne hl₂_ne hsum
      have hmem : b ∈ l₂ := hperm.mem_iff.mp (by simp [l₁])
      simp only [l₂, List.mem_append, List.mem_replicate] at hmem
      omega

/-- **Formula for the fourth greedy $B_h$ term.** For every integer $h \ge 1$, the fourth positive
element $a_4(h)$ of the greedy $B_h$-set is $(h^3 + 3h^2 + 3h + 1)/2$ if $h$ is odd and
$(h^3 + 2h^2 + 3h + 2)/2$ if $h$ is even.

Source: Melvyn B. Nathanson and Kevin O'Bryant, "The Fourth Positive
Element in the Greedy `B_h`-Set", Theorem 1. -/
theorem isFourthGreedyBh_fourthValue
    (h : ℕ) (hh : 0 < h) :
    IsFourthGreedyBh h (fourthValue h) := by
  classical
  have h1 := isNextGreedyBh_one hh
  have h2 := isNextGreedyBh_h_add_one hh
  have h3 := isNextGreedyBh_third hh
  have hA : IsBhSet ({0, 1, h + 1, h ^ 2 + h + 1} : Set ℕ) h := by
    have h3' := h3.2.1
    have hset : insert (h ^ 2 + h + 1) ({0, 1, h + 1} : Set ℕ) = {0, 1, h + 1, h ^ 2 + h + 1} := by
      ext x; simp; tauto
    rwa [hset] at h3'
  let P : ℕ → Prop := fun a =>
    (∀ x ∈ ({0, 1, h + 1, h ^ 2 + h + 1} : Set ℕ), x < a) ∧
      IsBhSet (insert a ({0, 1, h + 1, h ^ 2 + h + 1} : Set ℕ)) h
  have hex : ∃ a, P a := by
    refine ⟨h * (h ^ 2 + h + 1) + 1, ?_, ?_⟩
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> nlinarith
    · exact isBhSet_insert_of_gt_mul (M := h ^ 2 + h + 1) hA (by simp)
        (fun x hx => by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> nlinarith)
        (by omega)
  let a := Nat.find hex
  have ha_spec : P a := Nat.find_spec hex
  have h4 : IsNextGreedyBh h ({0, 1, h + 1, h ^ 2 + h + 1} : Set ℕ) a :=
    ⟨ha_spec.1, ha_spec.2, fun b hb hlt hbh => Nat.find_min hex hlt ⟨hb, hbh⟩⟩
  have hfourth : IsFourthGreedyBh h a := ⟨h1, h2, h3, h4⟩
  have hle : a ≤ fourthValue h := isFourthGreedyBh_le_fourthValue h a hh hfourth
  have heq : a = fourthValue h := by
    by_cases hh1 : h = 1
    · subst hh1
      have hgt : 1 ^ 2 + 1 + 1 < a := ha_spec.1 (1 ^ 2 + 1 + 1) (by simp)
      have hfv : fourthValue 1 = 4 := by norm_num [fourthValue]
      omega
    · have hh2 : 2 ≤ h := by omega
      have hge : fourthValue h ≤ a := fourthValue_le_of_isFourthGreedyBh h a hh2 hfourth
      omega
  rwa [← heq]

end MathlibExt.Combinatorics.GreedyBhFourthWanted
