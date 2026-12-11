/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Sort
public import MathlibExt.Combinatorics.Additive.IrrationalStepProgressions
import Mathlib.Data.List.Pairwise

/-!
# Counting sums and differences of a listed set

For real numbers `x i`, this module gives the counting lemma used by the case analyses of small
sets: if every sum `x i + x j` equals a sum from a short list `R`, and the positive differences
along a list `L` are pairwise distinct, then there are at most as many sums as differences as soon
as `R` has at most `2 * L.length + 1` entries.
-/

@[expose] public section

namespace MetaMathlibExt

namespace SumDiffCount

open Finset Pointwise

/-- `AllNe d a l`: the value `d a` differs from `d b` for every `b` in `l`. Written out so that a
proof for an explicit list is a nested anonymous constructor. -/
def AllNe {α : Type*} (d : α → ℝ) (a : α) : List α → Prop
  | [] => True
  | b :: l => d a ≠ d b ∧ AllNe d a l

/-- `PairNe d l`: the values `d a` for `a` in `l` are pairwise distinct. -/
def PairNe {α : Type*} (d : α → ℝ) : List α → Prop
  | [] => True
  | a :: l => AllNe d a l ∧ PairNe d l

theorem pairwise_of_pairNe {α : Type*} (d : α → ℝ) :
    ∀ l : List α, PairNe d l → (l.map d).Nodup
  | [], _ => List.nodup_nil
  | a :: l, ⟨ha, hl⟩ => by
    refine List.nodup_cons.mpr ⟨?_, pairwise_of_pairNe d l hl⟩
    clear hl
    induction l with
    | nil => simp
    | cons b l ih =>
      obtain ⟨hab, hal⟩ := ha
      simp only [List.map_cons, List.mem_cons, not_or]
      exact ⟨hab, by simpa using ih hal⟩

/-- **Counting lemma.** Let `x : Fin n → ℝ`. Suppose every sum `x i + x j` with `i ≤ j` equals
`x r.1 + x r.2` for some `r ∈ R`, every pair in `L` is increasing, and the differences
`x b - x a` for `(a, b) ∈ L` are pairwise distinct and positive. If `R.length ≤ 2 * L.length + 1`,
then `A + A` has at most as many elements as `A - A`, where `A` is the image of `x`. -/
theorem card_add_le_card_sub_of_cert {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x)
    (R : List (Fin n × Fin n))
    (hR : ∀ i j : Fin n, i ≤ j → ∃ r ∈ R, x i + x j = x r.1 + x r.2)
    (L : List (Fin n × Fin n)) (hL : ∀ a ∈ L, a.1 < a.2)
    (hne : PairNe (fun a : Fin n × Fin n => x a.2 - x a.1) L)
    (hlen : R.length ≤ 2 * L.length + 1) :
    (univ.image x + univ.image x).card ≤ (univ.image x - univ.image x).card := by
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i₀⟩⟩
  · simp [univ_eq_empty]
  set A := univ.image x
  -- sums: every element of `A + A` is a sum from `R`
  have hsum : A + A ⊆ (R.map fun r => x r.1 + x r.2).toFinset := by
    intro v hv
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hv
    obtain ⟨i, -, rfl⟩ := mem_image.mp ha
    obtain ⟨j, -, rfl⟩ := mem_image.mp hb
    rcases le_total i j with h | h
    · obtain ⟨r, hr, e⟩ := hR i j h
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, hr, e.symm⟩)
    · obtain ⟨r, hr, e⟩ := hR j i h
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, hr, by linarith⟩)
  -- differences: `0`, the values along `L`, and their negatives
  let d : Fin n × Fin n → ℝ := fun a => x a.2 - x a.1
  have hpos : ∀ a ∈ L, 0 < d a := fun a ha => sub_pos.mpr (hx (hL a ha))
  have hnd := pairwise_of_pairNe d L hne
  let D := (L.map d).toFinset
  have hD : D.card = L.length := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  have hDn : (D.image Neg.neg).card = L.length := by
    rw [card_image_of_injective _ neg_injective, hD]
  have hdisj1 : Disjoint D (D.image Neg.neg) := by
    rw [disjoint_left]
    intro v hv hv'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    obtain ⟨w, hw, hwe⟩ := mem_image.mp hv'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
    have h1 := hpos a ha
    have h2 := hpos b hb
    linarith
  have hdisj2 : Disjoint (D ∪ D.image Neg.neg) {0} := by
    rw [disjoint_singleton_right, mem_union, not_or]
    constructor
    · intro hv
      obtain ⟨a, ha, h0⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
      exact (hpos a ha).ne' h0
    · intro hv
      obtain ⟨w, hw, h0⟩ := mem_image.mp hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
      have := hpos a ha
      linarith
  have hsub : D ∪ D.image Neg.neg ∪ {0} ⊆ A - A := by
    intro v hv
    simp only [mem_union, mem_singleton] at hv
    rcases hv with (hv | hv) | rfl
    · obtain ⟨a, -, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
      exact sub_mem_sub (mem_image_of_mem x (mem_univ _)) (mem_image_of_mem x (mem_univ _))
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
      simp only [d, neg_sub]
      exact sub_mem_sub (mem_image_of_mem x (mem_univ _)) (mem_image_of_mem x (mem_univ _))
    · rw [← sub_self (x i₀)]
      exact sub_mem_sub (mem_image_of_mem x (mem_univ _)) (mem_image_of_mem x (mem_univ _))
  calc (A + A).card ≤ (R.map fun r => x r.1 + x r.2).toFinset.card := card_le_card hsum
    _ ≤ R.length := by
        exact (List.toFinset_card_le _).trans (by rw [List.length_map])
    _ ≤ 2 * L.length + 1 := hlen
    _ = (D ∪ D.image Neg.neg ∪ {0}).card := by
        rw [card_union_of_disjoint hdisj2, card_union_of_disjoint hdisj1, hD, hDn,
          card_singleton]
        ring
    _ ≤ (A - A).card := card_le_card hsub

/-- `EqAll x M`: for every entry `(p, r)` of `M`, the sums `x p.1 + x p.2` and `x r.1 + x r.2`
agree. Written out so that a proof for an explicit list is a nested anonymous constructor. -/
def EqAll {n : ℕ} (x : Fin n → ℝ) : List ((Fin n × Fin n) × (Fin n × Fin n)) → Prop
  | [] => True
  | q :: l => x q.1.1 + x q.1.2 = x q.2.1 + x q.2.2 ∧ EqAll x l

theorem EqAll.mem {n : ℕ} {x : Fin n → ℝ} :
    ∀ {M : List ((Fin n × Fin n) × (Fin n × Fin n))}, EqAll x M →
      ∀ q ∈ M, x q.1.1 + x q.1.2 = x q.2.1 + x q.2.2
  | [], _, _, h => absurd h List.not_mem_nil
  | _ :: _, ⟨h, hl⟩, q, hq => by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h
    · exact EqAll.mem hl q hq

/-- **Counting lemma, table form.** As `card_add_le_card_sub_of_cert`, with the sums given by a
table `M` of pairs `(p, r)` with `r ∈ R`. -/
theorem card_add_le_card_sub_of_table {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x)
    (R : List (Fin n × Fin n)) (M : List ((Fin n × Fin n) × (Fin n × Fin n)))
    (hM : ∀ i j : Fin n, i ≤ j → ∃ q ∈ M, q.1 = (i, j) ∧ q.2 ∈ R) (hEq : EqAll x M)
    (L : List (Fin n × Fin n)) (hL : ∀ a ∈ L, a.1 < a.2)
    (hne : PairNe (fun a : Fin n × Fin n => x a.2 - x a.1) L)
    (hlen : R.length ≤ 2 * L.length + 1) :
    (univ.image x + univ.image x).card ≤ (univ.image x - univ.image x).card := by
  refine card_add_le_card_sub_of_cert x hx R ?_ L hL hne hlen
  intro i j hij
  obtain ⟨q, hq, h1, h2⟩ := hM i j hij
  refine ⟨q.2, h2, ?_⟩
  have := hEq.mem q hq
  rw [h1] at this
  exact this

end SumDiffCount

end MetaMathlibExt
