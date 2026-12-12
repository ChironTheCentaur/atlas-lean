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
public import MathlibExt.Combinatorics.Additive.MPTQSets
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Pairwise

/-!
# Counting signed sums and differences

For signs `s i` and real numbers `x i`, the products and quotients of the real numbers
`± exp (x i)` correspond to the pairs `(s i xor s j, x i + x j)` and `(s i xor s j, x i - x j)`.
This module gives the counting lemma used by the case analyses: if every pair has the same sum as
a pair in a small list, and a chain of differences is strictly increasing within each sign, then
there are at most as many sums as differences.
-/

@[expose] public section

namespace MetaMathlibExt

namespace SignedSumDiff

open Finset

/-- The signed sum of a pair of indices. -/
def P {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℝ) (p : Fin n × Fin n) : Bool × ℝ :=
  (xor (s p.1) (s p.2), x p.1 + x p.2)

/-- The signed difference of a pair of indices. -/
def Q {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℝ) (p : Fin n × Fin n) : Bool × ℝ :=
  (xor (s p.1) (s p.2), x p.1 - x p.2)

/-- **Counting lemma.** If every pair of indices has the signed sum of its image under `rep`, and
the differences along `c₀` (of sign `false`) and along `c₁` (of sign `true`) strictly increase,
then the number of signed sums is at most the number of signed differences, provided `rep` takes
at most `c₀.length + c₁.length` values. -/
theorem card_image_P_le {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℝ)
    (rep : Fin n × Fin n → Fin n × Fin n) (hrep : ∀ p, P s x p = P s x (rep p))
    (c₀ c₁ : List (Fin n × Fin n)) (h₀ : ∀ a ∈ c₀, xor (s a.1) (s a.2) = false)
    (h₁ : ∀ a ∈ c₁, xor (s a.1) (s a.2) = true)
    (hc₀ : c₀.IsChain (fun a b => x a.1 - x a.2 < x b.1 - x b.2))
    (hc₁ : c₁.IsChain (fun a b => x a.1 - x a.2 < x b.1 - x b.2))
    (hlen : (univ.image rep).card ≤ c₀.length + c₁.length) :
    (univ.image (P s x)).card ≤ (univ.image (Q s x)).card := by
  have hP : univ.image (P s x) = (univ.image rep).image (P s x) := by
    ext v
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨rep p, ⟨p, rfl⟩, (hrep p).symm⟩
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
      exact ⟨rep p, rfl⟩
  let d : Fin n × Fin n → ℝ := fun a => x a.1 - x a.2
  have pw (c : List (Fin n × Fin n)) (hc : c.IsChain (fun a b => x a.1 - x a.2 < x b.1 - x b.2)) :
      c.Pairwise (fun a b => d a < d b) := by
    have h1 : (c.map d).IsChain (· < ·) := List.isChain_map_of_isChain d (fun _ _ h => h) hc
    have h2 := List.isChain_iff_pairwise.mp h1
    exact List.pairwise_map.mp h2
  have hnd : ((c₀ ++ c₁).map (Q s x)).Nodup := by
    rw [List.Nodup, List.pairwise_map, List.pairwise_append]
    refine ⟨(pw c₀ hc₀).imp fun h e => h.ne (congrArg Prod.snd e),
      (pw c₁ hc₁).imp fun h e => h.ne (congrArg Prod.snd e), ?_⟩
    intro a ha b hb e
    have := congrArg Prod.fst e
    simp only [Q, h₀ a ha, h₁ b hb] at this
    exact Bool.false_ne_true this
  have hsub : ((c₀ ++ c₁).map (Q s x)).toFinset ⊆ univ.image (Q s x) := by
    intro v hv
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact mem_image_of_mem _ (mem_univ a)
  calc (univ.image (P s x)).card ≤ (univ.image rep).card := by rw [hP]; exact card_image_le
    _ ≤ c₀.length + c₁.length := hlen
    _ = ((c₀ ++ c₁).map (Q s x)).toFinset.card := by
        rw [List.toFinset_card_of_nodup hnd]; simp
    _ ≤ (univ.image (Q s x)).card := card_le_card hsub

/-! ### From a set of nonzero reals to signs and logarithms -/

/-- The nonzero real number with sign `b` and logarithm of absolute value `t`. -/
noncomputable def sgnExp (b : Bool) (t : ℝ) : ℝ := (if b then -1 else 1) * Real.exp t

theorem sgnExp_mul (b c : Bool) (t u : ℝ) :
    sgnExp b t * sgnExp c u = sgnExp (xor b c) (t + u) := by
  cases b <;> cases c <;> simp [sgnExp, Real.exp_add]

theorem sgnExp_div (b c : Bool) (t u : ℝ) :
    sgnExp b t / sgnExp c u = sgnExp (xor b c) (t - u) := by
  cases b <;> cases c <;> simp [sgnExp, Real.exp_sub, neg_div, div_neg]

theorem sgnExp_injective : Function.Injective (fun p : Bool × ℝ => sgnExp p.1 p.2) := by
  have habs (b : Bool) (t : ℝ) : |sgnExp b t| = Real.exp t := by
    cases b <;> simp [sgnExp, abs_of_pos (Real.exp_pos t)]
  have hsign (b : Bool) (t : ℝ) : sgnExp b t < 0 ↔ b = true := by
    cases b <;> simp [sgnExp, Real.exp_pos, (Real.exp_pos t).le]
  rintro ⟨b, t⟩ ⟨c, u⟩ h
  change sgnExp b t = sgnExp c u at h
  have htu : t = u := Real.exp_injective (by rw [← habs b t, ← habs c u, h])
  have hbc : b = c := by
    rw [Bool.eq_iff_iff, ← hsign b t, ← hsign c u, h]
  rw [htu, hbc]

theorem sgnExp_log_abs {a : ℝ} (ha : a ≠ 0) : sgnExp (decide (a < 0)) (Real.log |a|) = a := by
  rw [sgnExp, Real.exp_log (abs_pos.mpr ha)]
  rcases lt_or_gt_of_ne ha with h | h
  · simp [h, abs_of_neg h]
  · simp [not_lt.mpr h.le, abs_of_pos h]

open Pointwise in
/-- **Transfer to signs and logarithms.** If a finite set `A` of nonzero reals is listed as
`sgnExp (s i) (x i)`, then its products and quotients are counted by `P s x` and `Q s x`. -/
theorem card_mul_div_eq {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℝ) {A : Finset ℝ}
    (hA : A = univ.image (fun i => sgnExp (s i) (x i))) :
    (A * A).card = (univ.image (P s x)).card ∧ (A / A).card = (univ.image (Q s x)).card := by
  have key (op : ℝ → ℝ → ℝ) (R : Fin n × Fin n → Bool × ℝ)
      (hR : ∀ p : Fin n × Fin n, op (sgnExp (s p.1) (x p.1)) (sgnExp (s p.2) (x p.2)) =
        sgnExp (R p).1 (R p).2) :
      ((A ×ˢ A).image fun p : ℝ × ℝ => op p.1 p.2).card = (univ.image R).card := by
    have : ((A ×ˢ A).image fun p : ℝ × ℝ => op p.1 p.2) =
        (univ.image R).image (fun p : Bool × ℝ => sgnExp p.1 p.2) := by
      ext v
      simp only [hA, mem_image, mem_product, mem_univ, true_and, Prod.exists]
      constructor
      · rintro ⟨_, _, ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩, rfl⟩
        exact ⟨(R (i, j)).1, (R (i, j)).2, ⟨i, j, rfl⟩, (hR (i, j)).symm⟩
      · rintro ⟨b, t, ⟨i, j, hij⟩, rfl⟩
        refine ⟨_, _, ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩, ?_⟩
        rw [hR (i, j), hij]
    rw [this, card_image_of_injective _ sgnExp_injective]
  exact ⟨by rw [mul_def]; exact key (· * ·) (P s x) fun p => sgnExp_mul _ _ _ _,
    by rw [div_def]; exact key (· / ·) (Q s x) fun p => sgnExp_div _ _ _ _⟩

/-- **Listing a set of nonzero reals by absolute value.** A finite set `A` of nonzero reals with
`n` elements is `{sgnExp (s i) (x i)}` for signs `s` and a monotone `x`, where no two indices share
both sign and `x`. -/
theorem exists_signed_listing {A : Finset ℝ} (hA0 : (0 : ℝ) ∉ A) :
    ∃ (s : Fin A.card → Bool) (x : Fin A.card → ℝ), Monotone x ∧
      (∀ i j, s i = s j → x i = x j → i = j) ∧
      A = univ.image (fun i => sgnExp (s i) (x i)) := by
  let e : ℝ → ℝ ×ₗ Bool := fun a => toLex (Real.log |a|, decide (a < 0))
  have he : Set.InjOn e A := by
    intro a ha b hb h
    have h' := congrArg (fun p : ℝ ×ₗ Bool => sgnExp (ofLex p).2 (ofLex p).1) h
    simp only [e, ofLex_toLex] at h'
    rwa [sgnExp_log_abs (ne_of_mem_of_not_mem ha hA0),
      sgnExp_log_abs (ne_of_mem_of_not_mem hb hA0)] at h'
  let B := A.image e
  have hB : B.card = A.card := card_image_of_injOn he
  let g := B.orderEmbOfFin hB
  refine ⟨fun i => (ofLex (g i)).2, fun i => (ofLex (g i)).1,
    fun i j hij => Prod.Lex.monotone_fst_ofLex (g.monotone hij), ?_, ?_⟩
  · intro i j h1 h2
    apply g.injective
    apply ofLex.injective
    exact Prod.ext h2 h1
  · ext a
    simp only [mem_image, mem_univ, true_and]
    constructor
    · intro ha
      have hmem : e a ∈ (B : Set (ℝ ×ₗ Bool)) := mem_image_of_mem e ha
      rw [← Finset.range_orderEmbOfFin B hB] at hmem
      obtain ⟨i, hi⟩ := hmem
      refine ⟨i, ?_⟩
      rw [hi]
      exact sgnExp_log_abs (ne_of_mem_of_not_mem ha hA0)
    · rintro ⟨i, rfl⟩
      have hmem : g i ∈ B := Finset.orderEmbOfFin_mem B hB i
      obtain ⟨a, ha, hai⟩ := mem_image.mp hmem
      rw [← hai]
      simp only [e, ofLex_toLex]
      rwa [sgnExp_log_abs (ne_of_mem_of_not_mem ha hA0)]

/-- **MPTQ from counting.** If, for every listing of a set of nonzero reals as in
`exists_signed_listing`, the signed sums are at most as many as the signed differences, then the
set is not an MPTQ set. -/
theorem not_isMPTQSet_of_count {A : Finset ℝ}
    (h : ∀ (s : Fin A.card → Bool) (x : Fin A.card → ℝ), Monotone x →
      (∀ i j, s i = s j → x i = x j → i = j) →
      (univ.image (P s x)).card ≤ (univ.image (Q s x)).card) :
    ¬ IsMPTQSet A := by
  intro hM
  obtain ⟨s, x, hmono, hinj, hA⟩ := exists_signed_listing hM.1
  obtain ⟨h1, h2⟩ := card_mul_div_eq s x hA
  have := hM.2
  rw [h1, h2] at this
  exact (h s x hmono hinj).not_gt this

end SignedSumDiff

end MetaMathlibExt
