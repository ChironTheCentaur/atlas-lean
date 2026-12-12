/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.MPTQSets
public import MathlibExt.Combinatorics.Additive.MSTDSmall.Card1.Tree
public import MathlibExt.Combinatorics.Additive.MSTDSmall.Card2.Tree
public import MathlibExt.Combinatorics.Additive.MSTDSmall.Card3.Tree
public import MathlibExt.Combinatorics.Additive.MSTDSmall.Card4.Tree
public import MathlibExt.Combinatorics.Additive.MSTDSmall.Card5.Tree
public import MathlibExt.Combinatorics.Additive.MSTDSmall.Card6.Tree
public import MathlibExt.Combinatorics.Additive.MSTDSmall.Card7.Tree
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Small sets have at least as many differences as sums

Every set of at most seven real numbers has at least as many differences as sums, so it is not an
MSTD set. For integers this is Hegarty's theorem that there is no MSTD set of seven integers; for
reals it is Nathanson's extension. Taking logarithms gives Chu's bound: an MPTQ set of positive
reals has at least eight elements.

The proof lists the set as `x 0 < x 1 < ⋯` and splits on which sums `x i + x j` coincide, using
the generated case trees in `MSTDSmall/Card*/Tree.lean`. In each case a table of sums and a list
of provably distinct positive differences certify the count through
`SumDiffCount.card_add_le_card_sub_of_table`.
-/

namespace MetaMathlibExt

open Finset Pointwise

@[expose] public section

/-- A finite set of reals listed in increasing order has at least as many differences as sums,
given the inequality for every strictly increasing listing of its size. -/
theorem card_add_le_card_sub_of_listing {A : Finset ℝ} {k : ℕ} (hA : A.card = k)
    (h : ∀ x : Fin k → ℝ, StrictMono x →
      (univ.image x + univ.image x).card ≤ (univ.image x - univ.image x).card) :
    (A + A).card ≤ (A - A).card := by
  have := h (fun i => A.orderEmbOfFin hA i) (A.orderEmbOfFin hA).strictMono
  rwa [image_orderEmbOfFin_univ] at this

/-- **Sets of at most seven reals.** Every set of at most seven real numbers has at least as many
differences as sums. -/
theorem card_add_le_card_sub_of_card_le_seven {A : Finset ℝ} (hA : A.card ≤ 7) :
    (A + A).card ≤ (A - A).card := by
  rcases Nat.lt_or_ge A.card 1 with h0 | h1
  · rw [Nat.lt_one_iff, card_eq_zero] at h0
    simp [h0]
  interval_cases hk : A.card
  · exact card_add_le_card_sub_of_listing hk SumDiffCount.Card1.card_add_le_card_sub
  · exact card_add_le_card_sub_of_listing hk SumDiffCount.Card2.card_add_le_card_sub
  · exact card_add_le_card_sub_of_listing hk SumDiffCount.Card3.card_add_le_card_sub
  · exact card_add_le_card_sub_of_listing hk SumDiffCount.Card4.card_add_le_card_sub
  · exact card_add_le_card_sub_of_listing hk SumDiffCount.Card5.card_add_le_card_sub
  · exact card_add_le_card_sub_of_listing hk SumDiffCount.Card6.card_add_le_card_sub
  · exact card_add_le_card_sub_of_listing hk SumDiffCount.Card7.card_add_le_card_sub

/-- **No MSTD set of at most seven reals.** -/
theorem not_isMSTDSet_of_card_le_seven {A : Finset ℝ} (hA : A.card ≤ 7) : ¬ IsMSTDSet A :=
  (card_add_le_card_sub_of_card_le_seven hA).not_gt

/-- **Hegarty: no seven-element MSTD set of integers.** No set of seven integers, viewed as a set
of real numbers, is an MSTD set.

Source: Anupriya Shetty and B. R. Shankar, *On The Minimum Cardinality of MPTQ Sets*,
INTEGERS 24 (2024), Article A96, Theorem 1 (`integers-2024-A96-thm-1`). -/
public theorem not_isMSTDSet_int_of_card_eq_seven (A : Finset ℤ) (hA : A.card = 7) :
    ¬ IsMSTDSet (A.image ((↑) : ℤ → ℝ)) := by
  apply not_isMSTDSet_of_card_le_seven
  rw [card_image_of_injective _ Int.cast_injective, hA]

/-- Products and quotients of a set of positive reals are sums and differences of its
logarithms. -/
theorem card_mul_div_eq_card_add_sub_log {A : Finset ℝ} (hpos : ∀ a ∈ A, 0 < a) :
    (A * A).card = (A.image Real.log + A.image Real.log).card ∧
      (A / A).card = (A.image Real.log - A.image Real.log).card := by
  have hA : A = (A.image Real.log).image Real.exp := by
    rw [image_image]
    conv_lhs => rw [← image_id (s := A)]
    exact (image_congr fun a ha => (Real.exp_log (hpos a ha)).symm)
  set B := A.image Real.log
  constructor
  · rw [hA, ← card_image_of_injective (B + B) Real.exp_injective]
    congr 1
    ext v
    simp only [mem_mul, mem_add, mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, Real.exp_add a b⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, (Real.exp_add a b).symm⟩
  · rw [hA, ← card_image_of_injective (B - B) Real.exp_injective]
    congr 1
    ext v
    simp only [mem_div, mem_sub, mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a - b, ⟨a, ha, b, hb, rfl⟩, Real.exp_sub a b⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, (Real.exp_sub a b).symm⟩

/-- **Chu's bound for MPTQ sets of positive reals.** Every MPTQ set whose elements are all
positive real numbers has at least $8$ elements.

Source: Anupriya Shetty and B. R. Shankar, *On The Minimum Cardinality of MPTQ Sets*,
INTEGERS 24 (2024), Article A96, Theorem 2 (`integers-2024-A96-thm-2`). -/
public theorem eight_le_card_of_isMPTQSet_of_pos {A : Finset ℝ} (hA : IsMPTQSet A)
    (hpos : ∀ a ∈ A, 0 < a) : 8 ≤ A.card := by
  by_contra h
  have hB : (A.image Real.log).card ≤ 7 := (card_image_le).trans (by omega)
  obtain ⟨h1, h2⟩ := card_mul_div_eq_card_add_sub_log hpos
  have := hA.2
  rw [h1, h2] at this
  exact not_isMSTDSet_of_card_le_seven hB this

end

end MetaMathlibExt
