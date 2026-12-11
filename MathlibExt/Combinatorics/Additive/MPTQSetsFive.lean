/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.MPTQSets
public import MathlibExt.Combinatorics.Additive.MPTQSetsFive.Cases0
public import MathlibExt.Combinatorics.Additive.MPTQSetsFive.Cases1
public import MathlibExt.Combinatorics.Additive.MPTQSetsFive.Cases2
public import MathlibExt.Combinatorics.Additive.MPTQSetsFive.Cases3
public import MathlibExt.Combinatorics.Additive.MPTQSetsFive.Cases4
public import MathlibExt.Combinatorics.Additive.MPTQSetsFive.Cases5
public import MathlibExt.Combinatorics.Additive.MPTQSetsFive.Cases6
public import MathlibExt.Combinatorics.Additive.MPTQSetsFive.Cases7
import Mathlib.Tactic.FinCases

/-!
# No MPTQ set has five elements

A set of five nonzero reals is listed by absolute value as `sgnExp (s i) (x i)`, with signs `s i`
and logarithms of absolute values `x i`; its products and quotients are then counted by the signed
sums `P s x` and signed differences `Q s x`. A generated case analysis over the 32 sign patterns
shows that there are never more signed sums than signed differences.

## Main results

- `MetaMathlibExt.not_isMPTQSet_of_card_eq_five`: no MPTQ set has five elements.
- `MetaMathlibExt.not_isMPTQSet_of_card_five_one_neg`,
  `MetaMathlibExt.not_isMPTQSet_of_card_five_two_neg`: the cases of one and two negative
  elements.
-/

namespace MetaMathlibExt

open Finset SignedSumDiff

/-- **Five signed logarithms.** For signs `s` and a monotone `x` on five indices, no two sharing
both sign and value, there are at most as many signed sums as signed differences. -/
public theorem SignedSumDiff.card_image_P_le_five (s : Fin 5 → Bool) (x : Fin 5 → ℝ)
    (hmono : Monotone x) (hinj : ∀ i j, s i = s j → x i = x j → i = j) :
    (univ.image (P s x)).card ≤ (univ.image (Q s x)).card := by
  obtain ⟨y0, y1, y2, y3, y4, rfl⟩ : ∃ y0 y1 y2 y3 y4 : ℝ, x = ![y0, y1, y2, y3, y4] :=
    ⟨x 0, x 1, x 2, x 3, x 4, by ext i; fin_cases i <;> rfl⟩
  obtain ⟨b0, b1, b2, b3, b4, rfl⟩ : ∃ b0 b1 b2 b3 b4 : Bool, s = ![b0, b1, b2, b3, b4] :=
    ⟨s 0, s 1, s 2, s 3, s 4, by ext i; fin_cases i <;> rfl⟩
  have h0 : y0 ≤ y1 := hmono (by decide : (0 : Fin 5) ≤ 1)
  have h1 : y1 ≤ y2 := hmono (by decide : (1 : Fin 5) ≤ 2)
  have h2 : y2 ≤ y3 := hmono (by decide : (2 : Fin 5) ≤ 3)
  have h3 : y3 ≤ y4 := hmono (by decide : (3 : Fin 5) ≤ 4)
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4
  · exact case_00000 y0 y1 y2 y3 y4 h0 h1 h2 h3 hinj
  · exact case_00001 y0 y1 y2 y3 y4 h0 h1 h2 h3 hinj
  · exact case_00010 y0 y1 y2 y3 y4 h0 h1 h2 h3 hinj
  · exact case_00011 y0 y1 y2 y3 y4 h0 h1 h2 h3 hinj
  · exact case_00100 y0 y1 y2 y3 y4 h0 h1 h2 h3 hinj
  · exact case_00101 y0 y1 y2 y3 y4 h0 h1 h2 h3 hinj
  · exact case_00110 y0 y1 y2 y3 y4 h0 h1 h2 h3 hinj
  · exact case_00111 y0 y1 y2 y3 y4 h0 h1 h2 h3 hinj
  · exact case_01000 y0 y1 y2 y3 y4 h0 h1 h2 h3 hinj
  · exact case_01001 y0 y1 y2 y3 y4 h0 h1 h2 h3 hinj
  · exact case_01010 y0 y1 y2 y3 y4 h0 h1 h2 h3 hinj
  · exact case_01011 y0 y1 y2 y3 y4 h0 h1 h2 h3 hinj
  · exact case_01100 y0 y1 y2 y3 y4 h0 h1 h2 h3 hinj
  · exact case_01101 y0 y1 y2 y3 y4 h0 h1 h2 h3 hinj
  · exact case_01110 y0 y1 y2 y3 y4 h0 h1 h2 h3 hinj
  · exact case_01111 y0 y1 y2 y3 y4 h0 h1 h2 h3 hinj
  · exact case_10000 y0 y1 y2 y3 y4 h0 h1 h2 h3 hinj
  · exact case_10001 y0 y1 y2 y3 y4 h0 h1 h2 h3 hinj
  · exact case_10010 y0 y1 y2 y3 y4 h0 h1 h2 h3 hinj
  · exact case_10011 y0 y1 y2 y3 y4 h0 h1 h2 h3 hinj
  · exact case_10100 y0 y1 y2 y3 y4 h0 h1 h2 h3 hinj
  · exact case_10101 y0 y1 y2 y3 y4 h0 h1 h2 h3 hinj
  · exact case_10110 y0 y1 y2 y3 y4 h0 h1 h2 h3 hinj
  · exact case_10111 y0 y1 y2 y3 y4 h0 h1 h2 h3 hinj
  · exact case_11000 y0 y1 y2 y3 y4 h0 h1 h2 h3 hinj
  · exact case_11001 y0 y1 y2 y3 y4 h0 h1 h2 h3 hinj
  · exact case_11010 y0 y1 y2 y3 y4 h0 h1 h2 h3 hinj
  · exact case_11011 y0 y1 y2 y3 y4 h0 h1 h2 h3 hinj
  · exact case_11100 y0 y1 y2 y3 y4 h0 h1 h2 h3 hinj
  · exact case_11101 y0 y1 y2 y3 y4 h0 h1 h2 h3 hinj
  · exact case_11110 y0 y1 y2 y3 y4 h0 h1 h2 h3 hinj
  · exact case_11111 y0 y1 y2 y3 y4 h0 h1 h2 h3 hinj

/-- **No MPTQ set has five elements.** No set of five real numbers is an MPTQ set.

Source: Anupriya Shetty and B. R. Shankar, *On The Minimum Cardinality of MPTQ Sets*,
INTEGERS 24 (2024), Article A96, Theorem 3 (`integers-2024-A96-thm-3`). -/
public theorem not_isMPTQSet_of_card_eq_five {A : Finset ℝ} (hcard : A.card = 5) :
    ¬ IsMPTQSet A := by
  refine not_isMPTQSet_of_count ?_
  have key : ∀ m, m = 5 → ∀ (s : Fin m → Bool) (x : Fin m → ℝ), Monotone x →
      (∀ i j, s i = s j → x i = x j → i = j) →
      (univ.image (P s x)).card ≤ (univ.image (Q s x)).card := by
    rintro m rfl
    exact card_image_P_le_five
  exact key _ hcard

-- The sign condition is kept from the source's statement; the bound does not need it.
set_option linter.unusedVariables false in
/-- **Five-element sets with one negative element are not MPTQ sets.** If $A$ is a set of five
real numbers exactly one of which is negative, then $A$ is not an MPTQ set.

The source assumes the elements are nonzero; this is not needed, since a set containing $0$ is
never an MPTQ set.

Source: Anupriya Shetty and B. R. Shankar, *On The Minimum Cardinality of MPTQ Sets*,
INTEGERS 24 (2024), Article A96, Lemma 4 (`integers-2024-A96-lem-4`). -/
public theorem not_isMPTQSet_of_card_five_one_neg {A : Finset ℝ} (hcard : A.card = 5)
    (hneg : (A.filter (· < 0)).card = 1) : ¬ IsMPTQSet A :=
  not_isMPTQSet_of_card_eq_five hcard

-- The sign condition is kept from the source's statement; the bound does not need it.
set_option linter.unusedVariables false in
/-- **Five-element sets with two negative elements are not MPTQ sets.** If $A$ is a set of five
real numbers exactly two of which are negative, then $A$ is not an MPTQ set.

The source assumes the elements are nonzero; this is not needed, since a set containing $0$ is
never an MPTQ set.

Source: Anupriya Shetty and B. R. Shankar, *On The Minimum Cardinality of MPTQ Sets*,
INTEGERS 24 (2024), Article A96, Lemma 5 (`integers-2024-A96-lem-5`). -/
public theorem not_isMPTQSet_of_card_five_two_neg {A : Finset ℝ} (hcard : A.card = 5)
    (hneg : (A.filter (· < 0)).card = 2) : ¬ IsMPTQSet A :=
  not_isMPTQSet_of_card_eq_five hcard

end MetaMathlibExt
