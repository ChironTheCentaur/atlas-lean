/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.MPTQSetsFive.Count
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Signed sums and differences of five reals, part 2

Generated case analysis (`scripts in the W3-MPTQ-SETS pack`): for each listed sign pattern of five
nonzero reals, ordered by absolute value, the signed sums are at most as many as the signed
differences. Each branch splits on how two sums of logarithms compare; each leaf names the sums
that coincide and an increasing chain of differences.
-/

public section

-- Generated proof text: long lines, and terminal `simp` calls followed by `linarith`.
set_option linter.style.longLine false
set_option linter.style.setOption false
set_option linter.flexible false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace MetaMathlibExt

namespace SignedSumDiff

open Finset

set_option maxHeartbeats 4000000 in
-- Sign pattern 01000.
theorem case_01000 (x0 x1 x2 x3 x4 : ℝ) (h0 : x0 ≤ x1) (h1 : x1 ≤ x2) (h2 : x2 ≤ x3) (h3 : x3 ≤ x4)
    (hinj : ∀ i j, ![false, true, false, false, false] i = ![false, true, false, false, false] j → ![x0, x1, x2, x3, x4] i = ![x0, x1, x2, x3, x4] j → i = j) :
    (univ.image (P ![false, true, false, false, false] ![x0, x1, x2, x3, x4])).card ≤ (univ.image (Q ![false, true, false, false, false] ![x0, x1, x2, x3, x4])).card := by
  rcases h0.lt_or_eq with h0 | h0
  · rcases h1.lt_or_eq with h1 | h1
    · rcases h2.lt_or_eq with h2 | h2
      · rcases h3.lt_or_eq with h3 | h3
        · rcases lt_trichotomy (x0 + x2) (x1 + x1) with g1 | g1 | g1
          · rcases lt_trichotomy (x0 + x3) (x1 + x1) with g2 | g2 | g2
            · refine card_image_P_le ![false, true, false, false, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (0, 3), (0, 2), (2, 3), (0, 0), (3, 2), (2, 0), (3, 0), (4, 0)] [(0, 1), (1, 3), (1, 2), (2, 1), (3, 1), (1, 0)] (by decide) (by decide) ?_ ?_ (by decide)
              · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
            · refine card_image_P_le ![false, true, false, false, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 3), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (0, 3), (0, 2), (2, 3), (0, 0), (3, 2), (2, 0), (3, 0), (4, 0)] [(1, 4), (0, 1), (1, 2), (2, 1), (1, 0), (4, 1)] (by decide) (by decide) ?_ ?_ (by decide)
              · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
            · refine card_image_P_le ![false, true, false, false, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (0, 3), (0, 2), (0, 0), (2, 0), (3, 0), (4, 0)] [(1, 4), (1, 3), (0, 1), (1, 2), (2, 1), (1, 0), (3, 1), (4, 1)] (by decide) (by decide) ?_ ?_ (by decide)
              · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
          · rcases lt_trichotomy (x0 + x3) (x2 + x2) with g3 | g3 | g3
            · refine card_image_P_le ![false, true, false, false, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 2), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (0, 3), (0, 2), (2, 3), (0, 0), (3, 2), (2, 0), (3, 0), (4, 0)] [(1, 4), (1, 3), (0, 1), (1, 0), (3, 1), (4, 1)] (by decide) (by decide) ?_ ?_ (by decide)
              · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
            · refine card_image_P_le ![false, true, false, false, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 2), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (0, 3), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (0, 3), (0, 2), (0, 0), (2, 0), (3, 0), (4, 0)] [(1, 4), (1, 3), (0, 1), (1, 0), (3, 1), (4, 1)] (by decide) (by decide) ?_ ?_ (by decide)
              · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
            · refine card_image_P_le ![false, true, false, false, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 2), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (0, 3), (2, 3), (0, 2), (0, 0), (2, 0), (3, 2), (3, 0), (4, 0)] [(1, 4), (1, 3), (0, 1), (1, 0), (3, 1), (4, 1)] (by decide) (by decide) ?_ ?_ (by decide)
              · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
          · refine card_image_P_le ![false, true, false, false, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (0, 3), (0, 2), (0, 0), (2, 0), (3, 0), (4, 0)] [(1, 4), (1, 3), (1, 2), (0, 1), (1, 0), (2, 1), (3, 1), (4, 1)] (by decide) (by decide) ?_ ?_ (by decide)
            · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
        · exact absurd (hinj 3 4 (by decide) (by simp; linarith)) (by decide)
      · exact absurd (hinj 2 3 (by decide) (by simp; linarith)) (by decide)
    · rcases h2.lt_or_eq with h2 | h2
      · rcases h3.lt_or_eq with h3 | h3
        · rcases lt_trichotomy (x0 + x3) (x1 + x1) with g4 | g4 | g4
          · refine card_image_P_le ![false, true, false, false, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (1, 1), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (0, 3), (0, 2), (2, 3), (0, 0), (3, 2), (2, 0), (3, 0), (4, 0)] [(0, 1), (1, 3), (1, 2), (3, 1), (1, 0)] (by decide) (by decide) ?_ ?_ (by decide)
            · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
          · rcases lt_trichotomy (x0 + x4) (x2 + x3) with g5 | g5 | g5
            · refine card_image_P_le ![false, true, false, false, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 3), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (0, 3), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (0, 3), (2, 4), (0, 2), (3, 4), (0, 0), (4, 3), (2, 0), (4, 2), (3, 0), (4, 0)] [(1, 4), (0, 1), (1, 2), (1, 0), (4, 1)] (by decide) (by decide) ?_ ?_ (by decide)
              · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
            · refine card_image_P_le ![false, true, false, false, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 3), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (0, 3), (0, 4), (2, 4)], ![(0, 3), (1, 3), (0, 4), (2, 4), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (0, 3), (0, 2), (0, 0), (2, 0), (3, 0), (4, 0)] [(1, 4), (0, 1), (1, 2), (1, 0), (4, 1)] (by decide) (by decide) ?_ ?_ (by decide)
              · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
            · refine card_image_P_le ![false, true, false, false, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 3), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (0, 3), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (2, 4), (0, 3), (0, 2), (0, 0), (2, 0), (3, 0), (4, 2), (4, 0)] [(1, 4), (0, 1), (1, 2), (1, 0), (4, 1)] (by decide) (by decide) ?_ ?_ (by decide)
              · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
          · refine card_image_P_le ![false, true, false, false, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (1, 1), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (0, 3), (2, 3), (0, 2), (0, 0), (2, 0), (3, 2), (3, 0), (4, 0)] [(1, 4), (1, 3), (0, 1), (1, 2), (1, 0), (3, 1), (4, 1)] (by decide) (by decide) ?_ ?_ (by decide)
            · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
        · exact absurd (hinj 3 4 (by decide) (by simp; linarith)) (by decide)
      · exact absurd (hinj 2 3 (by decide) (by simp; linarith)) (by decide)
  · rcases h1.lt_or_eq with h1 | h1
    · rcases h2.lt_or_eq with h2 | h2
      · rcases h3.lt_or_eq with h3 | h3
        · refine card_image_P_le ![false, true, false, false, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 0), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (0, 3), (0, 2), (0, 0), (2, 0), (3, 0), (4, 0)] [(1, 4), (1, 3), (1, 2), (0, 1), (2, 1), (3, 1), (4, 1)] (by decide) (by decide) ?_ ?_ (by decide)
          · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
          · simp [Q] <;> (try and_intros) <;> linarith
          · simp [Q] <;> (try and_intros) <;> linarith
        · exact absurd (hinj 3 4 (by decide) (by simp; linarith)) (by decide)
      · exact absurd (hinj 2 3 (by decide) (by simp; linarith)) (by decide)
    · exact absurd (hinj 0 2 (by decide) (by simp; linarith)) (by decide)

set_option maxHeartbeats 4000000 in
-- Sign pattern 01001.
theorem case_01001 (x0 x1 x2 x3 x4 : ℝ) (h0 : x0 ≤ x1) (h1 : x1 ≤ x2) (h2 : x2 ≤ x3) (h3 : x3 ≤ x4)
    (hinj : ∀ i j, ![false, true, false, false, true] i = ![false, true, false, false, true] j → ![x0, x1, x2, x3, x4] i = ![x0, x1, x2, x3, x4] j → i = j) :
    (univ.image (P ![false, true, false, false, true] ![x0, x1, x2, x3, x4])).card ≤ (univ.image (Q ![false, true, false, false, true] ![x0, x1, x2, x3, x4])).card := by
  rcases h0.lt_or_eq with h0 | h0
  · rcases h1.lt_or_eq with h1 | h1
    · rcases h2.lt_or_eq with h2 | h2
      · rcases h3.lt_or_eq with h3 | h3
        · rcases lt_trichotomy (x0 + x2) (x1 + x1) with g1 | g1 | g1
          · rcases lt_trichotomy (x0 + x3) (x1 + x1) with g2 | g2 | g2
            · refine card_image_P_le ![false, true, false, false, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 3), (0, 2), (2, 3), (0, 0), (3, 2), (2, 0), (3, 0)] [(0, 4), (0, 1), (1, 3), (1, 2), (2, 1), (3, 1), (1, 0), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
              · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
            · rcases lt_trichotomy (x0 + x4) (x1 + x2) with g3 | g3 | g3
              · refine card_image_P_le ![false, true, false, false, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 3), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 3), (0, 2), (1, 4), (2, 3), (0, 0), (3, 2), (4, 1), (2, 0), (3, 0)] [(0, 4), (0, 1), (1, 2), (3, 4), (4, 3), (2, 1), (1, 0), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
              · refine card_image_P_le ![false, true, false, false, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 3), (0, 4), (1, 3), (1, 4)], ![(0, 2), (0, 4), (2, 2), (1, 4), (2, 4)], ![(0, 3), (1, 3), (1, 4), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 3), (0, 2), (2, 3), (0, 0), (3, 2), (2, 0), (3, 0)] [(0, 4), (0, 1), (1, 2), (2, 1), (1, 0), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
              · refine card_image_P_le ![false, true, false, false, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 3), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 3), (0, 2), (2, 3), (0, 0), (3, 2), (2, 0), (3, 0)] [(0, 4), (2, 4), (0, 1), (1, 2), (2, 1), (1, 0), (4, 2), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
            · rcases lt_trichotomy (x0 + x3) (x2 + x2) with g4 | g4 | g4
              · refine card_image_P_le ![false, true, false, false, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 3), (0, 2), (2, 3), (0, 0), (3, 2), (2, 0), (3, 0)] [(0, 4), (1, 3), (0, 1), (1, 2), (2, 1), (1, 0), (3, 1), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
              · rcases lt_trichotomy (x0 + x4) (x1 + x3) with g5 | g5 | g5
                · refine card_image_P_le ![false, true, false, false, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (0, 3), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 3), (1, 4), (0, 2), (0, 0), (2, 0), (4, 1), (3, 0)] [(0, 4), (1, 3), (0, 1), (1, 2), (2, 1), (1, 0), (3, 1), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                  · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                  · simp [Q] <;> (try and_intros) <;> linarith
                  · simp [Q] <;> (try and_intros) <;> linarith
                · refine card_image_P_le ![false, true, false, false, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (0, 4), (1, 4)], ![(0, 2), (1, 2), (0, 3), (2, 3), (2, 4)], ![(0, 3), (0, 4), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 3), (0, 2), (0, 0), (2, 0), (3, 0)] [(0, 4), (2, 4), (1, 3), (0, 1), (1, 2), (2, 1), (1, 0), (3, 1), (4, 2), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                  · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                  · simp [Q] <;> (try and_intros) <;> linarith
                  · simp [Q] <;> (try and_intros) <;> linarith
                · refine card_image_P_le ![false, true, false, false, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (0, 3), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(1, 4), (0, 3), (0, 2), (0, 0), (2, 0), (3, 0), (4, 1)] [(0, 4), (2, 4), (1, 3), (0, 1), (1, 2), (2, 1), (1, 0), (3, 1), (4, 2), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                  · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                  · simp [Q] <;> (try and_intros) <;> linarith
                  · simp [Q] <;> (try and_intros) <;> linarith
              · refine card_image_P_le ![false, true, false, false, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 3), (2, 3), (0, 2), (0, 0), (2, 0), (3, 2), (3, 0)] [(0, 4), (1, 3), (0, 1), (1, 2), (2, 1), (1, 0), (3, 1), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
          · rcases lt_trichotomy (x0 + x3) (x2 + x2) with g6 | g6 | g6
            · rcases lt_trichotomy (x0 + x4) (x1 + x2) with g7 | g7 | g7
              · refine card_image_P_le ![false, true, false, false, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 2), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 3), (0, 2), (1, 4), (2, 3), (0, 0), (3, 2), (4, 1), (2, 0), (3, 0)] [(0, 4), (1, 3), (0, 1), (2, 4), (3, 4), (4, 3), (4, 2), (1, 0), (3, 1), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
              · refine card_image_P_le ![false, true, false, false, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 2), (0, 4), (1, 3), (1, 4)], ![(0, 2), (0, 4), (1, 4), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 3), (0, 2), (2, 3), (0, 0), (3, 2), (2, 0), (3, 0)] [(0, 4), (1, 3), (0, 1), (3, 4), (4, 3), (1, 0), (3, 1), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
              · rcases lt_trichotomy (x0 + x4) (x1 + x3) with g8 | g8 | g8
                · refine card_image_P_le ![false, true, false, false, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 2), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 3), (1, 4), (0, 2), (2, 3), (0, 0), (3, 2), (2, 0), (4, 1), (3, 0)] [(0, 4), (1, 3), (2, 4), (0, 1), (3, 4), (4, 3), (1, 0), (4, 2), (3, 1), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                  · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                  · simp [Q] <;> (try and_intros) <;> linarith
                  · simp [Q] <;> (try and_intros) <;> linarith
                · refine card_image_P_le ![false, true, false, false, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 2), (1, 2), (0, 4), (1, 4)], ![(0, 2), (1, 2), (2, 2), (1, 4), (2, 4)], ![(0, 3), (0, 4), (1, 4), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 3), (0, 2), (2, 3), (0, 0), (3, 2), (2, 0), (3, 0)] [(0, 4), (1, 3), (0, 1), (1, 0), (3, 1), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                  · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                  · simp [Q] <;> (try and_intros) <;> linarith
                  · simp [Q] <;> (try and_intros) <;> linarith
                · refine card_image_P_le ![false, true, false, false, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 2), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(1, 4), (0, 3), (0, 2), (2, 3), (0, 0), (3, 2), (2, 0), (3, 0), (4, 1)] [(0, 4), (2, 4), (1, 3), (0, 1), (1, 0), (3, 1), (4, 2), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                  · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                  · simp [Q] <;> (try and_intros) <;> linarith
                  · simp [Q] <;> (try and_intros) <;> linarith
            · rcases lt_trichotomy (x0 + x4) (x1 + x3) with g9 | g9 | g9
              · refine card_image_P_le ![false, true, false, false, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 2), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (0, 3), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 3), (1, 4), (0, 2), (0, 0), (2, 0), (4, 1), (3, 0)] [(0, 4), (1, 3), (2, 4), (0, 1), (3, 4), (4, 3), (1, 0), (4, 2), (3, 1), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
              · refine card_image_P_le ![false, true, false, false, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 2), (1, 2), (0, 4), (1, 4)], ![(0, 2), (1, 2), (0, 3), (1, 4), (2, 4)], ![(0, 3), (0, 4), (1, 4), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 3), (0, 2), (0, 0), (2, 0), (3, 0)] [(0, 4), (1, 3), (0, 1), (1, 0), (3, 1), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
              · refine card_image_P_le ![false, true, false, false, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 2), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (0, 3), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(1, 4), (0, 3), (0, 2), (0, 0), (2, 0), (3, 0), (4, 1)] [(0, 4), (2, 4), (1, 3), (0, 1), (1, 0), (3, 1), (4, 2), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
            · rcases lt_trichotomy (x0 + x4) (x1 + x3) with g10 | g10 | g10
              · refine card_image_P_le ![false, true, false, false, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 2), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 3), (1, 4), (2, 3), (0, 2), (0, 0), (2, 0), (3, 2), (4, 1), (3, 0)] [(0, 4), (1, 3), (2, 4), (0, 1), (3, 4), (4, 3), (1, 0), (4, 2), (3, 1), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
              · refine card_image_P_le ![false, true, false, false, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 2), (1, 2), (0, 4), (1, 4)], ![(0, 2), (1, 2), (2, 2), (1, 4), (2, 4)], ![(0, 3), (0, 4), (1, 4), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 3), (2, 3), (0, 2), (0, 0), (2, 0), (3, 2), (3, 0)] [(0, 4), (1, 3), (0, 1), (1, 0), (3, 1), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
              · refine card_image_P_le ![false, true, false, false, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 2), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(1, 4), (0, 3), (2, 3), (0, 2), (0, 0), (2, 0), (3, 2), (3, 0), (4, 1)] [(0, 4), (2, 4), (1, 3), (0, 1), (1, 0), (3, 1), (4, 2), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
          · rcases lt_trichotomy (x0 + x3) (x2 + x2) with g11 | g11 | g11
            · refine card_image_P_le ![false, true, false, false, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 3), (0, 2), (2, 3), (0, 0), (3, 2), (2, 0), (3, 0)] [(0, 4), (1, 3), (1, 2), (0, 1), (1, 0), (2, 1), (3, 1), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
              · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
            · rcases lt_trichotomy (x0 + x4) (x1 + x3) with g12 | g12 | g12
              · refine card_image_P_le ![false, true, false, false, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (0, 3), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 3), (1, 4), (0, 2), (0, 0), (2, 0), (4, 1), (3, 0)] [(0, 4), (1, 3), (2, 4), (1, 2), (0, 1), (3, 4), (4, 3), (1, 0), (2, 1), (4, 2), (3, 1), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
              · refine card_image_P_le ![false, true, false, false, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (0, 4), (1, 4)], ![(0, 2), (1, 2), (0, 3), (2, 3), (2, 4)], ![(0, 3), (0, 4), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 3), (0, 2), (0, 0), (2, 0), (3, 0)] [(0, 4), (1, 3), (2, 4), (1, 2), (0, 1), (1, 0), (2, 1), (4, 2), (3, 1), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
              · refine card_image_P_le ![false, true, false, false, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (0, 3), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(1, 4), (0, 3), (0, 2), (0, 0), (2, 0), (3, 0), (4, 1)] [(0, 4), (1, 3), (1, 2), (0, 1), (1, 0), (2, 1), (3, 1), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
            · refine card_image_P_le ![false, true, false, false, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 3), (2, 3), (0, 2), (0, 0), (2, 0), (3, 2), (3, 0)] [(0, 4), (1, 3), (1, 2), (0, 1), (1, 0), (2, 1), (3, 1), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
              · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
        · refine card_image_P_le ![false, true, false, false, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (3, 3)]] p.1 p.2) ?_ [(0, 3), (1, 4), (2, 3), (0, 0), (3, 2), (4, 1), (3, 0)] [(0, 4), (1, 3), (1, 2), (3, 4), (2, 1), (3, 1), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
          · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
          · simp [Q] <;> (try and_intros) <;> linarith
          · simp [Q] <;> (try and_intros) <;> linarith
      · exact absurd (hinj 2 3 (by decide) (by simp; linarith)) (by decide)
    · rcases h2.lt_or_eq with h2 | h2
      · rcases h3.lt_or_eq with h3 | h3
        · rcases lt_trichotomy (x0 + x3) (x1 + x1) with g13 | g13 | g13
          · refine card_image_P_le ![false, true, false, false, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (1, 1), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 3), (0, 2), (2, 3), (0, 0), (3, 2), (2, 0), (3, 0)] [(0, 4), (0, 1), (1, 3), (1, 2), (3, 1), (1, 0), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
            · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
          · rcases lt_trichotomy (x0 + x4) (x1 + x3) with g14 | g14 | g14
            · refine card_image_P_le ![false, true, false, false, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 3), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (0, 3), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 3), (1, 4), (0, 2), (0, 0), (2, 0), (4, 1), (3, 0)] [(0, 4), (2, 4), (0, 1), (3, 4), (1, 2), (4, 3), (1, 0), (4, 2), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
              · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
            · refine card_image_P_le ![false, true, false, false, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 3), (1, 2), (0, 4), (1, 4)], ![(0, 2), (1, 2), (0, 3), (2, 3), (2, 4)], ![(0, 3), (0, 4), (2, 3), (1, 4), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 3), (0, 2), (0, 0), (2, 0), (3, 0)] [(0, 4), (2, 4), (0, 1), (1, 2), (1, 0), (4, 2), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
              · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
            · refine card_image_P_le ![false, true, false, false, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 3), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (0, 3), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(1, 4), (0, 3), (0, 2), (0, 0), (2, 0), (3, 0), (4, 1)] [(0, 4), (2, 4), (3, 4), (0, 1), (1, 2), (1, 0), (4, 3), (4, 2), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
              · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
          · refine card_image_P_le ![false, true, false, false, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (1, 1), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 3), (2, 3), (0, 2), (0, 0), (2, 0), (3, 2), (3, 0)] [(0, 4), (2, 4), (1, 3), (0, 1), (1, 2), (1, 0), (3, 1), (4, 2), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
            · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
        · rcases lt_trichotomy (x0 + x3) (x1 + x1) with g15 | g15 | g15
          · refine card_image_P_le ![false, true, false, false, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (1, 1), (1, 4), (1, 3)], ![(0, 3), (1, 3), (1, 4), (3, 3), (3, 4)], ![(0, 4), (1, 4), (1, 3), (3, 4), (3, 3)]] p.1 p.2) ?_ [(0, 3), (0, 2), (1, 4), (0, 0), (3, 2), (2, 0), (3, 0)] [(0, 4), (0, 1), (1, 3), (1, 2), (3, 1), (1, 0), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
            · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
          · refine card_image_P_le ![false, true, false, false, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 3), (0, 4), (1, 3), (1, 4)], ![(0, 2), (0, 4), (0, 3), (1, 4), (1, 3)], ![(0, 3), (1, 3), (1, 4), (3, 3), (3, 4)], ![(0, 4), (1, 4), (1, 3), (3, 4), (3, 3)]] p.1 p.2) ?_ [(0, 3), (0, 2), (0, 0), (2, 0), (3, 0)] [(0, 4), (0, 1), (1, 2), (1, 0), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
            · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
          · refine card_image_P_le ![false, true, false, false, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (1, 1), (1, 4), (1, 3)], ![(0, 3), (1, 3), (1, 4), (3, 3), (3, 4)], ![(0, 4), (1, 4), (1, 3), (3, 4), (3, 3)]] p.1 p.2) ?_ [(0, 3), (1, 4), (0, 2), (0, 0), (2, 0), (3, 2), (3, 0)] [(0, 4), (1, 3), (0, 1), (1, 2), (1, 0), (3, 1), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
            · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
      · exact absurd (hinj 2 3 (by decide) (by simp; linarith)) (by decide)
  · rcases h1.lt_or_eq with h1 | h1
    · rcases h2.lt_or_eq with h2 | h2
      · rcases h3.lt_or_eq with h3 | h3
        · refine card_image_P_le ![false, true, false, false, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 0), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(1, 4), (0, 3), (0, 2), (0, 0), (2, 0), (3, 0), (4, 1)] [(0, 4), (1, 3), (1, 2), (0, 1), (2, 1), (3, 1), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
          · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
          · simp [Q] <;> (try and_intros) <;> linarith
          · simp [Q] <;> (try and_intros) <;> linarith
        · rcases lt_trichotomy (x0 + x3) (x2 + x2) with g16 | g16 | g16
          · refine card_image_P_le ![false, true, false, false, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 0), (1, 2), (0, 4), (0, 3)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (0, 4), (2, 3), (3, 3), (3, 4)], ![(0, 4), (0, 3), (2, 4), (3, 4), (3, 3)]] p.1 p.2) ?_ [(0, 3), (0, 2), (2, 3), (0, 0), (3, 2), (2, 0), (3, 0)] [(0, 4), (1, 2), (2, 4), (0, 1), (4, 2), (2, 1), (3, 1)] (by decide) (by decide) ?_ ?_ (by decide)
            · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
          · refine card_image_P_le ![false, true, false, false, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 0), (1, 2), (0, 4), (0, 3)], ![(0, 2), (1, 2), (0, 3), (2, 3), (2, 4)], ![(0, 3), (0, 4), (2, 3), (3, 3), (3, 4)], ![(0, 4), (0, 3), (2, 4), (3, 4), (3, 3)]] p.1 p.2) ?_ [(0, 3), (0, 2), (0, 0), (2, 0), (3, 0)] [(0, 4), (1, 2), (0, 1), (2, 1), (3, 1)] (by decide) (by decide) ?_ ?_ (by decide)
            · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
          · refine card_image_P_le ![false, true, false, false, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 0), (1, 2), (0, 4), (0, 3)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (0, 4), (2, 3), (3, 3), (3, 4)], ![(0, 4), (0, 3), (2, 4), (3, 4), (3, 3)]] p.1 p.2) ?_ [(0, 3), (2, 3), (0, 2), (0, 0), (2, 0), (3, 2), (3, 0)] [(0, 4), (2, 4), (1, 2), (0, 1), (2, 1), (4, 2), (3, 1)] (by decide) (by decide) ?_ ?_ (by decide)
            · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
      · exact absurd (hinj 2 3 (by decide) (by simp; linarith)) (by decide)
    · exact absurd (hinj 0 2 (by decide) (by simp; linarith)) (by decide)

set_option maxHeartbeats 4000000 in
-- Sign pattern 01010.
theorem case_01010 (x0 x1 x2 x3 x4 : ℝ) (h0 : x0 ≤ x1) (h1 : x1 ≤ x2) (h2 : x2 ≤ x3) (h3 : x3 ≤ x4)
    (hinj : ∀ i j, ![false, true, false, true, false] i = ![false, true, false, true, false] j → ![x0, x1, x2, x3, x4] i = ![x0, x1, x2, x3, x4] j → i = j) :
    (univ.image (P ![false, true, false, true, false] ![x0, x1, x2, x3, x4])).card ≤ (univ.image (Q ![false, true, false, true, false] ![x0, x1, x2, x3, x4])).card := by
  rcases h0.lt_or_eq with h0 | h0
  · rcases h1.lt_or_eq with h1 | h1
    · rcases h2.lt_or_eq with h2 | h2
      · rcases h3.lt_or_eq with h3 | h3
        · rcases lt_trichotomy (x0 + x2) (x1 + x1) with g1 | g1 | g1
          · rcases lt_trichotomy (x0 + x3) (x1 + x2) with g2 | g2 | g2
            · rcases lt_trichotomy (x0 + x4) (x1 + x1) with g3 | g3 | g3
              · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (0, 2), (1, 3), (0, 0), (3, 1), (2, 0), (4, 0)] [(0, 3), (0, 1), (1, 4), (1, 2), (2, 1), (4, 1), (1, 0), (3, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
              · rcases lt_trichotomy (x1 + x3) (x2 + x2) with g4 | g4 | g4
                · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 4), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (0, 2), (1, 3), (0, 0), (3, 1), (2, 0), (4, 0)] [(0, 3), (0, 1), (1, 2), (2, 3), (3, 2), (2, 1), (1, 0), (3, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                  · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                  · simp [Q] <;> (try and_intros) <;> linarith
                  · simp [Q] <;> (try and_intros) <;> linarith
                · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 4), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (1, 3), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (0, 2), (1, 3), (0, 0), (3, 1), (2, 0), (4, 0)] [(0, 3), (0, 1), (1, 2), (2, 1), (1, 0), (3, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                  · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                  · simp [Q] <;> (try and_intros) <;> linarith
                  · simp [Q] <;> (try and_intros) <;> linarith
                · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 4), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (0, 2), (1, 3), (0, 0), (3, 1), (2, 0), (4, 0)] [(0, 3), (0, 1), (2, 3), (1, 2), (2, 1), (3, 2), (1, 0), (3, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                  · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                  · simp [Q] <;> (try and_intros) <;> linarith
                  · simp [Q] <;> (try and_intros) <;> linarith
              · rcases lt_trichotomy (x0 + x4) (x1 + x3) with g5 | g5 | g5
                · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (0, 2), (1, 3), (0, 0), (3, 1), (2, 0), (4, 0)] [(0, 3), (1, 4), (0, 1), (1, 2), (2, 1), (1, 0), (4, 1), (3, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                  · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                  · simp [Q] <;> (try and_intros) <;> linarith
                  · simp [Q] <;> (try and_intros) <;> linarith
                · rcases lt_trichotomy (x0 + x4) (x2 + x2) with g6 | g6 | g6
                  · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (0, 4), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (0, 4), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (0, 2), (2, 4), (1, 3), (0, 0), (3, 1), (4, 2), (2, 0), (4, 0)] [(0, 3), (0, 1), (1, 2), (2, 3), (3, 2), (2, 1), (1, 0), (3, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                    · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                    · simp [Q] <;> (try and_intros) <;> linarith
                    · simp [Q] <;> (try and_intros) <;> linarith
                  · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (0, 4), (1, 4)], ![(0, 2), (1, 2), (0, 4), (2, 3), (2, 4)], ![(0, 3), (0, 4), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (0, 2), (1, 3), (0, 0), (3, 1), (2, 0), (4, 0)] [(0, 3), (0, 1), (1, 2), (2, 1), (1, 0), (3, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                    · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                    · simp [Q] <;> (try and_intros) <;> linarith
                    · simp [Q] <;> (try and_intros) <;> linarith
                  · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (0, 4), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (0, 4), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (2, 4), (0, 2), (1, 3), (0, 0), (3, 1), (2, 0), (4, 2), (4, 0)] [(0, 3), (0, 1), (2, 3), (1, 2), (2, 1), (3, 2), (1, 0), (3, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                    · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                    · simp [Q] <;> (try and_intros) <;> linarith
                    · simp [Q] <;> (try and_intros) <;> linarith
                · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (0, 2), (1, 3), (0, 0), (3, 1), (2, 0), (4, 0)] [(1, 4), (0, 3), (0, 1), (1, 2), (2, 1), (1, 0), (3, 0), (4, 1)] (by decide) (by decide) ?_ ?_ (by decide)
                  · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                  · simp [Q] <;> (try and_intros) <;> linarith
                  · simp [Q] <;> (try and_intros) <;> linarith
            · rcases lt_trichotomy (x0 + x4) (x1 + x3) with g7 | g7 | g7
              · rcases lt_trichotomy (x0 + x4) (x2 + x2) with g8 | g8 | g8
                · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (0, 3), (1, 3), (1, 4)], ![(0, 2), (0, 3), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (0, 2), (2, 4), (0, 0), (4, 2), (2, 0), (4, 0)] [(0, 3), (1, 4), (0, 1), (1, 2), (3, 4), (4, 3), (2, 1), (1, 0), (4, 1), (3, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                  · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                  · simp [Q] <;> (try and_intros) <;> linarith
                  · simp [Q] <;> (try and_intros) <;> linarith
                · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (0, 3), (1, 3), (1, 4)], ![(0, 2), (0, 3), (0, 4), (1, 4), (2, 4)], ![(0, 3), (1, 3), (1, 4), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (0, 2), (0, 0), (2, 0), (4, 0)] [(0, 3), (1, 4), (0, 1), (1, 2), (2, 1), (1, 0), (4, 1), (3, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                  · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                  · simp [Q] <;> (try and_intros) <;> linarith
                  · simp [Q] <;> (try and_intros) <;> linarith
                · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (0, 3), (1, 3), (1, 4)], ![(0, 2), (0, 3), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (2, 4), (0, 2), (0, 0), (2, 0), (4, 2), (4, 0)] [(0, 3), (1, 4), (0, 1), (3, 4), (1, 2), (2, 1), (4, 3), (1, 0), (4, 1), (3, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                  · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                  · simp [Q] <;> (try and_intros) <;> linarith
                  · simp [Q] <;> (try and_intros) <;> linarith
              · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (0, 3), (0, 4), (1, 4)], ![(0, 2), (0, 3), (2, 2), (2, 3), (2, 4)], ![(0, 3), (0, 4), (2, 3), (2, 4), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (2, 4), (0, 2), (0, 0), (2, 0), (4, 2), (4, 0)] [(0, 3), (0, 1), (1, 2), (2, 1), (1, 0), (3, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
              · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (0, 3), (1, 3), (1, 4)], ![(0, 2), (0, 3), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (2, 4), (0, 2), (0, 0), (2, 0), (4, 2), (4, 0)] [(1, 4), (0, 3), (0, 1), (1, 2), (2, 1), (1, 0), (3, 0), (4, 1)] (by decide) (by decide) ?_ ?_ (by decide)
                · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
            · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (1, 3), (0, 2), (0, 0), (2, 0), (3, 1), (4, 0)] [(0, 3), (2, 3), (0, 1), (1, 2), (2, 1), (1, 0), (3, 2), (3, 0)] (by decide) (by decide) ?_ ?_ (by decide)
              · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
          · rcases lt_trichotomy (x0 + x3) (x1 + x2) with g9 | g9 | g9
            · rcases lt_trichotomy (x0 + x4) (x1 + x3) with g10 | g10 | g10
              · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 2), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (0, 2), (1, 3), (2, 4), (0, 0), (4, 2), (3, 1), (2, 0), (4, 0)] [(0, 3), (1, 4), (0, 1), (2, 3), (3, 2), (1, 0), (4, 1), (3, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
              · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 2), (1, 2), (0, 4), (1, 4)], ![(0, 2), (1, 2), (2, 2), (1, 4), (2, 4)], ![(0, 3), (0, 4), (1, 4), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (0, 2), (1, 3), (0, 0), (3, 1), (2, 0), (4, 0)] [(0, 3), (0, 1), (2, 3), (3, 2), (1, 0), (3, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
              · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 2), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (0, 2), (1, 3), (0, 0), (3, 1), (2, 0), (4, 0)] [(1, 4), (0, 3), (0, 1), (2, 3), (3, 2), (1, 0), (3, 0), (4, 1)] (by decide) (by decide) ?_ ?_ (by decide)
                · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
            · rcases lt_trichotomy (x0 + x4) (x1 + x3) with g11 | g11 | g11
              · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 2), (0, 3), (1, 3), (1, 4)], ![(0, 2), (0, 3), (1, 3), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (0, 2), (2, 4), (0, 0), (4, 2), (2, 0), (4, 0)] [(0, 3), (1, 4), (0, 1), (3, 4), (4, 3), (1, 0), (4, 1), (3, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
              · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 2), (0, 3), (0, 4), (1, 4)], ![(0, 2), (0, 3), (0, 4), (1, 4), (2, 4)], ![(0, 3), (0, 4), (1, 4), (2, 4), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (0, 2), (0, 0), (2, 0), (4, 0)] [(0, 3), (0, 1), (1, 0), (3, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
              · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 2), (0, 3), (1, 3), (1, 4)], ![(0, 2), (0, 3), (1, 3), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (2, 4), (0, 2), (0, 0), (2, 0), (4, 2), (4, 0)] [(1, 4), (0, 3), (0, 1), (1, 0), (3, 0), (4, 1)] (by decide) (by decide) ?_ ?_ (by decide)
                · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
            · rcases lt_trichotomy (x0 + x4) (x1 + x3) with g12 | g12 | g12
              · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 2), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (1, 3), (0, 2), (0, 0), (2, 0), (3, 1), (4, 0)] [(0, 3), (1, 4), (2, 3), (0, 1), (3, 4), (4, 3), (1, 0), (3, 2), (4, 1), (3, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
              · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 2), (1, 2), (0, 4), (1, 4)], ![(0, 2), (1, 2), (2, 2), (1, 4), (2, 4)], ![(0, 3), (0, 4), (1, 4), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (1, 3), (0, 2), (0, 0), (2, 0), (3, 1), (4, 0)] [(0, 3), (2, 3), (0, 1), (1, 0), (3, 2), (3, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
              · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 2), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (2, 4), (1, 3), (0, 2), (0, 0), (2, 0), (3, 1), (4, 2), (4, 0)] [(1, 4), (0, 3), (2, 3), (0, 1), (1, 0), (3, 2), (3, 0), (4, 1)] (by decide) (by decide) ?_ ?_ (by decide)
                · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
          · rcases lt_trichotomy (x0 + x3) (x1 + x2) with g13 | g13 | g13
            · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (0, 2), (1, 3), (0, 0), (3, 1), (2, 0), (4, 0)] [(0, 3), (1, 2), (0, 1), (2, 3), (3, 2), (1, 0), (2, 1), (3, 0)] (by decide) (by decide) ?_ ?_ (by decide)
              · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
            · rcases lt_trichotomy (x0 + x4) (x1 + x3) with g14 | g14 | g14
              · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (0, 3), (1, 3), (1, 4)], ![(0, 2), (0, 3), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (0, 2), (2, 4), (0, 0), (4, 2), (2, 0), (4, 0)] [(0, 3), (1, 4), (1, 2), (0, 1), (3, 4), (4, 3), (1, 0), (2, 1), (4, 1), (3, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
              · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (0, 3), (0, 4), (1, 4)], ![(0, 2), (0, 3), (2, 2), (2, 3), (2, 4)], ![(0, 3), (0, 4), (2, 3), (2, 4), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (0, 2), (2, 4), (0, 0), (4, 2), (2, 0), (4, 0)] [(0, 3), (1, 2), (0, 1), (1, 0), (2, 1), (3, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
              · rcases lt_trichotomy (x0 + x4) (x2 + x2) with g15 | g15 | g15
                · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (0, 3), (1, 3), (1, 4)], ![(0, 2), (0, 3), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (0, 2), (2, 4), (0, 0), (4, 2), (2, 0), (4, 0)] [(1, 4), (0, 3), (1, 2), (3, 4), (0, 1), (1, 0), (4, 3), (2, 1), (3, 0), (4, 1)] (by decide) (by decide) ?_ ?_ (by decide)
                  · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                  · simp [Q] <;> (try and_intros) <;> linarith
                  · simp [Q] <;> (try and_intros) <;> linarith
                · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (0, 3), (1, 3), (1, 4)], ![(0, 2), (0, 3), (0, 4), (1, 4), (2, 4)], ![(0, 3), (1, 3), (1, 4), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (0, 2), (0, 0), (2, 0), (4, 0)] [(1, 4), (0, 3), (1, 2), (0, 1), (1, 0), (2, 1), (3, 0), (4, 1)] (by decide) (by decide) ?_ ?_ (by decide)
                  · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                  · simp [Q] <;> (try and_intros) <;> linarith
                  · simp [Q] <;> (try and_intros) <;> linarith
                · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (0, 3), (1, 3), (1, 4)], ![(0, 2), (0, 3), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (2, 4), (0, 2), (0, 0), (2, 0), (4, 2), (4, 0)] [(1, 4), (0, 3), (1, 2), (0, 1), (1, 0), (2, 1), (3, 0), (4, 1)] (by decide) (by decide) ?_ ?_ (by decide)
                  · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                  · simp [Q] <;> (try and_intros) <;> linarith
                  · simp [Q] <;> (try and_intros) <;> linarith
            · rcases lt_trichotomy (x0 + x4) (x1 + x3) with g16 | g16 | g16
              · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (1, 3), (0, 2), (0, 0), (2, 0), (3, 1), (4, 0)] [(0, 3), (1, 4), (1, 2), (0, 1), (3, 4), (4, 3), (1, 0), (2, 1), (4, 1), (3, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
              · rcases lt_trichotomy (x0 + x4) (x2 + x2) with g17 | g17 | g17
                · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (0, 4), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (0, 4), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (1, 3), (0, 2), (2, 4), (0, 0), (4, 2), (2, 0), (3, 1), (4, 0)] [(0, 3), (1, 2), (2, 3), (0, 1), (1, 0), (3, 2), (2, 1), (3, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                  · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                  · simp [Q] <;> (try and_intros) <;> linarith
                  · simp [Q] <;> (try and_intros) <;> linarith
                · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (0, 4), (1, 4)], ![(0, 2), (1, 2), (0, 4), (2, 3), (2, 4)], ![(0, 3), (0, 4), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (1, 3), (0, 2), (0, 0), (2, 0), (3, 1), (4, 0)] [(0, 3), (1, 2), (0, 1), (1, 0), (2, 1), (3, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                  · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                  · simp [Q] <;> (try and_intros) <;> linarith
                  · simp [Q] <;> (try and_intros) <;> linarith
                · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (0, 4), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (0, 4), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (1, 3), (2, 4), (0, 2), (0, 0), (2, 0), (4, 2), (3, 1), (4, 0)] [(0, 3), (2, 3), (1, 2), (0, 1), (1, 0), (2, 1), (3, 2), (3, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                  · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                  · simp [Q] <;> (try and_intros) <;> linarith
                  · simp [Q] <;> (try and_intros) <;> linarith
              · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (1, 3), (0, 2), (0, 0), (2, 0), (3, 1), (4, 0)] [(1, 4), (0, 3), (1, 2), (0, 1), (1, 0), (2, 1), (3, 0), (4, 1)] (by decide) (by decide) ?_ ?_ (by decide)
                · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
        · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (3, 3)]] p.1 p.2) ?_ [(0, 4), (1, 3), (2, 4), (0, 0), (4, 2), (3, 1), (4, 0)] [(0, 3), (1, 4), (1, 2), (3, 4), (2, 1), (4, 1), (3, 0)] (by decide) (by decide) ?_ ?_ (by decide)
          · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
          · simp [Q] <;> (try and_intros) <;> linarith
          · simp [Q] <;> (try and_intros) <;> linarith
      · rcases h3.lt_or_eq with h3 | h3
        · rcases lt_trichotomy (x0 + x2) (x1 + x1) with g18 | g18 | g18
          · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (2, 2), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (0, 2), (1, 3), (0, 0), (3, 1), (2, 0), (4, 0)] [(0, 3), (0, 1), (1, 2), (2, 3), (2, 1), (1, 0), (3, 0)] (by decide) (by decide) ?_ ?_ (by decide)
            · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
          · rcases lt_trichotomy (x0 + x4) (x1 + x3) with g19 | g19 | g19
            · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 2), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (2, 2), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (0, 2), (1, 3), (2, 4), (0, 0), (4, 2), (3, 1), (2, 0), (4, 0)] [(0, 3), (1, 4), (0, 1), (3, 4), (2, 3), (4, 3), (1, 0), (4, 1), (3, 0)] (by decide) (by decide) ?_ ?_ (by decide)
              · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
            · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 2), (1, 2), (0, 4), (1, 4)], ![(0, 2), (1, 2), (2, 2), (1, 4), (2, 4)], ![(0, 3), (0, 4), (1, 4), (2, 2), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (0, 2), (1, 3), (0, 0), (3, 1), (2, 0), (4, 0)] [(0, 3), (0, 1), (2, 3), (1, 0), (3, 0)] (by decide) (by decide) ?_ ?_ (by decide)
              · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
            · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 2), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (2, 2), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (0, 2), (1, 3), (0, 0), (3, 1), (2, 0), (4, 0)] [(1, 4), (0, 3), (0, 1), (2, 3), (1, 0), (3, 0), (4, 1)] (by decide) (by decide) ?_ ?_ (by decide)
              · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
          · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (2, 2), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (0, 2), (1, 3), (0, 0), (3, 1), (2, 0), (4, 0)] [(0, 3), (1, 2), (0, 1), (2, 3), (1, 0), (2, 1), (3, 0)] (by decide) (by decide) ?_ ?_ (by decide)
            · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
        · exact absurd (hinj 2 4 (by decide) (by simp; linarith)) (by decide)
    · rcases h2.lt_or_eq with h2 | h2
      · rcases h3.lt_or_eq with h3 | h3
        · rcases lt_trichotomy (x0 + x3) (x1 + x2) with g20 | g20 | g20
          · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (1, 1), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (0, 2), (1, 3), (0, 0), (3, 1), (2, 0), (4, 0)] [(0, 3), (0, 1), (2, 3), (1, 2), (3, 2), (1, 0), (3, 0)] (by decide) (by decide) ?_ ?_ (by decide)
            · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
          · rcases lt_trichotomy (x0 + x4) (x1 + x3) with g21 | g21 | g21
            · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (0, 3), (1, 3), (1, 4)], ![(0, 2), (0, 3), (1, 1), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (2, 4), (0, 2), (0, 0), (2, 0), (4, 2), (4, 0)] [(0, 3), (1, 4), (0, 1), (3, 4), (1, 2), (4, 3), (1, 0), (4, 1), (3, 0)] (by decide) (by decide) ?_ ?_ (by decide)
              · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
            · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (0, 3), (0, 4), (1, 4)], ![(0, 2), (0, 3), (1, 1), (2, 3), (2, 4)], ![(0, 3), (0, 4), (2, 3), (2, 4), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (2, 4), (0, 2), (0, 0), (2, 0), (4, 2), (4, 0)] [(0, 3), (0, 1), (1, 2), (1, 0), (3, 0)] (by decide) (by decide) ?_ ?_ (by decide)
              · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
            · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (0, 3), (1, 3), (1, 4)], ![(0, 2), (0, 3), (1, 1), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (2, 4), (0, 2), (0, 0), (2, 0), (4, 2), (4, 0)] [(1, 4), (0, 3), (0, 1), (1, 2), (1, 0), (3, 0), (4, 1)] (by decide) (by decide) ?_ ?_ (by decide)
              · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
          · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (1, 1), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (2, 4), (1, 3), (0, 2), (0, 0), (2, 0), (3, 1), (4, 2), (4, 0)] [(0, 3), (2, 3), (0, 1), (1, 2), (1, 0), (3, 2), (3, 0)] (by decide) (by decide) ?_ ?_ (by decide)
            · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
        · rcases lt_trichotomy (x0 + x3) (x1 + x2) with g22 | g22 | g22
          · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (1, 1), (1, 4), (1, 3)], ![(0, 3), (1, 3), (1, 4), (3, 3), (3, 4)], ![(0, 4), (1, 4), (1, 3), (3, 4), (3, 3)]] p.1 p.2) ?_ [(0, 4), (0, 2), (1, 3), (0, 0), (3, 1), (2, 0), (4, 0)] [(0, 3), (0, 1), (1, 4), (1, 2), (3, 2), (1, 0), (3, 0)] (by decide) (by decide) ?_ ?_ (by decide)
            · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
          · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 4), (0, 3), (1, 3), (1, 4)], ![(0, 2), (0, 3), (0, 4), (1, 4), (1, 3)], ![(0, 3), (1, 3), (1, 4), (3, 3), (3, 4)], ![(0, 4), (1, 4), (1, 3), (3, 4), (3, 3)]] p.1 p.2) ?_ [(0, 4), (0, 2), (0, 0), (2, 0), (4, 0)] [(0, 3), (0, 1), (1, 2), (1, 0), (3, 0)] (by decide) (by decide) ?_ ?_ (by decide)
            · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
          · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (1, 1), (1, 4), (1, 3)], ![(0, 3), (1, 3), (1, 4), (3, 3), (3, 4)], ![(0, 4), (1, 4), (1, 3), (3, 4), (3, 3)]] p.1 p.2) ?_ [(0, 4), (1, 3), (0, 2), (0, 0), (2, 0), (3, 1), (4, 0)] [(0, 3), (1, 4), (0, 1), (1, 2), (1, 0), (3, 2), (3, 0)] (by decide) (by decide) ?_ ?_ (by decide)
            · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
      · exact absurd (hinj 1 3 (by decide) (by simp; linarith)) (by decide)
  · rcases h1.lt_or_eq with h1 | h1
    · rcases h2.lt_or_eq with h2 | h2
      · rcases h3.lt_or_eq with h3 | h3
        · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 0), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (1, 3), (0, 2), (0, 0), (2, 0), (3, 1), (4, 0)] [(1, 4), (0, 3), (1, 2), (0, 1), (2, 1), (3, 0), (4, 1)] (by decide) (by decide) ?_ ?_ (by decide)
          · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
          · simp [Q] <;> (try and_intros) <;> linarith
          · simp [Q] <;> (try and_intros) <;> linarith
        · rcases lt_trichotomy (x0 + x4) (x2 + x2) with g23 | g23 | g23
          · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 0), (1, 2), (0, 4), (0, 3)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (0, 4), (2, 3), (3, 3), (3, 4)], ![(0, 4), (0, 3), (2, 4), (3, 4), (3, 3)]] p.1 p.2) ?_ [(0, 4), (0, 2), (2, 4), (0, 0), (4, 2), (2, 0), (3, 1)] [(0, 3), (1, 2), (2, 3), (0, 1), (3, 2), (2, 1), (3, 0)] (by decide) (by decide) ?_ ?_ (by decide)
            · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
          · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 0), (1, 2), (0, 4), (0, 3)], ![(0, 2), (1, 2), (0, 4), (2, 3), (2, 4)], ![(0, 3), (0, 4), (2, 3), (3, 3), (3, 4)], ![(0, 4), (0, 3), (2, 4), (3, 4), (3, 3)]] p.1 p.2) ?_ [(0, 4), (0, 2), (0, 0), (2, 0), (3, 1)] [(0, 3), (1, 2), (0, 1), (2, 1), (3, 0)] (by decide) (by decide) ?_ ?_ (by decide)
            · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
          · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 0), (1, 2), (0, 4), (0, 3)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (0, 4), (2, 3), (3, 3), (3, 4)], ![(0, 4), (0, 3), (2, 4), (3, 4), (3, 3)]] p.1 p.2) ?_ [(0, 4), (2, 4), (0, 2), (0, 0), (2, 0), (4, 2), (3, 1)] [(0, 3), (2, 3), (1, 2), (0, 1), (2, 1), (3, 2), (3, 0)] (by decide) (by decide) ?_ ?_ (by decide)
            · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
      · rcases h3.lt_or_eq with h3 | h3
        · rcases lt_trichotomy (x0 + x4) (x2 + x2) with g24 | g24 | g24
          · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 0), (0, 3), (0, 2), (1, 4)], ![(0, 2), (0, 3), (2, 2), (2, 3), (2, 4)], ![(0, 3), (0, 2), (2, 3), (2, 2), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (0, 2), (2, 4), (0, 0), (4, 2), (2, 0), (4, 0)] [(1, 4), (0, 3), (3, 4), (0, 1), (4, 3), (2, 1), (4, 1)] (by decide) (by decide) ?_ ?_ (by decide)
            · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
          · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 0), (0, 3), (0, 2), (1, 4)], ![(0, 2), (0, 3), (0, 4), (1, 4), (2, 4)], ![(0, 3), (0, 2), (1, 4), (0, 4), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (0, 2), (0, 0), (2, 0), (4, 0)] [(1, 4), (0, 3), (0, 1), (2, 1), (4, 1)] (by decide) (by decide) ?_ ?_ (by decide)
            · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
          · refine card_image_P_le ![false, true, false, true, false] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 0), (0, 3), (0, 2), (1, 4)], ![(0, 2), (0, 3), (2, 2), (2, 3), (2, 4)], ![(0, 3), (0, 2), (2, 3), (2, 2), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 4), (2, 4), (0, 2), (0, 0), (2, 0), (4, 2), (4, 0)] [(1, 4), (3, 4), (0, 3), (0, 1), (2, 1), (4, 3), (4, 1)] (by decide) (by decide) ?_ ?_ (by decide)
            · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
        · exact absurd (hinj 2 4 (by decide) (by simp; linarith)) (by decide)
    · exact absurd (hinj 0 2 (by decide) (by simp; linarith)) (by decide)

set_option maxHeartbeats 4000000 in
-- Sign pattern 01011.
theorem case_01011 (x0 x1 x2 x3 x4 : ℝ) (h0 : x0 ≤ x1) (h1 : x1 ≤ x2) (h2 : x2 ≤ x3) (h3 : x3 ≤ x4)
    (hinj : ∀ i j, ![false, true, false, true, true] i = ![false, true, false, true, true] j → ![x0, x1, x2, x3, x4] i = ![x0, x1, x2, x3, x4] j → i = j) :
    (univ.image (P ![false, true, false, true, true] ![x0, x1, x2, x3, x4])).card ≤ (univ.image (Q ![false, true, false, true, true] ![x0, x1, x2, x3, x4])).card := by
  rcases h0.lt_or_eq with h0 | h0
  · rcases h1.lt_or_eq with h1 | h1
    · rcases h2.lt_or_eq with h2 | h2
      · rcases h3.lt_or_eq with h3 | h3
        · rcases lt_trichotomy (x0 + x2) (x1 + x1) with g1 | g1 | g1
          · rcases lt_trichotomy (x0 + x3) (x1 + x2) with g2 | g2 | g2
            · rcases lt_trichotomy (x0 + x4) (x1 + x2) with g3 | g3 | g3
              · refine card_image_P_le ![false, true, false, true, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 2), (1, 4), (1, 3), (0, 0), (3, 1), (4, 1), (2, 0)] [(0, 4), (0, 3), (0, 1), (2, 4), (2, 3), (3, 2), (4, 2), (1, 0), (3, 0), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
              · rcases lt_trichotomy (x1 + x3) (x2 + x2) with g4 | g4 | g4
                · refine card_image_P_le ![false, true, false, true, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (0, 4), (1, 3), (1, 4)], ![(0, 2), (0, 4), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 2), (1, 3), (0, 0), (3, 1), (2, 0)] [(0, 4), (0, 3), (0, 1), (1, 2), (2, 3), (3, 2), (2, 1), (1, 0), (3, 0), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                  · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                  · simp [Q] <;> (try and_intros) <;> linarith
                  · simp [Q] <;> (try and_intros) <;> linarith
                · refine card_image_P_le ![false, true, false, true, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (0, 4), (1, 3), (1, 4)], ![(0, 2), (0, 4), (1, 3), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 2), (1, 3), (0, 0), (3, 1), (2, 0)] [(0, 4), (0, 3), (0, 1), (1, 2), (2, 1), (1, 0), (3, 0), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                  · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                  · simp [Q] <;> (try and_intros) <;> linarith
                  · simp [Q] <;> (try and_intros) <;> linarith
                · refine card_image_P_le ![false, true, false, true, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (0, 4), (1, 3), (1, 4)], ![(0, 2), (0, 4), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 2), (1, 3), (0, 0), (3, 1), (2, 0)] [(0, 4), (0, 3), (0, 1), (2, 3), (1, 2), (2, 1), (3, 2), (1, 0), (3, 0), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                  · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                  · simp [Q] <;> (try and_intros) <;> linarith
                  · simp [Q] <;> (try and_intros) <;> linarith
              · refine card_image_P_le ![false, true, false, true, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(1, 4), (0, 2), (1, 3), (0, 0), (3, 1), (2, 0), (4, 1)] [(0, 4), (0, 3), (0, 1), (1, 2), (2, 1), (1, 0), (3, 0), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
            · rcases lt_trichotomy (x0 + x4) (x2 + x3) with g5 | g5 | g5
              · refine card_image_P_le ![false, true, false, true, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (0, 3), (1, 3), (1, 4)], ![(0, 2), (0, 3), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(1, 4), (0, 2), (3, 4), (0, 0), (4, 3), (2, 0), (4, 1)] [(0, 4), (0, 3), (2, 4), (0, 1), (1, 2), (2, 1), (1, 0), (4, 2), (3, 0), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
              · refine card_image_P_le ![false, true, false, true, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (0, 3), (1, 3), (1, 4)], ![(0, 2), (0, 3), (2, 2), (0, 4), (2, 4)], ![(0, 3), (1, 3), (0, 4), (1, 4), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(1, 4), (0, 2), (0, 0), (2, 0), (4, 1)] [(0, 4), (0, 3), (0, 1), (1, 2), (2, 1), (1, 0), (3, 0), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
              · refine card_image_P_le ![false, true, false, true, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (0, 3), (1, 3), (1, 4)], ![(0, 2), (0, 3), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(1, 4), (3, 4), (0, 2), (0, 0), (2, 0), (4, 3), (4, 1)] [(0, 4), (2, 4), (0, 3), (0, 1), (1, 2), (2, 1), (1, 0), (3, 0), (4, 2), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
            · refine card_image_P_le ![false, true, false, true, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(1, 4), (1, 3), (0, 2), (0, 0), (2, 0), (3, 1), (4, 1)] [(0, 4), (0, 3), (2, 3), (0, 1), (1, 2), (2, 1), (1, 0), (3, 2), (3, 0), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
              · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
          · rcases lt_trichotomy (x0 + x3) (x1 + x2) with g6 | g6 | g6
            · rcases lt_trichotomy (x0 + x4) (x1 + x2) with g7 | g7 | g7
              · refine card_image_P_le ![false, true, false, true, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 2), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 2), (1, 4), (1, 3), (3, 4), (0, 0), (4, 3), (3, 1), (4, 1), (2, 0)] [(0, 4), (0, 3), (0, 1), (2, 4), (2, 3), (3, 2), (4, 2), (1, 0), (3, 0), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
              · refine card_image_P_le ![false, true, false, true, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 2), (0, 4), (1, 3), (1, 4)], ![(0, 2), (0, 4), (1, 4), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 2), (1, 3), (3, 4), (0, 0), (4, 3), (3, 1), (2, 0)] [(0, 4), (0, 3), (0, 1), (2, 3), (3, 2), (1, 0), (3, 0), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
              · refine card_image_P_le ![false, true, false, true, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 2), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(1, 4), (0, 2), (1, 3), (0, 0), (3, 1), (2, 0), (4, 1)] [(0, 4), (0, 3), (0, 1), (2, 3), (3, 2), (1, 0), (3, 0), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
            · rcases lt_trichotomy (x0 + x4) (x2 + x3) with g8 | g8 | g8
              · refine card_image_P_le ![false, true, false, true, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 2), (0, 3), (1, 3), (1, 4)], ![(0, 2), (0, 3), (1, 3), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(1, 4), (0, 2), (3, 4), (0, 0), (4, 3), (2, 0), (4, 1)] [(0, 4), (0, 3), (2, 4), (0, 1), (1, 0), (4, 2), (3, 0), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
              · refine card_image_P_le ![false, true, false, true, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 2), (0, 3), (1, 3), (1, 4)], ![(0, 2), (0, 3), (1, 3), (0, 4), (2, 4)], ![(0, 3), (1, 3), (0, 4), (1, 4), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(1, 4), (0, 2), (0, 0), (2, 0), (4, 1)] [(0, 4), (0, 3), (0, 1), (1, 0), (3, 0), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
              · refine card_image_P_le ![false, true, false, true, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 2), (0, 3), (1, 3), (1, 4)], ![(0, 2), (0, 3), (1, 3), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(1, 4), (3, 4), (0, 2), (0, 0), (2, 0), (4, 3), (4, 1)] [(0, 4), (2, 4), (0, 3), (0, 1), (1, 0), (3, 0), (4, 2), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
            · refine card_image_P_le ![false, true, false, true, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 2), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(1, 4), (1, 3), (0, 2), (0, 0), (2, 0), (3, 1), (4, 1)] [(0, 4), (0, 3), (2, 3), (0, 1), (1, 0), (3, 2), (3, 0), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
              · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
          · rcases lt_trichotomy (x0 + x3) (x1 + x2) with g9 | g9 | g9
            · refine card_image_P_le ![false, true, false, true, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 2), (1, 3), (0, 0), (3, 1), (2, 0)] [(0, 4), (0, 3), (1, 2), (0, 1), (2, 3), (3, 2), (1, 0), (2, 1), (3, 0), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
              · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
            · rcases lt_trichotomy (x0 + x4) (x2 + x3) with g10 | g10 | g10
              · refine card_image_P_le ![false, true, false, true, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (0, 3), (1, 3), (1, 4)], ![(0, 2), (0, 3), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(1, 4), (0, 2), (3, 4), (0, 0), (4, 3), (2, 0), (4, 1)] [(0, 4), (0, 3), (1, 2), (0, 1), (1, 0), (2, 1), (3, 0), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
              · refine card_image_P_le ![false, true, false, true, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (0, 3), (1, 3), (1, 4)], ![(0, 2), (0, 3), (2, 2), (0, 4), (2, 4)], ![(0, 3), (1, 3), (0, 4), (1, 4), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(1, 4), (0, 2), (0, 0), (2, 0), (4, 1)] [(0, 4), (0, 3), (1, 2), (0, 1), (1, 0), (2, 1), (3, 0), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
              · refine card_image_P_le ![false, true, false, true, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (0, 3), (1, 3), (1, 4)], ![(0, 2), (0, 3), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(1, 4), (3, 4), (0, 2), (0, 0), (2, 0), (4, 3), (4, 1)] [(0, 4), (2, 4), (0, 3), (1, 2), (0, 1), (1, 0), (2, 1), (3, 0), (4, 2), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
                · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
                · simp [Q] <;> (try and_intros) <;> linarith
            · refine card_image_P_le ![false, true, false, true, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(1, 4), (1, 3), (0, 2), (0, 0), (2, 0), (3, 1), (4, 1)] [(0, 4), (0, 3), (1, 2), (0, 1), (1, 0), (2, 1), (3, 0), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
              · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
        · exact absurd (hinj 3 4 (by decide) (by simp; linarith)) (by decide)
      · rcases h3.lt_or_eq with h3 | h3
        · rcases lt_trichotomy (x0 + x2) (x1 + x1) with g11 | g11 | g11
          · refine card_image_P_le ![false, true, false, true, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (2, 2), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 2), (1, 3), (0, 0), (3, 1), (2, 0)] [(0, 4), (0, 3), (0, 1), (1, 2), (2, 3), (2, 1), (1, 0), (3, 0), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
            · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
          · rcases lt_trichotomy (x0 + x4) (x1 + x2) with g12 | g12 | g12
            · refine card_image_P_le ![false, true, false, true, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 2), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (2, 2), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 2), (1, 4), (1, 3), (3, 4), (0, 0), (4, 3), (3, 1), (4, 1), (2, 0)] [(0, 4), (0, 3), (0, 1), (2, 4), (2, 3), (4, 2), (1, 0), (3, 0), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
              · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
            · refine card_image_P_le ![false, true, false, true, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 2), (0, 4), (1, 3), (1, 4)], ![(0, 2), (0, 4), (1, 4), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (1, 4), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 2), (1, 3), (0, 0), (3, 1), (2, 0)] [(0, 4), (0, 3), (0, 1), (2, 3), (1, 0), (3, 0), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
              · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
            · refine card_image_P_le ![false, true, false, true, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 2), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (2, 2), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(1, 4), (0, 2), (1, 3), (0, 0), (3, 1), (2, 0), (4, 1)] [(0, 4), (0, 3), (0, 1), (2, 3), (1, 0), (3, 0), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
              · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
          · refine card_image_P_le ![false, true, false, true, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (2, 2), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 2), (1, 3), (0, 0), (3, 1), (2, 0)] [(0, 4), (0, 3), (1, 2), (0, 1), (2, 3), (1, 0), (2, 1), (3, 0), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
            · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
        · exact absurd (hinj 3 4 (by decide) (by simp; linarith)) (by decide)
    · rcases h2.lt_or_eq with h2 | h2
      · rcases h3.lt_or_eq with h3 | h3
        · rcases lt_trichotomy (x0 + x3) (x1 + x2) with g13 | g13 | g13
          · refine card_image_P_le ![false, true, false, true, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (1, 1), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(0, 2), (1, 3), (0, 0), (3, 1), (2, 0)] [(0, 4), (0, 3), (0, 1), (2, 3), (1, 2), (3, 2), (1, 0), (3, 0), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
            · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
          · rcases lt_trichotomy (x0 + x4) (x2 + x3) with g14 | g14 | g14
            · refine card_image_P_le ![false, true, false, true, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (0, 3), (1, 3), (1, 4)], ![(0, 2), (0, 3), (1, 1), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(1, 4), (0, 2), (3, 4), (0, 0), (4, 3), (2, 0), (4, 1)] [(0, 4), (0, 3), (2, 4), (0, 1), (1, 2), (1, 0), (4, 2), (3, 0), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
              · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
            · refine card_image_P_le ![false, true, false, true, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (0, 3), (1, 3), (1, 4)], ![(0, 2), (0, 3), (1, 1), (0, 4), (2, 4)], ![(0, 3), (1, 3), (0, 4), (1, 4), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(1, 4), (0, 2), (0, 0), (2, 0), (4, 1)] [(0, 4), (0, 3), (0, 1), (1, 2), (1, 0), (3, 0), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
              · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
            · refine card_image_P_le ![false, true, false, true, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (0, 3), (1, 3), (1, 4)], ![(0, 2), (0, 3), (1, 1), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(1, 4), (3, 4), (0, 2), (0, 0), (2, 0), (4, 3), (4, 1)] [(0, 4), (2, 4), (0, 3), (0, 1), (1, 2), (1, 0), (3, 0), (4, 2), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
              · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
              · simp [Q] <;> (try and_intros) <;> linarith
          · refine card_image_P_le ![false, true, false, true, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (1, 1), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (1, 1), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(1, 4), (1, 3), (0, 2), (0, 0), (2, 0), (3, 1), (4, 1)] [(0, 4), (0, 3), (2, 3), (0, 1), (1, 2), (1, 0), (3, 2), (3, 0), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
            · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
        · exact absurd (hinj 3 4 (by decide) (by simp; linarith)) (by decide)
      · exact absurd (hinj 1 3 (by decide) (by simp; linarith)) (by decide)
  · rcases h1.lt_or_eq with h1 | h1
    · rcases h2.lt_or_eq with h2 | h2
      · rcases h3.lt_or_eq with h3 | h3
        · refine card_image_P_le ![false, true, false, true, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 0), (1, 2), (1, 3), (1, 4)], ![(0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], ![(0, 3), (1, 3), (2, 3), (3, 3), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(1, 4), (1, 3), (0, 2), (0, 0), (2, 0), (3, 1), (4, 1)] [(0, 4), (0, 3), (1, 2), (0, 1), (2, 1), (3, 0), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
          · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
          · simp [Q] <;> (try and_intros) <;> linarith
          · simp [Q] <;> (try and_intros) <;> linarith
        · exact absurd (hinj 3 4 (by decide) (by simp; linarith)) (by decide)
      · rcases h3.lt_or_eq with h3 | h3
        · rcases lt_trichotomy (x0 + x4) (x2 + x3) with g15 | g15 | g15
          · refine card_image_P_le ![false, true, false, true, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 0), (0, 3), (0, 2), (1, 4)], ![(0, 2), (0, 3), (2, 2), (2, 3), (2, 4)], ![(0, 3), (0, 2), (2, 3), (2, 2), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(1, 4), (0, 2), (3, 4), (0, 0), (4, 3), (2, 0), (4, 1)] [(0, 4), (0, 3), (2, 4), (0, 1), (4, 2), (2, 1), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
            · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
          · refine card_image_P_le ![false, true, false, true, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 0), (0, 3), (0, 2), (1, 4)], ![(0, 2), (0, 3), (1, 4), (0, 4), (2, 4)], ![(0, 3), (0, 2), (0, 4), (1, 4), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(1, 4), (0, 2), (0, 0), (2, 0), (4, 1)] [(0, 4), (0, 3), (0, 1), (2, 1), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
            · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
          · refine card_image_P_le ![false, true, false, true, true] ![x0, x1, x2, x3, x4] (fun p => ![![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], ![(0, 1), (0, 0), (0, 3), (0, 2), (1, 4)], ![(0, 2), (0, 3), (2, 2), (2, 3), (2, 4)], ![(0, 3), (0, 2), (2, 3), (2, 2), (3, 4)], ![(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)]] p.1 p.2) ?_ [(1, 4), (3, 4), (0, 2), (0, 0), (2, 0), (4, 3), (4, 1)] [(0, 4), (2, 4), (0, 3), (0, 1), (2, 1), (4, 2), (4, 0)] (by decide) (by decide) ?_ ?_ (by decide)
            · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
            · simp [Q] <;> (try and_intros) <;> linarith
        · exact absurd (hinj 3 4 (by decide) (by simp; linarith)) (by decide)
    · exact absurd (hinj 0 2 (by decide) (by simp; linarith)) (by decide)


end SignedSumDiff

end MetaMathlibExt
