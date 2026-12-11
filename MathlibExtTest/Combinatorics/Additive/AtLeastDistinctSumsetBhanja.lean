/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.AtLeastDistinctSumsetInt
import MathlibExt.Combinatorics.Additive.AtLeastDistinctSumsetZMod

open Finset MetaMathlibExt
open scoped Pointwise

-- Restricted sumsets of integers: `|2^A| ≥ 2(|A| - 2) + 1`.
example (A : Finset ℤ) (hA : 2 ≤ #A) : 2 * (#A - 2) + 1 ≤ #(restrictedSumset 2 A) :=
  card_restrictedSumset_ge_int A 2 (by decide) hA

-- Iterated sumsets of integers: `|3A| ≥ 3(|A| - 1) + 1`.
example (A : Finset ℤ) (hA : A.Nonempty) : 3 * (#A - 1) + 1 ≤ #(3 • A) :=
  card_nsmul_ge_int A hA 3

-- The lower bound of Theorem 12 for `h = 3`, `r = 2`.
example (A : Finset ℤ) (hA : A.Nonempty) (hk : 2 ≤ #A) :
    3 * (#A - 1) - 2 * (2 - 1) + 1 ≤ #(atLeastDistinctSumset 3 2 A) :=
  (atLeastDistinctSumset_card_ge_int A hA 2 3 (by decide) hk (by decide) (by decide)).1

-- Sharpness in Theorem 9 modulo `7`: a 3-element set with `|3^(≥2) A| = 3 * 2 - 2 + 1 = 5`.
example : ∃ A : Finset (ZMod 7), #A = 3 ∧ #(atLeastDistinctSumset 3 2 A) = 5 :=
  (atLeastDistinctSumset_card_ge_zmod (p := 7) Nat.prime_seven).2 3 2 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
