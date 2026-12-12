/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.PlagneMinNsmul

open Finset MetaMathlibExt
open scoped Pointwise

-- Kneser's theorem specialises to a bound with the trivial stabilizer.
example (s t : Finset (ZMod 7)) :
    #(s + (s + t).addStab) + #(t + (s + t).addStab) ≤ #(s + t) + #(s + t).addStab :=
  add_kneser s t

-- A `k`-element set always has `|hA| ≥ (h ⌈k/d⌉ - h + 1) d` for some divisor `d`.
example (A : Finset (ZMod 12)) (hA : A.Nonempty) :
    ∃ d ∈ (12 : ℕ).divisors, (3 * ((#A + d - 1) / d) - 3 + 1) * d ≤ #(3 • A) :=
  exists_dvd_le_card_nsmul_zmod A hA 3 (by decide)

-- The subgroup of order `d = 3` in `ZMod 6` gives a 3-element set with `|2A| = 3`.
example : ∃ A : Finset (ZMod 6), #A = 3 ∧ #(2 • A) ≤ 3 := by
  simpa using exists_card_nsmul_le_zmod (k := 3) (d := 3) (by decide) (by decide) (by decide) 2

-- Plagne's theorem in the concrete case `m = 6`, `k = 3`, `h = 2`.
example :
    sInf ((fun A : Finset (ZMod 6) => (2 • A).card) '' {A | A.card = 3}) =
      sInf ((fun d => (2 * ((3 + d - 1) / d) - 2 + 1) * d) '' ((6 : ℕ).divisors : Set ℕ)) :=
  plagne_min_nsmul_card 6 3 2 (by decide) (by decide) (by decide)
