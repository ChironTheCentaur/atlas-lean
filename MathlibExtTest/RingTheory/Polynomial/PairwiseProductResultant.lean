/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Polynomial.PairwiseProductResultant

namespace MetaMathlibExt

open Polynomial

/-- Two equal roots in the second family give a squared factor and an even resultant sign. -/
example (a b : ℚ) :
    (1 - C (a * b) * X) ^ 2 =
      resultant (1 - C (C a) * X) ((X - C (C b * X)) ^ 2) 1 2 := by
  have h := prod_one_sub_mul_eq_resultant 1 2 (fun _ ↦ a) (fun _ ↦ b)
  rw [Fin.prod_univ_one, Fin.prod_univ_two, Fin.prod_univ_one, Fin.prod_univ_two] at h
  rw [sq, sq, h]
  norm_num

/-- An empty second family gives the unit polynomial for every first family. -/
example (m : ℕ) (α : Fin m → ℚ) :
    1 = resultant (∏ i, (1 - C (C (α i)) * X)) 1 m 0 := by
  simpa only [Fin.prod_univ_zero, Finset.prod_const_one, Nat.mul_zero, pow_zero, one_mul]
    using prod_one_sub_mul_eq_resultant m 0 α Fin.elim0

end MetaMathlibExt
