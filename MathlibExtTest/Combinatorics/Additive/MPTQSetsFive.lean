/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.MPTQSetsFive

open MetaMathlibExt

/-- Any five distinct real numbers, of any signs, form a set that is not an MPTQ set. -/
example (a b c d e : ℝ) (h : ({a, b, c, d, e} : Finset ℝ).card = 5) :
    ¬ IsMPTQSet {a, b, c, d, e} :=
  not_isMPTQSet_of_card_eq_five h

/-- The counting core on its own: a geometric progression of positive reals, given by its
logarithms `0, 1, 2, 3, 4`. -/
example : (Finset.univ.image (SignedSumDiff.P (fun _ : Fin 5 => false) ![0, 1, 2, 3, 4])).card ≤
    (Finset.univ.image (SignedSumDiff.Q (fun _ : Fin 5 => false) ![0, 1, 2, 3, 4])).card :=
  SignedSumDiff.card_image_P_le_five _ _ (by intro i j h; fin_cases i <;> fin_cases j <;>
    simp_all [Fin.le_def] <;> norm_num) (by intro i j _ h; fin_cases i <;> fin_cases j <;> simp_all)
