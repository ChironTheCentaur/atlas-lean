/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.LaceBootstrapClosure

/-!
# Tests for `MathlibExt.Probability.Percolation.LaceBootstrapClosure`

* `β_d = O(1/d)` instantiates at `d = 24`.
* The geometric majorants instantiate at `x = 1/4`.
* The three named `Prop`s give `lsb_LaceInput` and the P37 target.
-/

@[expose] public section

namespace StatMech.Percolation

example : lbc_beta 24 ≤ (lsb_C 1 2 + lsb_C 1 3) / (24 : ℕ) := lbc_beta_le le_rfl

example (N : ℕ) : (1 / 4 : ℝ) ^ max N 1 ≤ 2 * (1 / 4) * (1 / 2) ^ N :=
  lbc_pow_max_le (by norm_num) (by norm_num) N

example (N : ℕ) : (1 / 4 : ℝ) ^ max (N - 1) 1 ≤ 8 * (1 / 4) * (1 / 2) ^ N :=
  lbc_pow_max_pred_le (by norm_num) (by norm_num) N

example {d : ℕ} (hd : 0 < d) {K A : ℝ} (hA : 0 ≤ A) (hs : A * lbc_beta d ≤ 1 / 64)
    (hL : lbc_BoxLimit d) (hD : lbc_DiagramBounds d K A) (hF : lbc_F3Improvement d K) :
    lsb_LaceInput d K :=
  lbc_laceInput hd hA hs hL hD hF

example {K A : ℝ} (hK : 0 < K) (hA : 0 ≤ A) {d₀ : ℕ}
    (h : ∀ d ≥ d₀, lbc_BoxLimit d ∧ lbc_DiagramBounds d K A ∧ lbc_F3Improvement d K) :
    ∃ d₁ : ℕ, ∀ d ≥ d₁, tri_TriangleCondition d :=
  lbc_triangleCondition hK hA h

end StatMech.Percolation
