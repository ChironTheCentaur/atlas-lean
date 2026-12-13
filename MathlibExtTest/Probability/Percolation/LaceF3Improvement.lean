/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.LaceF3Improvement

/-!
# Tests for `MathlibExt.Probability.Percolation.LaceF3Improvement`

* The real-variable pieces instantiate on concrete values.
* The two named `Prop`s give the `f₃` improvement and the P37 target.
-/

@[expose] public section

namespace StatMech.Percolation

example : (1 - Real.cos (1 + 2)) ≤ 2 * (1 - Real.cos 1) + 2 * (1 - Real.cos 2) :=
  lbf_one_sub_cos_add_le 1 2

example {Q : ℝ} (h : ∀ t : ℝ, 0 < t → |Q| ≤ t * 1 + 1 / t) : Q ^ 2 ≤ 4 * 1 * 1 :=
  lbf_sq_le_of_forall zero_le_one zero_le_one h

example {d : ℕ} (hd : 0 < d) (k l : Fin d → ℝ) :
    |lsb_lap htc_Dhat k l| ≤ 2 * 1 * (1 - htc_Dhat k) :=
  lbf_abs_lap_Dhat_le hd k l

example {d : ℕ} (hd : 0 < d) {K A : ℝ} (hA : 0 ≤ A) (hs : A * lbc_beta d ≤ 1 / 64)
    (hK : 1000 ≤ K) (hL : lbc_BoxLimit d) (hD : lbc_DiagramBounds d K A) :
    lbc_F3Improvement d K :=
  lbf_F3Improvement hd hA hs hK hL hD

example {K A : ℝ} (hK : 1000 ≤ K) (hA : 0 ≤ A) {d₀ : ℕ}
    (h : ∀ d ≥ d₀, lbc_BoxLimit d ∧ lbc_DiagramBounds d K A) :
    ∃ d₁ : ℕ, ∀ d ≥ d₁, tri_TriangleCondition d :=
  lbf_triangleCondition hK hA h

end StatMech.Percolation
