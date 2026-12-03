/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.LaceBoxLimit

/-!
# Tests for `MathlibExt.Probability.Percolation.LaceBoxLimit`

* The convolution theorem and the step-sum transform instantiate.
* The two narrower named `Prop`s give `lbc_BoxLimit` and the P37 target.
-/

@[expose] public section

namespace StatMech.Percolation

open StatMech.Lattice

example {d : ℕ} {f g : Site d → ℝ} (hf : Summable fun x => |f x|)
    (hg : Summable fun x => |g x|) (k : Fin d → ℝ) :
    htc_ft (lbx_conv f g) k = htc_ft f k * htc_ft g k :=
  lbx_ft_conv hf hg k

example {d : ℕ} (k : Fin d → ℝ) :
    ∑ e : Fin d × Bool, htc_e k (lbx_step e) = ((2 * d * htc_Dhat k : ℝ) : ℂ) :=
  lbx_sum_e_step k

example {d : ℕ} (hd : 0 < d) (hC : lbx_BoxConvergence d) (hX : lbx_XSpaceIdentity d) :
    lbc_BoxLimit d :=
  lbx_boxLimit hd hC hX

example {K A : ℝ} (hK : 0 < K) (hA : 0 ≤ A) {d₀ : ℕ}
    (h : ∀ d ≥ d₀, lbx_BoxConvergence d ∧ lbx_XSpaceIdentity d ∧ lbc_DiagramBounds d K A ∧
      lbc_F3Improvement d K) :
    ∃ d₁ : ℕ, ∀ d ≥ d₁, tri_TriangleCondition d :=
  lbx_triangleCondition hK hA h

end StatMech.Percolation
