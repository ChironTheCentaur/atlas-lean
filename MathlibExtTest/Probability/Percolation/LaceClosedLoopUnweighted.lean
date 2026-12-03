/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.LaceClosedLoopUnweighted

/-!
# Tests for `MathlibExt.Probability.Percolation.LaceClosedLoopUnweighted`

* The unweighted half of `lcz_DiagramSumsNMu` at `d = 32` and `A = lcu_A0`.
* The capstone at `K = 8000` with `A = max (288 + 256 · 8000 · lwm_Q) lcu_A0`: the mean-field
  exponents for large `d` follow from the weighted closed-loop sums alone.
-/

@[expose] public section

namespace StatMech.Percolation

/-- The unweighted closed-loop sums at `d = 32`, `A = lcu_A0`, `p = 0`, on every box. -/
example (n N : ℕ) :
    ∑ x : lbc_Box 32 n,
        lzd_top (lbc_boxQ 32 n 0) (lzd_t 32 0 n)
          (lcz_H (lbc_boxQ 32 n 0) (lzd_t 32 0 n) x N) (lzd_o 32 n) ≤
      (lcu_A0 * lbc_beta 32) ^ (N + 1) :=
  lcu_boxDiagramSums le_rfl le_rfl le_rfl (pc_pos (by norm_num)) (by simp [lsb_f1])
    ((ltb_f2_abs_zero (d := 32) (by norm_num)).trans (by norm_num)) n N

/-- The capstone from the weighted half alone. -/
example (d₀ : ℕ)
    (h : ∀ d ≥ d₀, lcu_WeightedDiagramSumsNMu d 8000 (max (288 + 256 * 8000 * lwm_Q) lcu_A0)) :
    ∃ d₁ : ℕ, ∀ d ≥ d₁, hdp_MeanFieldExponents d :=
  lcu_highDimPercolation_of_weighted le_rfl (le_max_left _ _) (le_max_right _ _) h

end StatMech.Percolation
