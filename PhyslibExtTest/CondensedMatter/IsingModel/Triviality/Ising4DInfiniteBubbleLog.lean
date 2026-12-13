/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.Ising4DInfiniteBubbleLog

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.Ising4DInfiniteBubbleLog`

* `Ising4DBubbleLogBound` holds at `β₀ = 1` with no hypothesis.
* Below `β_c(4)` the bubble is finite, nonnegative and at most `A + K log χ` with the constants
  of `isingBubble_le_log_susc_dim_four`.
* The elementary logarithm estimate on a concrete instance.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.Ising4DInfiniteBubbleLog

open _root_.StatMech.Ising _root_.StatMech.Ising.Triviality

/-- The named hypothesis of `Ising4DLogCorrections` holds at `β₀ = 1`. -/
example : Ising4DBubbleLogBound 1
    ((27 / 8) / 1 ^ 2 * (Real.log (1 + 4 * _root_.StatMech.Ising.betaC 4) + Real.log (3 * 33 ^ 4)))
    ((27 / 2) / 1 ^ 2) :=
  ising4DBubbleLogBound_of_pos one_pos

/-- An existential form usable by any downstream `Ising4DBubbleLogBound` consumer. -/
lemma exists_bubbleLogBound {beta0 : ℝ} (hbeta0 : 0 < beta0) :
    ∃ A K : ℝ, 0 < K ∧ Ising4DBubbleLogBound beta0 A K :=
  ⟨_, _, by positivity, ising4DBubbleLogBound_of_pos hbeta0⟩

/-- Below `β_c(4)`: `0 ≤ B(β)`, `1 ≤ χ(β)`, and the explicit log bound. -/
lemma bubble_sandwich {beta : ℝ} (hbeta : 0 < beta) (hlt : beta < _root_.StatMech.Ising.betaC 4) :
    0 ≤ isingBubble 4 beta ∧ 1 ≤ isingSusc 4 beta ∧
      isingBubble 4 beta ≤
        (27 / 8) / beta ^ 2 * (Real.log (1 + 4 * beta) + Real.log (3 * 33 ^ 4)) +
          (27 / 2) / beta ^ 2 * Real.log (isingSusc 4 beta) :=
  ⟨isingBubble_nonneg 4 beta,
    (isingSusc_summable_subcritical (by norm_num) hbeta.le hlt).2.1,
    isingBubble_le_log_susc_dim_four hbeta hlt⟩

/-- `n = 16`, `χ = 1`: `log(1 + 2 · 33⁴) ≤ log(3 · 33⁴) + 4 log 1`. -/
example : Real.log (1 + 2 * (2 * 16 + 1) ^ 4) ≤ Real.log (3 * 33 ^ 4) + 4 * Real.log 1 :=
  i4b_log_bound le_rfl (by norm_num) (by norm_num)

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.Ising4DInfiniteBubbleLog
