/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.Ising4DTorusBubbleLog

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.Ising4DTorusBubbleLog`

* The cutoff bound applies on every dyadic 4D torus at `β = 1`.
* The bubble is sandwiched between its zero mode and the cutoff bound, so the nonzero-mode
  contribution is at most `(27 / 16) β⁻² log(1 + 16 β² χ_T²)`.
* The elementary telescoping estimate on a concrete instance.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.Ising4DTorusBubbleLog

open _root_.StatMech.Ising _root_.StatMech.Ising.Infrared _root_.StatMech.Ising.Triviality

/-- At `β = 1` on the smallest dyadic 4D torus. -/
example :
    ∑ z : IsingDyadicTorus 4 0, (isingTorusTwoPoint (d := 4) (k := 0) 1 0 z) ^ 2 ≤
      (∑ z : IsingDyadicTorus 4 0, isingTorusTwoPoint (d := 4) (k := 0) 1 0 z) ^ 2 /
          (Fintype.card (IsingDyadicTorus 4 0) : ℝ) +
        (27 / 16) / 1 ^ 2 *
          Real.log (1 + 16 * 1 ^ 2 *
            (∑ z : IsingDyadicTorus 4 0, isingTorusTwoPoint (d := 4) (k := 0) 1 0 z) ^ 2) :=
  isingTorus_bubble_cutoff_log_dim_four (k := 0) one_pos

/-- The excess of the bubble over its zero mode is between `0` and the logarithmic term. -/
lemma bubble_excess_mem {k : ℕ} {beta : ℝ} (hbeta : 0 < beta) :
    0 ≤ ∑ z : IsingDyadicTorus 4 k, (isingTorusTwoPoint (d := 4) (k := k) beta 0 z) ^ 2 -
        (∑ z : IsingDyadicTorus 4 k, isingTorusTwoPoint (d := 4) (k := k) beta 0 z) ^ 2 /
          (Fintype.card (IsingDyadicTorus 4 k) : ℝ) ∧
      ∑ z : IsingDyadicTorus 4 k, (isingTorusTwoPoint (d := 4) (k := k) beta 0 z) ^ 2 -
        (∑ z : IsingDyadicTorus 4 k, isingTorusTwoPoint (d := 4) (k := k) beta 0 z) ^ 2 /
          (Fintype.card (IsingDyadicTorus 4 k) : ℝ) ≤
        (27 / 16) / beta ^ 2 *
          Real.log (1 + 16 * beta ^ 2 *
            (∑ z : IsingDyadicTorus 4 k, isingTorusTwoPoint (d := 4) (k := k) beta 0 z) ^ 2) := by
  have hlo := isingTorus_bubble_ge_zeroMode (d := 4) (k := k) beta
  have hhi := isingTorus_bubble_cutoff_log_dim_four (k := k) hbeta
  constructor <;> linarith

/-- Telescoping estimate with `b = c = 1`, `M = 3`: `1/2 + 8/17 + 27/82 ≤ log 82`. -/
example : ∑ r ∈ Finset.range 3, ((r : ℝ) + 1) ^ 3 / (1 + 1 * ((r : ℝ) + 1) ^ 4) ≤
    Real.log (1 + 1 * ((3 : ℕ) : ℝ) ^ 4 / 1) / 1 :=
  itb_sum_le_log 3 one_pos one_pos

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.Ising4DTorusBubbleLog
