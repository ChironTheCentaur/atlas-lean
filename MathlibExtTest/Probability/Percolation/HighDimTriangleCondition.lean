/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.HighDimTriangleCondition

/-!
# Tests for `MathlibExt.Probability.Percolation.HighDimTriangleCondition`

* The sup norm and the spread-out graph on small examples.
* `∇(p) ≤ ‖τ_p‖_{3/2}³` with no hypotheses.
* The triangle condition in `d = 7` from the `x`-space infrared bound, in both models.
-/

@[expose] public section

open StatMech StatMech.Percolation StatMech.Lattice
open scoped NNReal ENNReal

namespace MathlibExtTest.Probability.Percolation.HighDimTriangleCondition

example : htc_supNorm (d := 2) ![3, -5] = 5 := by decide

example : (htc_soGraph 2 1).Adj ![0, 0] ![1, -1] :=
  ⟨by decide, fun i => by fin_cases i <;> decide⟩

example : ¬ (htc_soGraph 2 1).Adj ![0, 0] ![2, 0] :=
  fun h => absurd (h.2 0) (by decide)

example (p : ℝ) : tri_triangle 3 p ≤ (∑' x : Site 3, htc_sqrtConn 3 p x ^ 3) ^ 2 :=
  htc_triangle_le p

example (h : htc_XSpaceIRBound 7) : tri_TriangleCondition 7 :=
  htc_triangleCondition_of_xSpaceIR (by norm_num) h

example (h : htc_SpreadOutXSpaceIR 7) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, htc_soTriangle 7 L (htc_soPc 7 L) < ⊤ :=
  htc_soTriangleCondition_of_xSpaceIR (by norm_num) h

example (L : ℕ) (p : ℝ) (x y : Site 7) :
    htc_soConn 7 L p x y = htc_soConn 7 L p (origin 7) (y - x) :=
  htc_soConn_sub L p x y

end MathlibExtTest.Probability.Percolation.HighDimTriangleCondition
