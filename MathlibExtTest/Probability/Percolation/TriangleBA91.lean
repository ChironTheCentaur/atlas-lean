/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.TriangleBA91

/-!
# Tests for `MathlibExt.Probability.Percolation.TriangleBA91`

* The finite-triangle inequality gives `M(p_c, h) ≤ C √h` and `δ = 2` on `ℤ⁷`.
* The algebraic core on explicit numbers.
-/

@[expose] public section

open Set Filter Topology StatMech StatMech.Percolation StatMech.Lattice

namespace MathlibExtTest.Probability.Percolation.TriangleBA91

/-- The magnetization bound on `ℤ⁷` from Barsky–Aizenman (3.20). -/
example (hP : tba_BA91Prop31 7) : tmg_BarskyAizenmanMag 7 :=
  tba_barskyAizenmanMag (by norm_num) hP

/-- `δ = 2` on `ℤ⁷` from Barsky–Aizenman (3.20) and the triangle condition. -/
example (hP : tba_BA91Prop31 7) (hT : tri_TriangleCondition 7) :
    Tendsto (fun n : ℕ => Real.log (tbd_tail 7 (pc 7) n) / Real.log n) atTop (𝓝 (-1 / 2)) :=
  tba_delta_eq_two (by norm_num) hP hT

/-- The core with `ε = 2`, `c₁ = c₂ = 1`, `a = 1`, `m = 1/2`, `h = 1/16`, `M = 1/2`, `H = 1`:
the correction terms are absorbed and `M² H ≤ M`. -/
example : (2 : ℝ) / 2 * (1 / 2) ^ 2 * 1 ≤ 1 / 2 :=
  tba_core (c₁ := 1) (c₂ := 1) (a := 1) (m := 1 / 2) (h := 1 / 16) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num)

end MathlibExtTest.Probability.Percolation.TriangleBA91
