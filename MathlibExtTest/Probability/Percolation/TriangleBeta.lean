/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.TriangleBeta

/-!
# Tests for `MathlibExt.Probability.Percolation.TriangleBeta`

* The Barsky–Aizenman bound `θ(p) ≤ C (p - p_c)` on `ℤ²` and `ℤ³`, with no named hypothesis.
* `β = 1` on `ℤ³` under the triangle condition.
-/

@[expose] public section

open Set Filter Topology StatMech StatMech.Percolation StatMech.Lattice
open scoped NNReal ENNReal

namespace MathlibExtTest.Probability.Percolation.TriangleBeta

example : tbd_BarskyAizenmanTheorem 2 := tbe_barskyAizenmanTheorem le_rfl

example : tbd_BarskyAizenmanTheorem 3 := tbe_barskyAizenmanTheorem (by norm_num)

example (hT : tri_TriangleCondition 3) :
    Tendsto (fun p => Real.log (tbd_theta 3 p) / Real.log (p - pc 3)) (𝓝[>] (pc 3 : ℝ))
      (𝓝 1) :=
  tbe_beta_eq_one (by norm_num) hT

end MathlibExtTest.Probability.Percolation.TriangleBeta
