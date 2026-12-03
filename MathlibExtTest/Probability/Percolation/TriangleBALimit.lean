/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.TriangleBALimit

/-!
# Tests for `MathlibExt.Probability.Percolation.TriangleBALimit`

* The L-shaped path from `x ∈ Λ_L` stays in `Λ_{L+R}`.
* `M_N - (e^h - 1) H_N` is the averaged two-green probability.
* Barsky–Aizenman (1991) Proposition 3.1 and `δ = 2` on `ℤ²` and `ℤ³`, with no named hypothesis.
-/

@[expose] public section

open Set Filter Topology StatMech StatMech.Percolation StatMech.Lattice
open scoped NNReal ENNReal

namespace MathlibExtTest.Probability.Percolation.TriangleBALimit

example {x : Site 2} (hx : x ∈ box 2 4) (R : ℕ) : tbl_path x 0 1 R R ∈ box 2 (4 + R) :=
  tbz_path_mem_box (by decide) hx R (by omega)

example (N : ℕ) (h : ℝ) :
    tbg_gAvg (boxFinset 3 N) (1 - Real.exp (-h)) (fun G =>
        (bernoulliProductMeasure (E := Sym2 (Site 3)) ((1 / 4 : ℝ)).toNNReal
          (by rw [Real.toNNReal_le_one]; norm_num)).real (tbb_twoGreen (boxFinset 3 N) G)) =
      tmb_magBox 3 N (1 / 4) h - (Real.exp h - 1) * tmb_magBoxH 3 N (1 / 4) h :=
  tbz_twoGreen_avg_eq (by norm_num) _ N h

example : tba_BA91Prop31 2 := tbz_BA91Prop31 le_rfl

example : tba_BA91Prop31 3 := tbz_BA91Prop31 (by norm_num)

example (hT : tri_TriangleCondition 3) :
    Tendsto (fun n : ℕ => Real.log (tbd_tail 3 (pc 3) n) / Real.log n) atTop (𝓝 (-1 / 2)) :=
  tbz_delta_eq_two (by norm_num) hT

end MathlibExtTest.Probability.Percolation.TriangleBALimit
