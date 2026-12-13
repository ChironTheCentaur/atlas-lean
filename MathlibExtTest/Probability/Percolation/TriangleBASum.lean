/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.TriangleBASum

/-!
# Tests for `MathlibExt.Probability.Percolation.TriangleBASum`

* The open triangle is bounded by the triangle, at any displacement.
* Lemma 3.4 summed over the box of radius `2` in `ℤ²`, with `M̄ = 1` and `a = b = 0`.
-/

@[expose] public section

open Set Filter Topology StatMech StatMech.Percolation StatMech.Lattice
open scoped NNReal ENNReal

namespace MathlibExtTest.Probability.Percolation.TriangleBASum

/-- `∇_p(c) ≤ ∇_p` in `ℤ³` at `p = 1/4`. -/
example (c : Site 3) : anT_openTriangle 3 (1 / 4) c ≤ tri_triangle 3 (1 / 4) :=
  tbx_openTriangle_le_triangle _ c

/-- Each box connection probability is at most its infinite-volume value. -/
example (a b : Site 2) :
    tbx_tau (1 / 2 : ℝ≥0) (by norm_num) (boxFinset 2 2) a b ≤ tri_conn 2 ((1 / 2 : ℝ≥0) : ℝ) a b :=
  tbx_tau_le_conn _ _ _ a b

/-- Lemma 3.4 summed over the box of radius `2` in `ℤ²`, `a = b = 0`, `M̄ = 1`, with the
box-triangle bounds as hypotheses. -/
example (Na Nab : ℝ)
    (hNa : ∀ v ∈ boxFinset 2 2, ∑ x ∈ boxFinset 2 2, ∑ u ∈ boxFinset 2 2,
      tbx_tau (1 / 2 : ℝ≥0) (by norm_num) (boxFinset 2 2) v x *
        tbx_tau (1 / 2 : ℝ≥0) (by norm_num) (boxFinset 2 2) v u *
        tbx_tau (1 / 2 : ℝ≥0) (by norm_num) (boxFinset 2 2) (x + 0) u ≤ Na)
    (hNab : ∀ x ∈ boxFinset 2 2, ∑ u ∈ boxFinset 2 2, ∑ v ∈ boxFinset 2 2,
      tbx_tau (1 / 2 : ℝ≥0) (by norm_num) (boxFinset 2 2) (x + 0) u *
        tbx_tau (1 / 2 : ℝ≥0) (by norm_num) (boxFinset 2 2) (x + 0) v *
        tbx_tau (1 / 2 : ℝ≥0) (by norm_num) (boxFinset 2 2) v u ≤ Nab) :
    ∑ x ∈ boxFinset 2 2, tbs_mJ (1 / 2 : ℝ≥0) (by norm_num) (boxFinset 2 2) (1 / 3) (x + 0) *
          tbs_mJ (1 / 2 : ℝ≥0) (by norm_num) (boxFinset 2 2) (1 / 3) (x + 0) *
          tbs_tau2 (1 / 2 : ℝ≥0) (by norm_num) (boxFinset 2 2) (1 / 3) x x -
        1 ^ 2 * (Na + Na) *
          ∑ v ∈ boxFinset 2 2, tbs_tau2 (1 / 2 : ℝ≥0) (by norm_num) (boxFinset 2 2) (1 / 3) v v -
        1 ^ 2 * Nab *
          ∑ x ∈ boxFinset 2 2, tbs_tau2 (1 / 2 : ℝ≥0) (by norm_num) (boxFinset 2 2) (1 / 3) x x ≤
      ∑ x ∈ boxFinset 2 2,
        tbs_PEs (1 / 2 : ℝ≥0) (by norm_num) (boxFinset 2 2) (1 / 3) x (x + 0) (x + 0) :=
  tbx_lemma34_sum _ _ (tmb_origin_mem_boxFinset 2) _ 0 0 (fun x hx => by simpa using hx)
    (by norm_num) (by norm_num)
    (tbx_mJ_le_one _ _ _ (by norm_num) (by norm_num))
    hNa hNa hNab

end MathlibExtTest.Probability.Percolation.TriangleBASum
