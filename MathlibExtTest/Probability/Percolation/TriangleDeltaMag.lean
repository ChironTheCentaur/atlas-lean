/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.TriangleDeltaMag

/-!
# Tests for `MathlibExt.Probability.Percolation.TriangleDeltaMag`

* `M(p_c, h) ≥ c √h` and `𝔼_{p_c}[|C| ∧ N] ≥ c √N` on `ℤ³`.
* The squared form at `h = 1/4` on `ℤ²`.
* The Lipschitz bound in `t` and the monotonicity in `h` on `ℤ²`.
-/

@[expose] public section

open Set Filter Topology StatMech StatMech.Percolation StatMech.Lattice

namespace MathlibExtTest.Probability.Percolation.TriangleDeltaMag

/-- `δ ≥ 2` in magnetization form on `ℤ³`. -/
example : ∃ c > 0, ∀ h : ℝ, 0 < h → h ≤ 1 → c * Real.sqrt h ≤ tmg_mag 3 (pc 3) h :=
  tdm_mag_pc_ge_sqrt (by norm_num)

/-- The truncated mean at `p_c` on `ℤ³`. -/
example : ∃ c > 0, ∀ N : ℕ, 1 ≤ N →
    c * Real.sqrt N ≤ ∑ k ∈ Finset.range N, tbd_tail 3 (pc 3) (k + 1) :=
  tdm_tailSum_pc_ge (by norm_num)

/-- The squared form at `h = 1/4` on `ℤ²`. -/
example : min ((1 - (pc 2 : ℝ)) / (16 * (2 : ℕ))) (((1 - (pc 2 : ℝ)) / 2) ^ 2) * (1 / 4) ≤
    tmg_mag 2 (pc 2) (1 / 4) ^ 2 :=
  tdm_mag_pc_sq_ge (le_refl 2) (by norm_num) (by norm_num)

/-- `M(1/2, 1) - M(1/4, 1) ≤ 2·2 / ((1/4)·1) · (1/4)` on `ℤ²`. -/
example : tmg_mag 2 (1 / 2) 1 - tmg_mag 2 (1 / 4) 1 ≤
    2 * (2 : ℕ) / ((1 / 4) * 1) * (1 / 2 - 1 / 4) :=
  tdm_mag_sub_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_pos

/-- `M(1/3, ·)` is monotone on `ℤ²`. -/
example : tmg_mag 2 (1 / 3) 1 ≤ tmg_mag 2 (1 / 3) 2 :=
  tdm_mag_mono_field (by norm_num) (by norm_num) one_pos (by norm_num)

end MathlibExtTest.Probability.Percolation.TriangleDeltaMag
