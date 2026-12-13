/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.TriangleMagnetizationBox

/-!
# Tests for `MathlibExt.Probability.Percolation.TriangleMagnetizationBox`

* The first Aizenman–Barsky inequality on the box `Λ_5` of `ℤ³` at `t = 1/2`, `h = 1`.
* `∂M_n/∂h = H_n` and `M_n ≤ M` on `ℤ²`, and `M_n → M` on `ℤ⁴`.
-/

@[expose] public section

open Set Filter Topology StatMech StatMech.Percolation StatMech.Lattice

namespace MathlibExtTest.Probability.Percolation.TriangleMagnetizationBox

/-- `(1 - t) ∂M_5/∂t ≤ 6 M H_5` on `ℤ³` at `t = 1/2`, `h = 1`. -/
example : (1 - (1 / 2 : ℝ)) * deriv (fun t => tmb_magBox 3 5 t 1) (1 / 2) ≤
    2 * (3 : ℕ) * tmg_mag 3 (1 / 2) 1 * tmb_magBoxH 3 5 (1 / 2) 1 := by
  rw [(tmb_hasDerivAt_magBox 5 (1 / 2) 1).deriv]
  exact tmb_deriv_magBox_le (by norm_num) (by norm_num) one_pos 5

/-- `∂M_4/∂h = H_4` on `ℤ²` at `t = 1/3`. -/
example (h : ℝ) : deriv (fun h => tmb_magBox 2 4 (1 / 3) h) h = tmb_magBoxH 2 4 (1 / 3) h :=
  (tmb_hasDerivAt_magBox_field (by norm_num) (by norm_num) 4 h).deriv

/-- `M_7(t, h) ≤ M(t, h)` on `ℤ²`. -/
example (t h : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hh : 0 < h) :
    tmb_magBox 2 7 t h ≤ tmg_mag 2 t h :=
  tmb_magBox_le_mag ht0 ht1 hh 7

/-- `M_n(1/2, 1) → M(1/2, 1)` on `ℤ⁴`. -/
example : Tendsto (fun n => tmb_magBox 4 n (1 / 2) 1) atTop (𝓝 (tmg_mag 4 (1 / 2) 1)) :=
  tmb_tendsto_magBox (by norm_num) (by norm_num) one_pos

end MathlibExtTest.Probability.Percolation.TriangleMagnetizationBox
