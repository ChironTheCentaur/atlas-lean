/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.TriangleSecondMomentLower

/-!
# Tests for `MathlibExt.Probability.Percolation.TriangleSecondMomentLower`

* The first two moments as tail sums, on `ℤ³`, with no hypothesis.
* Monotonicity of the tail and of the magnetization in `p`.
* The second-order lower bound on `M` below `p_c`.
* The second-moment lower bound and `Δ = 2` on `ℤ³` from the triangle condition alone.
-/

@[expose] public section

open Set Filter Topology StatMech StatMech.Percolation StatMech.Lattice
open scoped NNReal ENNReal

namespace MathlibExtTest.Probability.Percolation.TriangleSecondMomentLower

/-- `e² = ∑_{k < e} (2k + 1)` at `e = 3`. -/
example : ((3 : ℕ∞) : ℝ≥0∞) ^ 2 = ∑' k : ℕ,
    if ((k + 1 : ℕ) : ℝ≥0∞) ≤ ((3 : ℕ∞) : ℝ≥0∞) then ((2 * k + 1 : ℕ) : ℝ≥0∞) else 0 :=
  tsm_enat_sq_eq_tsum 3

/-- `E|C| = ∑_k ℙ(|C| ≥ k + 1)` on `ℤ³` at `p = 1/4`. -/
example : tcm_moment 3 (1 / 4) 1 = ∑' k : ℕ, ENNReal.ofReal (tbd_tail 3 (1 / 4) (k + 1)) :=
  tsm_moment_one_eq (by norm_num [Real.toNNReal_le_one])

/-- `E|C|² = ∑_k (2k + 1) ℙ(|C| ≥ k + 1)` on `ℤ³` at `p = 1/4`. -/
example : tcm_moment 3 (1 / 4) 2 =
    ∑' k : ℕ, ENNReal.ofReal ((2 * k + 1 : ℝ) * tbd_tail 3 (1 / 4) (k + 1)) :=
  tsm_moment_two_eq (by norm_num [Real.toNNReal_le_one])

/-- The tail is monotone in `p`. -/
example (j : ℕ) : tbd_tail 3 (1 / 4) j ≤ tbd_tail 3 (1 / 2) j :=
  tsm_tail_mono (by norm_num) (by norm_num) j

/-- The magnetization is monotone in `p`. -/
example : tmg_mag 3 (1 / 4) 1 ≤ tmg_mag 3 (1 / 2) 1 :=
  tsm_mag_mono (by norm_num) (by norm_num) one_pos

/-- The weight bound at `k = 0`: `h - h² / 2 ≤ 1 - e^{-h}`. -/
example {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    h - h ^ 2 / 2 * (2 * (0 : ℕ) + 1) ≤ (1 - Real.exp (-h)) * Real.exp (-h) ^ 0 :=
  tsm_weight_ge hh hh1 0

/-- The second-order lower bound on `M` below `p_c` on `ℤ³`. -/
example {p h : ℝ} (hp0 : 0 ≤ p) (hpc : p < pc 3) (hh : 0 < h) (hh1 : h ≤ 1) :
    h * tri_chi 3 p - h ^ 2 / 2 * (tcm_moment 3 p 2).toReal ≤ tmg_mag 3 p h :=
  tsm_mag_ge (by norm_num) hp0 hpc hh hh1

/-- The named Prop of `TriangleClusterMoments` holds on `ℤ³`. -/
example : tcm_SecondMomentLowerBound 3 := tsm_secondMomentLowerBound (by norm_num)

/-- `E|C|² ≥ c χ³` near `p_c` on `ℤ³` from the triangle condition alone. -/
example (hT : tri_TriangleCondition 3) :
    ∃ c > 0, ∃ p₀ : ℝ, 0 ≤ p₀ ∧ p₀ < pc 3 ∧ ∀ p : ℝ, p₀ ≤ p → p < pc 3 →
      ENNReal.ofReal (c * tri_chi 3 p ^ 3) ≤ tcm_moment 3 p 2 :=
  tsm_secondMomentLowerBound (by norm_num) hT

/-- `Δ = 2` on `ℤ³` from the triangle condition alone. -/
example (hT : tri_TriangleCondition 3) :
    ∃ p₀ : ℝ, 0 ≤ p₀ ∧ p₀ < pc 3 ∧ ∀ k : ℕ, ∃ c₁ > 0, ∃ c₂ > 0, ∀ p : ℝ, p₀ ≤ p → p < pc 3 →
      ENNReal.ofReal (c₁ / ((pc 3 : ℝ) - p) ^ 2) * tcm_moment 3 p (k + 1) ≤
          tcm_moment 3 p (k + 2) ∧
        tcm_moment 3 p (k + 2) ≤
          ENNReal.ofReal (c₂ / ((pc 3 : ℝ) - p) ^ 2) * tcm_moment 3 p (k + 1) :=
  tsm_gap_eq_two (by norm_num) hT

end MathlibExtTest.Probability.Percolation.TriangleSecondMomentLower
