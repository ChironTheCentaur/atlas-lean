/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.TriangleClusterMoments

/-!
# Tests for `MathlibExt.Probability.Percolation.TriangleClusterMoments`

* The double-factorial recursion at small sizes.
* The tree-graph moment bound on `ℤ³` with no hypothesis, its first cases (`k = 1, 2, 3` give
  `χ`, `χ³`, `3 χ⁵`), and finiteness of all moments below `p_c`.
* The expectation form `E[|C|^k]` and `E[|C|] = χ`.
* The critical upper bounds from the triangle condition on `ℤ³`.
* Log-convexity, and `Δ = 2` on `ℤ³` from the triangle condition and the named second-moment
  lower bound.
-/

@[expose] public section

open Set Filter Topology StatMech StatMech.Percolation StatMech.Lattice
open scoped NNReal ENNReal Nat

namespace MathlibExtTest.Probability.Percolation.TriangleClusterMoments

/-- The coefficient recursion at `m = 3`: `1·1·3 + 3·1·1 + 3·3·1 = 15 = 5‼`. -/
example : ∑ t ∈ Finset.range 3, Nat.choose 3 t * ((2 * t - 1)‼ * (2 * (3 - t) - 3)‼) = 5‼ :=
  tcm_doubleFactorial_split 3 (by norm_num)

example : ∑ t ∈ Finset.range 3, Nat.choose 3 t * ((2 * t - 1)‼ * (2 * (3 - t) - 3)‼) = 15 := by
  decide

/-- The tree-graph bound with no hypothesis on `ℤ³`, at every `p`. -/
example (p : ℝ) (k : ℕ) :
    tcm_moment 3 p k ≤ ((2 * k - 3)‼ : ℝ≥0∞) * tcm_chiE 3 p ^ (2 * k - 1) :=
  tcm_moment_le p k

/-- `k = 2`: `E[|C|²] ≤ χ³`. -/
example (p : ℝ) : tcm_moment 3 p 2 ≤ tcm_chiE 3 p ^ 3 := by
  simpa using tcm_moment_le (d := 3) p 2

/-- `k = 3`: `E[|C|³] ≤ 3 χ⁵`. -/
example (p : ℝ) : tcm_moment 3 p 3 ≤ 3 * tcm_chiE 3 p ^ 5 := by
  have := tcm_moment_le (d := 3) p 3
  norm_num [Nat.doubleFactorial] at this
  exact this

/-- `E[|C|] = χ`. -/
example (p : ℝ) : tcm_moment 3 p 1 = tcm_chiE 3 p := tcm_moment_one p

/-- The moments are moments of the cluster size. -/
example (p : ℝ) (k : ℕ) :
    tcm_moment 3 p k = ∫⁻ ω, tcm_clusterSize 3 ω ^ k ∂(tcm_mu 3 p) :=
  tcm_moment_eq_lintegral p k

/-- All moments are finite below `p_c`. -/
example {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc 3) (k : ℕ) : tcm_moment 3 p k < ⊤ :=
  tcm_moment_lt_top (by norm_num) hp0 hp k

/-- The critical upper bounds from the triangle condition alone. -/
example (hT : tri_TriangleCondition 3) :
    ∃ c > 0, ∃ p₀ : ℝ, 0 ≤ p₀ ∧ p₀ < pc 3 ∧ ∀ (k : ℕ) (p : ℝ), p₀ ≤ p → p < pc 3 →
      tcm_moment 3 p k ≤
        ((2 * k - 3)‼ : ℝ≥0∞) * ENNReal.ofReal ((c * ((pc 3 : ℝ) - p))⁻¹) ^ (2 * k - 1) :=
  tcm_moment_le_of_triangle (by norm_num) hT

/-- Log-convexity with no hypothesis. -/
example (p : ℝ) : tcm_moment 3 p 2 ^ 2 ≤ tcm_moment 3 p 1 * tcm_moment 3 p 3 :=
  tcm_moment_sq_le p 1

/-- `Δ = 2` on `ℤ³` from the triangle condition and the second-moment lower bound. -/
example (hT : tri_TriangleCondition 3) (hS : tcm_SecondMomentLowerBound 3) :
    ∃ p₀ : ℝ, 0 ≤ p₀ ∧ p₀ < pc 3 ∧ ∀ k : ℕ, ∃ c₁ > 0, ∃ c₂ > 0, ∀ p : ℝ, p₀ ≤ p → p < pc 3 →
      ENNReal.ofReal (c₁ / ((pc 3 : ℝ) - p) ^ 2) * tcm_moment 3 p (k + 1) ≤
          tcm_moment 3 p (k + 2) ∧
        tcm_moment 3 p (k + 2) ≤
          ENNReal.ofReal (c₂ / ((pc 3 : ℝ) - p) ^ 2) * tcm_moment 3 p (k + 1) :=
  tcm_gap_eq_two (by norm_num) hT hS

end MathlibExtTest.Probability.Percolation.TriangleClusterMoments
