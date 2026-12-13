/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.LaceF3Mu

/-!
# Tests for `MathlibExt.Probability.Percolation.LaceF3Mu`

* The denominator bound on the `μ` weight at the extreme `x = 1/64` with `P = P₀₀ = 0`.
* `μ` cosine splitting at `μ = 0` and `μ = 1`.
* The `μ`-weighted capstone at `K = 8000`, `A = 288 + 256 · 8000 · lwm_Q`.
-/

@[expose] public section

namespace StatMech.Percolation

open StatMech.Lattice

/-- At `P = P₀₀ = 0` the identity forces `m = μ`; both denominator bounds hold. -/
example {μ D : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hD : |D| ≤ 1) :
    (1 - μ * D) / 4 ≤ 1 - μ * D * (1 + 0) ∧ 11 / 16 * (μ * (1 - D)) ≤ 1 - μ * D * (1 + 0) :=
  lfm_den (x := 1 / 64) (P00 := 0) (P := 0) (by norm_num) le_rfl hμ0 hμ0 hμ1 hD (by norm_num)
    (by rw [sub_zero, abs_zero]; exact mul_nonneg (by norm_num) (lbf_e_bounds hμ0 hμ1 hD).1.le)
    (by ring)

example {Dk Dj D0 : ℝ} (h : 1 - Dk ≤ 2 * (1 - Dj) + 2 * (1 - D0)) :
    1 - 0 * Dk ≤ 2 * (1 - 0 * Dj) + 2 * (1 - 0 * D0) :=
  lfm_e_split le_rfl zero_le_one h

example {Dk Dj D0 : ℝ} (h : 1 - Dk ≤ 2 * (1 - Dj) + 2 * (1 - D0)) :
    1 - 1 * Dk ≤ 2 * (1 - 1 * Dj) + 2 * (1 - 1 * D0) :=
  lfm_e_split zero_le_one le_rfl h

example {d₀ : ℕ} (h : ∀ d ≥ d₀, lfm_LacePropsMu d 8000 (288 + 256 * 8000 * lwm_Q)) :
    ∃ d₁ : ℕ, ∀ d ≥ d₁, hdp_MeanFieldExponents d :=
  lfm_highDimPercolation le_rfl le_rfl h

end StatMech.Percolation
