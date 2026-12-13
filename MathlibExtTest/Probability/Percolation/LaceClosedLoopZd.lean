/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.LaceClosedLoopZd

/-!
# Tests for `MathlibExt.Probability.Percolation.LaceClosedLoopZd`

* The re-wired capstone at the constants `K = 8000`, `A = 288 + 256 · 8000 · lwm_Q`: the
  mean-field exponents for large `d` follow from the closed-loop diagram sums alone.
-/

@[expose] public section

namespace StatMech.Percolation

/-- At the capstone constants, `lcz_DiagramSumsNMu` for all large `d` gives the mean-field
exponents for all large `d`. -/
example (d₀ : ℕ) (h : ∀ d ≥ d₀, lcz_DiagramSumsNMu d 8000 (288 + 256 * 8000 * lwm_Q)) :
    ∃ d₁ : ℕ, ∀ d ≥ d₁, hdp_MeanFieldExponents d :=
  lcz_highDimPercolation_of_diagramSums le_rfl le_rfl h

end StatMech.Percolation
