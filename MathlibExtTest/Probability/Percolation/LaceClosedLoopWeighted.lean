/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.LaceClosedLoopWeighted

/-!
# Tests for `MathlibExt.Probability.Percolation.LaceClosedLoopWeighted`

* The weight `1 - cos k·(b - a)` splits along a path.
* The weighted diagram sums from the weighted box chain bounds at `d = 32`.
* The capstone at `K = 8000` from the weighted box chain bounds alone.
-/

@[expose] public section

namespace StatMech.Percolation

/-- The box weight splits at an intermediate site. -/
example (k : Fin 3 → ℝ) (n : ℕ) (a b c : lbc_Box 3 n) :
    lcw_om k n a c ≤ 2 * lcw_om k n a b + 2 * lcw_om k n b c :=
  lcw_om_tri k n a b c

/-- The weighted closed-loop sums at `d = 32` from the chain bounds, with `A = A₁(G)`. -/
example (G : ℝ) (h : lcw_WeightedBoxChains 32 8000 G) :
    lcu_WeightedDiagramSumsNMu 32 8000 (lcw_A1 G) :=
  lcw_weightedDiagramSums_of_chains le_rfl h le_rfl

/-- The capstone from the weighted box chain bounds alone. -/
example (G : ℝ) (d₀ : ℕ) (h : ∀ d ≥ d₀, lcw_WeightedBoxChains d 8000 G) :
    ∃ d₁ : ℕ, ∀ d ≥ d₁, hdp_MeanFieldExponents d :=
  lcw_highDimPercolation_of_chains le_rfl h

end StatMech.Percolation
