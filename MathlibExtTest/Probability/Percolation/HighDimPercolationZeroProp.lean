/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.HighDimPercolationZeroProp

/-!
# Tests for `MathlibExt.Probability.Percolation.HighDimPercolationZeroProp`

* The mean-field exponents hold for every dimension past some `d₁`, with no hypothesis.
-/

@[expose] public section

namespace StatMech.Percolation

/-- The capstone carries no hypothesis. -/
example : ∃ d₁ : ℕ, ∀ d ≥ d₁, hdp_MeanFieldExponents d := hdz_highDimPercolation

end StatMech.Percolation
