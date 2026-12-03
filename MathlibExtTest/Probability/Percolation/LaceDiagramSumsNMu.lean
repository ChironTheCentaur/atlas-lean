/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.LaceDiagramSumsNMu

/-!
# Tests for `MathlibExt.Probability.Percolation.LaceDiagramSumsNMu`

* The unit step `x ↦ x + e_i` is a nearest-neighbour bond of `ℤ^d`.
* The refutation at the constants of the `μ`-weighted capstone, `K = 8000`,
  `A = 288 + 256 · 8000 · lwm_Q`: no `d₀` satisfies the capstone's hypothesis.
-/

@[expose] public section

namespace StatMech.Percolation

open StatMech.Lattice

/-- `0` and `e₀` are nearest neighbours in `ℤ³`. -/
example : (hypercubicLattice 3).Adj 0 (0 + Pi.single 0 1) := lgn_adj_add_single 0 0

/-- At the capstone constants, the hypothesis of `lfm_highDimPercolation` fails for `d₀ = 0`. -/
example : ¬ ∀ d ≥ 0, lfm_LacePropsMu d 8000 (288 + 256 * 8000 * lwm_Q) :=
  lgn_lacePropsMu_false le_rfl le_rfl 0

end StatMech.Percolation
