/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.LaceClosedLoopChains

/-!
# Mean-field critical behaviour of high-dimensional percolation, with no named `Prop` (P37-H4)

The lace-expansion route of P37 ends in `lcw_highDimPercolation_of_chains`, which rests on the
single named `Prop` `lcw_WeightedBoxChains d K G` for all large `d`. That `Prop` is proved for
`d ≥ 40`, every `K` and the `d`-independent constant `G = lch_G K` in
`LaceClosedLoopChains.lean` (`lch_weightedBoxChains`). Taking `K = 8000` closes the route:

* `hdz_highDimPercolation`: there is `d₁` such that for every `d ≥ d₁`, nearest-neighbour bond
  percolation on `ℤ^d` has the mean-field exponents of `hdp_MeanFieldExponents d`
  (`γ = 1`, `β = 1`, `δ = 2` in the sense of the logarithmic limits there, `θ(p_c) = 0`, and the
  gap exponent `Δ = 2` through the moment ratios), with no hypothesis.

`d₁` is not explicit: it comes from the bootstrap closure, which needs `β_d` small.

## References

* T. Hara, G. Slade, *Mean-field critical behaviour for percolation in high dimensions*,
  Comm. Math. Phys. 128 (1990) 333–391.
* G. Slade, *The Lace Expansion and its Applications*, LNM 1879 (2006).
-/

@[expose] public section

namespace StatMech.Percolation

/-- **Mean-field critical behaviour of nearest-neighbour percolation on `ℤ^d` for all large
`d`, unconditionally.** -/
theorem hdz_highDimPercolation : ∃ d₁ : ℕ, ∀ d ≥ d₁, hdp_MeanFieldExponents d :=
  lcw_highDimPercolation_of_chains (G := lch_G 8000) le_rfl (d₀ := 40) fun _ hd =>
    lch_weightedBoxChains hd 8000

end StatMech.Percolation
