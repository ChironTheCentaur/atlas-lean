/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.LaceClosedLoopChains

/-!
# Tests for `MathlibExt.Probability.Percolation.LaceClosedLoopChains`

* The product inequality behind the chain integrals.
* The weighted box chains at `d = 40` and `K = 8000`.
-/

@[expose] public section

namespace StatMech.Percolation

/-- `x y z³ ≤ x⁵ + y⁵ + z⁵` for nonnegative reals. -/
example {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x * y * z ^ 3 ≤ x ^ (3 + 2) + y ^ (3 + 2) + z ^ (3 + 2) :=
  lch_prod_le hx hy hz 3

/-- The named `Prop` of P37-H3 holds at `d = 40`. -/
example : lcw_WeightedBoxChains 40 8000 (lch_G 8000) :=
  lch_weightedBoxChains le_rfl 8000

end StatMech.Percolation
