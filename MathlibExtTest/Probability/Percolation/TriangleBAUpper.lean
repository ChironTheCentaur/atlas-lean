/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.TriangleBAUpper

/-!
# Tests for `MathlibExt.Probability.Percolation.TriangleBAUpper`

* The ghost second-moment bound gives `M(p_c, h) ≤ C √h` on `ℤ⁷`.
* `∂_h M = H` on `ℤ²` at `p = 1/2`.
* The `1/H²` inequality on the explicit solution `H(h) = 1/√(2h)`, `Q = H³`.
-/

@[expose] public section

open Set Filter Topology StatMech StatMech.Percolation StatMech.Lattice

namespace MathlibExtTest.Probability.Percolation.TriangleBAUpper

/-- The magnetization bound on `ℤ⁷` from the ghost second-moment bound. -/
example (hG : tbu_GhostSecondMoment 7) : tmg_BarskyAizenmanMag 7 :=
  tbu_barskyAizenmanMag (by norm_num) hG

/-- The field derivative of the magnetization on `ℤ²` at `p = 1/2`, `h = 3`. -/
example : HasDerivAt (tmg_mag 2 (1 / 2)) (tbu_H 2 (1 / 2) 3) 3 :=
  tbu_hasDerivAt_mag (1 / 2) (by norm_num)

/-- The `1/H²` inequality is sharp on `H(h) = 1/√(2h)`, `Q = H³`, `c = 1`: `2 h H(h)² ≤ 1`. -/
example (H : ℝ → ℝ) (hder : ∀ s, 0 < s → HasDerivAt H (-(H s ^ 3)) s)
    (hpos : ∀ s, 0 < s → 0 < H s) : 2 * 1 * 5 * H 5 ^ 2 ≤ 1 :=
  tbu_ode_sq (by norm_num) hder (fun s hs _ => hpos s hs) (fun s _ _ => by rw [one_mul])

end MathlibExtTest.Probability.Percolation.TriangleBAUpper
