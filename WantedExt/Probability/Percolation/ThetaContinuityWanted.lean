/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.PcNontrivial
public import MathlibExt.Probability.Percolation.ThetaContinuity
public import MathlibExt.Probability.Percolation.ContinuityAllDim

/-!
# Continuity of the percolation probability

The percolation probability `p ↦ θ_d(p)` of Bernoulli bond percolation on `ℤ^d` is continuous on
`[0, 1] \ {p_c}` and right-continuous at `p_c`. Right-continuity everywhere holds because `θ` is a
decreasing limit of the continuous nondecreasing polynomials `p ↦ ℙ_p(0 ↔ ∂Λ_n)`; continuity
from the left above `p_c` uses the uniqueness of the infinite cluster. Both statements are proved
in `MathlibExt.Probability.Percolation.ThetaContinuity` and
`MathlibExt.Probability.Percolation.ContinuityAllDim`.

## Main statements

* `theta_continuousOn_ne_pc`: continuity on `[0, 1] \ {p_c}`.
* `theta_continuousWithinAt_pc`: right-continuity at `p_c`.

## References

* H. Duminil-Copin, *Introduction to Bernoulli percolation*, lecture notes, IHÉS (version of
  7 October 2018), Proposition 3.2.
-/

@[expose] public section

namespace MathlibExt.Probability.Percolation.ThetaContinuityWanted

open StatMech.Percolation
open scoped NNReal

/-- **Continuity of θ away from p_c.** For Bernoulli bond percolation on `ℤ^d`, the map
`p ↦ θ_d(p)` is continuous on `[0, 1] \ {p_c(d)}`. Source: H. Duminil-Copin, *Introduction to
Bernoulli percolation*, lecture notes (2018), Proposition 3.2; proved unconditionally via
`StatMech.Percolation.theta_continuousOn_ne_pc_all_dim`. -/
public theorem theta_continuousOn_ne_pc (d : ℕ) :
    ContinuousOn (thetaOnUnit d) {p | p.1 ≠ pc d} :=
  StatMech.Percolation.theta_continuousOn_ne_pc_all_dim d

end MathlibExt.Probability.Percolation.ThetaContinuityWanted
