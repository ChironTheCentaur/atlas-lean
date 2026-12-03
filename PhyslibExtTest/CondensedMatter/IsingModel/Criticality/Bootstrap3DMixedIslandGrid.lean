/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedIslandGrid
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedIslandGrid`

* A grid functional is positive on the identity.
* The normalization ratio `κ = (1 + √2)/2` applies at `Δ_ε - Δ_σ = 51/100`.
* The grid exclusion applies to exact solutions at a new point and at an earlier P9 point.
* The Ising point is not on the grid, and the `Δ_σ = 0.51815` column excludes `Δ_ε = 51/50`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedIslandGrid

open StatMech.Ising.Criticality.Bootstrap3D

example : 0 < mixedPair mixedGrid6Alpha (mixedIdentityVec (51 / 100) (51 / 50)) :=
  mixedGrid6Alpha_identity_pos

example : (1 + √2) / 2 ≤
    (4 * StatMech.Ising.Criticality.Bootstrap.rhoCoord (1 / 2)) ^ ((51 / 100 : ℝ) - 51 / 50) :=
  mixedGrid_kappa_half (by norm_num)

example (S : MixedCorrelator3DSolutionExact (53 / 100) (19 / 20)) : False :=
  mixedGrid_excludes_exact (by simp [mixedGridPoints]) S

example (S : MixedCorrelator3DSolutionExact (51815 / 100000) (101815 / 100000)) : False :=
  mixedGrid_excludes_exact (by simp [mixedGridPoints]) S

example : ((51815 / 100000 : ℝ), (14126 / 10000 : ℝ)) ∉ mixedGridPoints :=
  ising_not_mem_mixedGrid

example (S : MixedCorrelator3DSolutionExact (51815 / 100000) (51 / 50)) : False :=
  (S.ising_grid_column).2.2.2 rfl

end PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedIslandGrid
