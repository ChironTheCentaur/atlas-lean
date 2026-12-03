/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedLambda5Grid
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedLambda5Grid`

* The point functionals are positive on the identity.
* Single-point exclusions, including the `κ = 25/21` point G.
* The combined exclusion over `mixedL5GridPoints`, and the Ising point is not a grid point.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedLambda5Grid

open StatMech.Ising.Criticality.Bootstrap3D

example : 0 < mixedPair5 mixedL5GridBAlpha (mixedIdentityVec5 (51 / 100) (1049 / 1000)) :=
  mixedL5GridBAlpha_identity_pos

example (S : MixedCorrelator3DSolution5 (51815 / 100000) (131 / 125)) : False :=
  mixedL5GridC_excludes S

example (S : MixedCorrelator3DSolution5 (11 / 20) (259 / 250)) : False :=
  mixedL5GridG_excludes S

example (S : MixedCorrelator3DSolution5 (27 / 50) (26 / 25)) : False :=
  mixedL5Grid_excludes (by simp [mixedL5GridPoints]) S

example : ((51815 / 100000 : ℝ), (14126 / 10000 : ℝ)) ∉ mixedL5GridPoints :=
  ising_not_mem_mixedL5Grid

end PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedLambda5Grid
