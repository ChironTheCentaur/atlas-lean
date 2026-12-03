/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedIsland
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedIsland`

* The packet-P8 functional is positive on the identity at `(3/5, 1)`.
* The normalization ratio bound `29/25 ≤ (4 ρ(1/2))^{-2/5}` gives `(4 ρ(1/2))^{-2/5} > 1`.
* The exclusion applies to any mixed solution at `(3/5, 1)`.
* The odd-spin radial conditions hold for the packet functional at the unitarity bound of
  spin `1` (`Δ = 2`, Casimir `0`).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedIsland

open StatMech.Ising.Criticality.Bootstrap3D

example : 0 < mixedPair mixedIslAlpha (mixedIdentityVec (3 / 5) 1) :=
  mixedIslAlpha_identity_pos

example : (1 : ℝ) < (4 * StatMech.Ising.Criticality.Bootstrap.rhoCoord (1 / 2)) ^ (-(2 / 5 : ℝ)) :=
  lt_of_lt_of_le (by norm_num) four_rhoCoord_half_rpow_neg_two_fifths_ge

example (S : MixedCorrelator3DSolution (3 / 5) 1) : False := mixedIsl_excludes S

example : MixedOddRadialCondBoth mixedIslAlpha (3 / 5) 1 (0 + 0 ^ 2) (2 + 0) := by
  refine ⟨fun t ht => mixedIsl_OOlo_O6 le_rfl ht, fun t ht => mixedIsl_OOlo_O4 le_rfl ht,
    mixedIsl_OOlo_O3 le_rfl, mixedIsl_OOlo_O5 le_rfl⟩

end PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedIsland
