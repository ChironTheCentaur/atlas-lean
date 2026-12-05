/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCAdaptiveTwoCoreMaster
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCAdaptiveTwoCoreMaster`

* The chain error with no sub-annuli is `1`.
* Tower 2 satisfies the five gap conditions and its buffers are ordered.
* One sub-annulus step of tower 2 is a fourth-power step.
* The off-cluster Prop of #157 is the generic one on the adaptive tower.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCAdaptiveTwoCoreMaster

open Filter Finset
open StatMech.Ising.Triviality

/-- With no sub-annuli the chain error is `1`. -/
example (c : ℝ) (δ ε : ℕ → ℝ) : chainErr c 0 δ ε = 1 := by
  simp [chainErr]

/-- The five gap conditions on block `0`. -/
example : 4 ≤ t2Rlo 0 ∧ t2Rlo 0 ^ 4 ≤ t2Rhi 0 ∧ t2Rhi 0 + 1 < t2Out 0 ∧
    t2Rhi 0 ^ 4 ≤ t2Out 0 ∧ t2Rlo 0 ^ 7 ≤ t2Out 0 :=
  t2_gaps 0

/-- Buffers are ordered across blocks. -/
example : t2Out 0 ≤ t2Rlo 1 := t2Out_le_t2Rlo (by norm_num)

/-- Each sub-annulus step is a fourth-power step: `(4^e)⁴ + 1 ≤ 4^{e'}`. -/
example (e : ℕ) : (4 ^ t2Ch e 0) ^ 4 + 1 ≤ 4 ^ t2Ch e 1 :=
  four_pow_pow4_add_one_le (t2Ch_succ_ge e 0)

/-- #157's off-cluster Prop is the generic one on the adaptive tower. -/
example (Good : IvGoodPoint5) (CD : ℝ) (η : ℕ → ℝ) :
    InfVol4AdOffClusterUpper5 Good CD η ↔
      InfVol4OffClusterUpperOn adL adT (fun j => adBlockAll j) adRlo adRhi adBub Good CD η :=
  infVol4AdOffClusterUpper5_iff Good CD η

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCAdaptiveTwoCoreMaster
