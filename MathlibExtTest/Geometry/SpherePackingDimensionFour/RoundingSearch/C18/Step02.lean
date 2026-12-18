/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Step02_0

/-! The step to level 2: every parent of level 1 is good. -/

@[expose] public section

namespace MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18

open MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch

theorem parK02 :
    ∀ P ∈ aliveB UB01, ParentGood (18 / 100 : ℚ) 1 (by norm_num) UB02 P :=
  forall_of_slice _ 1 (by decide +kernel) parK02_s0

end MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18
