/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Step03_0

/-! The step to level 3: every parent of level 2 is good. -/

@[expose] public section

namespace MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18

open MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch

theorem parK03 :
    ∀ P ∈ aliveB UB02, ParentGood (18 / 100 : ℚ) 2 (by norm_num) UB03 P :=
  forall_of_slice _ 2 (by decide +kernel) parK03_s0

end MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18
