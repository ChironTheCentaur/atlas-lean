/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Step04_0

/-! The step to level 4: every parent of level 3 is good. -/

@[expose] public section

namespace MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18

open MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch

theorem parK04 :
    ∀ P ∈ aliveB UB03, ParentGood (18 / 100 : ℚ) 3 (by norm_num) UB04 P :=
  forall_of_slice _ 5 (by decide +kernel) parK04_s0

end MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18
