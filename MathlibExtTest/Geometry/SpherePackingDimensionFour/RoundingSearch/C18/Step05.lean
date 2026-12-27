/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Step05_0

/-! The step to level 5: every parent of level 4 is good. -/

@[expose] public section

namespace MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18

open MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch

theorem parK05_t1 :
    ∀ P ∈ ((aliveB UB04).drop 0).take 16,
      ParentGood (18 / 100 : ℚ) 4 (by norm_num) UB05 P :=
  forall_slice_split _ 0 16 13 (by norm_num)
    parK05_s0 parK05_s13

theorem parK05 :
    ∀ P ∈ aliveB UB04, ParentGood (18 / 100 : ℚ) 4 (by norm_num) UB05 P :=
  forall_of_slice _ 16 (by decide +kernel) parK05_t1

end MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18
