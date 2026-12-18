/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Lag10_0
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Lag10_1
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Lag10_2

/-! Every matrix of level 10 is valid, with a Lagrangian discard if discarded. -/

@[expose] public section

namespace MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18

open MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch

theorem lagK10 : LagGood (18 / 100 : ℚ) 10 UB10 := by
  refine lagGood_flatten fun C hC => ?_
  simp only [UBC10, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl
  exacts [lagK10_c0, lagK10_c1, lagK10_c2]

end MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18
