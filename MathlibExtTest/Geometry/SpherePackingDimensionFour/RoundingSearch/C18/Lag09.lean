/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Lag09_0
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Lag09_1
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Lag09_2
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Lag09_3
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Lag09_4
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Lag09_5
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Lag09_6

/-! Every matrix of level 9 is valid, with a Lagrangian discard if discarded. -/

@[expose] public section

namespace MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18

open MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch

theorem lagK09 : LagGood (18 / 100 : ℚ) 9 UB09 := by
  refine lagGood_flatten fun C hC => ?_
  simp only [UBC09, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [lagK09_c0, lagK09_c1, lagK09_c2, lagK09_c3, lagK09_c4, lagK09_c5, lagK09_c6]

end MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18
