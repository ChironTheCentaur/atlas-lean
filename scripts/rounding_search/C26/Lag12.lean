/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag12_0
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag12_1
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag12_2
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag12_3
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag12_4
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag12_5
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag12_6
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag12_7
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag12_8
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag12_9
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag12_10
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag12_11

/-! Every matrix of level 12 is valid, with a Lagrangian discard if discarded. -/

@[expose] public section

namespace MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26

open MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch

theorem lagK12 : LagGood (13 / 50 : ℚ) 12 UB12 := by
  refine lagGood_flatten fun C hC => ?_
  simp only [UBC12, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [lagK12_c0, lagK12_c1, lagK12_c2, lagK12_c3, lagK12_c4, lagK12_c5, lagK12_c6, lagK12_c7,
    lagK12_c8, lagK12_c9, lagK12_c10, lagK12_c11]

end MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26
