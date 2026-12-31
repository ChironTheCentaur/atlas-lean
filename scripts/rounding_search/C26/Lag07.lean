/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag07_0
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag07_1
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag07_2
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag07_3
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag07_4
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag07_5
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag07_6
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag07_7
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag07_8
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag07_9
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag07_10
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag07_11
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag07_12
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag07_13
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag07_14
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag07_15
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag07_16
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag07_17
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag07_18

/-! Every matrix of level 7 is valid, with a Lagrangian discard if discarded. -/

@[expose] public section

namespace MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26

open MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch

theorem lagK07 : LagGood (13 / 50 : ℚ) 7 UB07 := by
  refine lagGood_flatten fun C hC => ?_
  simp only [UBC07, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [lagK07_c0, lagK07_c1, lagK07_c2, lagK07_c3, lagK07_c4, lagK07_c5, lagK07_c6, lagK07_c7,
    lagK07_c8, lagK07_c9, lagK07_c10, lagK07_c11, lagK07_c12, lagK07_c13, lagK07_c14, lagK07_c15,
    lagK07_c16, lagK07_c17, lagK07_c18]

end MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26
