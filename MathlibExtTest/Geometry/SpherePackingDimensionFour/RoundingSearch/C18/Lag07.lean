/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Lag07_0
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Lag07_1
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Lag07_2
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Lag07_3
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Lag07_4
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Lag07_5
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Lag07_6

/-! Every matrix of level 7 is valid, with a Lagrangian discard if discarded. -/

@[expose] public section

namespace MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18

open MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch

theorem lagK07 : LagGood (18 / 100 : ℚ) 7 UB07 := by
  refine lagGood_flatten fun C hC => ?_
  simp only [UBC07, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [lagK07_c0, lagK07_c1, lagK07_c2, lagK07_c3, lagK07_c4, lagK07_c5, lagK07_c6]

end MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18
