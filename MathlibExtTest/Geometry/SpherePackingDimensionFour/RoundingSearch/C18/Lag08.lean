/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Lag08_0
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Lag08_1
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Lag08_2
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Lag08_3
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Lag08_4
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Lag08_5
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Lag08_6
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Lag08_7
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Lag08_8
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Lag08_9

/-! Every matrix of level 8 is valid, with a Lagrangian discard if discarded. -/

@[expose] public section

namespace MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18

open MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch

theorem lagK08 : LagGood (18 / 100 : ℚ) 8 UB08 := by
  refine lagGood_flatten fun C hC => ?_
  simp only [UBC08, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [lagK08_c0, lagK08_c1, lagK08_c2, lagK08_c3, lagK08_c4, lagK08_c5, lagK08_c6, lagK08_c7,
    lagK08_c8, lagK08_c9]

end MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18
