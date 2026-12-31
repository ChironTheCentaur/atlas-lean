/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag06_0
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag06_1
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag06_2
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag06_3

/-! Every matrix of level 6 is valid, with a Lagrangian discard if discarded. -/

@[expose] public section

namespace MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26

open MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch

theorem lagK06 : LagGood (13 / 50 : ℚ) 6 UB06 := by
  refine lagGood_flatten fun C hC => ?_
  simp only [UBC06, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl
  exacts [lagK06_c0, lagK06_c1, lagK06_c2, lagK06_c3]

end MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26
