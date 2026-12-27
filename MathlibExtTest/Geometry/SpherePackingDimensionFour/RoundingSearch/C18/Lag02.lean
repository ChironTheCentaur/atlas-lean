/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Lag02_0

/-! Every matrix of level 2 is valid, with a Lagrangian discard if discarded. -/

@[expose] public section

namespace MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18

open MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch

theorem lagK02 : LagGood (18 / 100 : ℚ) 2 UB02 := by
  refine lagGood_flatten fun C hC => ?_
  simp only [UBC02, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl
  exacts [lagK02_c0]

end MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18
