/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.FastData

/-! Level 1 of the search: the matrix `[2]`. -/

@[expose] public section

namespace MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26

open MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch

/-- The matrix `[2]` of level `1`, as one alive block. -/
def UB01 : List (List (M12 × Bool)) := [[(decodeM 1 2, true)]]

end MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26
