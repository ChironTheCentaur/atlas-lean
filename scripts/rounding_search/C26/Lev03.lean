/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.FastData

/-! Level 3 of the search (generated from `level_03.npz` by BB5c R3 `gen_r3.py`). -/

@[expose] public section

namespace MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26

open MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch

def U03_b0 : List ℕ := [
  0x40405,
  0x48c05,
  0x4ac25,
  0x4acad,
  0x5bcad]
def UB03_c0 : List (List (M12 × Bool)) := [
  decodeBlock 3 U03_b0]
def UBC03 : List (List (List (M12 × Bool))) := [
  UB03_c0]
def UB03 : List (List (M12 × Bool)) := UBC03.flatten

end MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26
