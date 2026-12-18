/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.FastData

/-! Level 2 of the search (generated from `level_02.npz` by BB5c R3 `gen_r3.py`). -/

@[expose] public section

namespace MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26

open MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch

def U02_b0 : List ℕ := [
  0x105,
  0x12d]
def UB02_c0 : List (List (M12 × Bool)) := [
  decodeBlock 2 U02_b0]
def UBC02 : List (List (List (M12 × Bool))) := [
  UB02_c0]
def UB02 : List (List (M12 × Bool)) := UBC02.flatten

end MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26
