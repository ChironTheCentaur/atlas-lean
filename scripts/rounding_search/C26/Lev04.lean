/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.FastData

/-! Level 4 of the search (generated from `level_04.npz` by BB5c R3 `gen_r3.py`). -/

@[expose] public section

namespace MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26

open MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch

def U04_b0 : List ℕ := [
  0x100401005,
  0x120c01005,
  0x128c09005,
  0x12ac09085,
  0x128c8b005,
  0x169c8b005,
  0x102483085,
  0x122c83085,
  0x12ac8b085,
  0x16bc8b085,
  0x10a4ab0a5,
  0x12acab0a5,
  0x11a4bb0a5,
  0x17bcbb0a5,
  0x12acab2ad,
  0x13adbf2ad]
def UB04_c0 : List (List (M12 × Bool)) := [
  decodeBlock 4 U04_b0]
def UBC04 : List (List (List (M12 × Bool))) := [
  UB04_c0]
def UB04 : List (List (M12 × Bool)) := UBC04.flatten

end MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26
