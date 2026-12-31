/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.FastData

/-! Level 5 of the search (generated from `level_05.npz` by BB5c R3 `gen_r3.py`). -/

@[expose] public section

namespace MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26

open MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch

def U05_b0 : List ℕ := [
  0x4a8c024084005,
  0x4aac024084205,
  0x5a1c82c004005,
  0x488c80c084005,
  0x4a8c82c084004,
  0x5a9c82c084005,
  0x4aac82c084205,
  0x5abc82c084205,
  0x4284a2c0a4005,
  0x4a8ca2c0a4005,
  0x5e9ca6c0a4005,
  0x4a2ca2c024205,
  0x5a3ca2c024205,
  0x4aaca2c0a4205,
  0x5ebca6c0a4205,
  0x4a8c0a4084085,
  0x42a4aac0a4285,
  0x4aacaac0a4285,
  0x47a4aec1a4285,
  0x5fbcaec1a4285,
  0x4a2c22482c205,
  0x5a3c22482c205,
  0x4aaca2c8ac204,
  0x5ebca6c8ac205,
  0x4e8da7c8ac005,
  0x5a3da3c82c205,
  0x4eada7c8ac205,
  0x4a0c0a480c085,
  0x4e8c0e488c085,
  0x4aac0a488c284,
  0x40a488c88c285,
  0x58bc88c88c285,
  0x4aac8ac88c285,
  0x5ebc8ec88c285,
  0x41a488c98c285,
  0x59bc88c98c285,
  0x4fac8ec98c285,
  0x4aacaac8ac285,
  0x4facaec9ac285,
  0x5fbcaec9ac285,
  0x4eadafc8ac285,
  0x5bbdabc9ac285,
  0x4fadafc9ac285,
  0x4a8ca2c2a4025,
  0x4e8ca6c2a4025,
  0x5fbca6c3a4225,
  0x4aac2a4aac2a5,
  0x5bbc2a4bac2a5,
  0x4aacaacaac2a5,
  0x4faceecbec2a5,
  0x4fadefcbec2a5,
  0x5a1c82c00480d,
  0x4a8c82c08480d,
  0x4bac82c184a0d,
  0x4a2ca2c024a0d,
  0x5e3ca6c024a0d,
  0x4e2da7c82ca0d,
  0x4fad8fc98ca8d,
  0x4a8ca2c2a482d,
  0x4e8da7c2a482d,
  0x5bbdabcbacaad,
  0x4baceadbfcaad]
def UB05_c0 : List (List (M12 × Bool)) := [
  decodeBlock 5 U05_b0]
def UBC05 : List (List (List (M12 × Bool))) := [
  UB05_c0]
def UB05 : List (List (M12 × Bool)) := UBC05.flatten

end MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26
