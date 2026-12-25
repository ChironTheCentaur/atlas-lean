/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m3_p01.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N23m3_p01

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c00_0 : chk2 1 true (row.cornerPoly 0 0 ⟨(-250000000000), 23887687500, 0, 1⟩) = true := by decide +kernel
theorem c00_1 : chk2 0 true (row.cornerPoly 0 0 ⟨(-226112312500), 23887687500, 0, 0⟩) = true := by decide +kernel
theorem c00_2 : chk2 0 true (row.cornerPoly 0 0 ⟨(-202224625000), 47775375000, 0, 0⟩) = true := by decide +kernel
theorem c00_3 : chk2 1 true (row.cornerPoly 0 0 ⟨(-154449250000), 95550750000, 0, 1⟩) = true := by decide +kernel
theorem c00_4 : chk2 1 true (row.cornerPoly 0 0 ⟨(-58898500000), 95550750000, 0, 1⟩) = true := by decide +kernel
theorem c00_5 : chk2 0 true (row.cornerPoly 0 0 ⟨36652250000, 47775375000, 0, 0⟩) = true := by decide +kernel
theorem c00_6 : chk2 1 true (row.cornerPoly 0 0 ⟨84427625000, 23887687500, 0, 1⟩) = true := by decide +kernel
theorem c00_7 : chk2 0 true (row.cornerPoly 0 0 ⟨108315312500, 23887687500, 0, 0⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N23m3_p01
