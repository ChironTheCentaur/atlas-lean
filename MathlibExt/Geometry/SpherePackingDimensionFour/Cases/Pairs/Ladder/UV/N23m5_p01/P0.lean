/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m5_p01.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N23m5_p01

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c00_0 : chk2 0 true (row.cornerPoly 0 0 ⟨(-1000000000000), 47775375000, 0, 0⟩) = true := by decide +kernel
theorem c00_1 : chk2 1 true (row.cornerPoly 0 0 ⟨(-952224625000), 23887687500, 0, 1⟩) = true := by decide +kernel
theorem c00_2 : chk2 0 true (row.cornerPoly 0 0 ⟨(-928336937500), 23887687500, 0, 0⟩) = true := by decide +kernel
theorem c00_3 : chk2 0 true (row.cornerPoly 0 0 ⟨(-904449250000), 95550750000, 0, 0⟩) = true := by decide +kernel
theorem c00_4 : chk2 0 true (row.cornerPoly 0 0 ⟨(-808898500000), 191101500000, 0, 0⟩) = true := by decide +kernel
theorem c00_5 : chk2 1 true (row.cornerPoly 0 0 ⟨(-617797000000), 382203000000, 0, 1⟩) = true := by decide +kernel
theorem c00_6 : chk2 0 true (row.cornerPoly 0 0 ⟨(-235594000000), 382203000000, 0, 0⟩) = true := by decide +kernel
theorem c00_7 : chk2 1 true (row.cornerPoly 0 0 ⟨146609000000, 191101500000, 0, 1⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N23m5_p01
