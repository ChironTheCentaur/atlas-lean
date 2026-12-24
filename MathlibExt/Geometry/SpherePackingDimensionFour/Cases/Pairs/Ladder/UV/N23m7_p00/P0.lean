/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m7_p00.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N23m7_p00

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c00_0 : chk2 0 true (row.cornerPoly 0 0 ⟨(-1000000000000), 5859375000, 0, 0⟩) = true := by decide +kernel
theorem c00_1 : chk2 1 true (row.cornerPoly 0 0 ⟨(-994140625000), 5859375000, 0, 1⟩) = true := by decide +kernel
theorem c00_2 : chk2 0 true (row.cornerPoly 0 0 ⟨(-988281250000), 11718750000, 0, 0⟩) = true := by decide +kernel
theorem c00_3 : chk2 0 true (row.cornerPoly 0 0 ⟨(-976562500000), 23437500000, 0, 0⟩) = true := by decide +kernel
theorem c00_4 : chk2 0 true (row.cornerPoly 0 0 ⟨(-953125000000), 46875000000, 0, 0⟩) = true := by decide +kernel
theorem c00_5 : chk2 1 true (row.cornerPoly 0 0 ⟨(-906250000000), 93750000000, 0, 1⟩) = true := by decide +kernel
theorem c00_6 : chk2 0 true (row.cornerPoly 0 0 ⟨(-812500000000), 187500000000, 0, 0⟩) = true := by decide +kernel
theorem c00_7 : chk2 1 true (row.cornerPoly 0 0 ⟨(-625000000000), 187500000000, 0, 1⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N23m7_p00
