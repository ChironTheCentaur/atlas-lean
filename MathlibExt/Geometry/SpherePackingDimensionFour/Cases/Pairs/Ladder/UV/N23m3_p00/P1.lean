/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m3_p00.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N23m3_p00

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c00_8 : chk2 0 true (row.cornerPoly 0 0 ⟨(-437500000000), 187500000000, 0, 0⟩) = true := by decide +kernel
theorem c00_9 : chk2 1 true (row.cornerPoly 0 0 ⟨(-250000000000), 375000000000, 0, 1⟩) = true := by decide +kernel
theorem c00_10 : chk2 1 true (row.cornerPoly 0 0 ⟨125000000000, 93750000000, 0, 1⟩) = true := by decide +kernel
theorem c00_11 : chk2 0 true (row.cornerPoly 0 0 ⟨218750000000, 93750000000, 0, 0⟩) = true := by decide +kernel
theorem c00_12 : chk2 0 true (row.cornerPoly 0 0 ⟨312500000000, 46875000000, 0, 0⟩) = true := by decide +kernel
theorem c00_13 : chk2 0 true (row.cornerPoly 0 0 ⟨359375000000, 11718750000, 0, 0⟩) = true := by decide +kernel
theorem c00_14 : chk2 1 true (row.cornerPoly 0 0 ⟨371093750000, 11718750000, 0, 1⟩) = true := by decide +kernel
theorem c00_15 : chk2 0 true (row.cornerPoly 0 0 ⟨382812500000, 23437500000, 0, 0⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N23m3_p00
