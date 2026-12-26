/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m5_p00.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N23m5_p00

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c00_8 : chk2 0 true (row.cornerPoly 0 0 ⟨(-812500000000), 187500000000, 0, 0⟩) = true := by decide +kernel
theorem c00_9 : chk2 0 true (row.cornerPoly 0 0 ⟨(-625000000000), 375000000000, 0, 0⟩) = true := by decide +kernel
theorem c00_10 : chk2 0 true (row.cornerPoly 0 0 ⟨(-250000000000), 375000000000, 0, 0⟩) = true := by decide +kernel
theorem c00_11 : chk2 1 true (row.cornerPoly 0 0 ⟨125000000000, 375000000000, 0, 1⟩) = true := by decide +kernel
theorem c02_0 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨(-1000000000000), 382203168324, 0, 1⟩) = true := by decide +kernel
theorem c02_1 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨(-617796831676), 382203168324, 0, 0⟩) = true := by decide +kernel
theorem c02_2 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨(-235593663352), 382203168324, 0, 0⟩) = true := by decide +kernel
theorem c02_3 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨146609504972, 191101584162, 0, 0⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N23m5_p00
