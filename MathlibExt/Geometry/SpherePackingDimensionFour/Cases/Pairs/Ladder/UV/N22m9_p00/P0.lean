/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m9_p00.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N22m9_p00

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c00_0 : chk2 0 true (row.cornerPoly 0 0 ⟨(-10000000000000000), 937500000000000, 0, 0⟩) = true := by decide +kernel
theorem c00_1 : chk2 0 true (row.cornerPoly 0 0 ⟨(-9062500000000000), 468750000000000, 0, 0⟩) = true := by decide +kernel
theorem c00_2 : chk2 1 true (row.cornerPoly 0 0 ⟨(-8593750000000000), 234375000000000, 0, 1⟩) = true := by decide +kernel
theorem c00_3 : chk2 0 true (row.cornerPoly 0 0 ⟨(-8359375000000000), 234375000000000, 0, 0⟩) = true := by decide +kernel
theorem c00_4 : chk2 1 true (row.cornerPoly 0 0 ⟨(-8125000000000000), 468750000000000, 0, 1⟩) = true := by decide +kernel
theorem c00_5 : chk2 0 true (row.cornerPoly 0 0 ⟨(-7656250000000000), 468750000000000, 0, 0⟩) = true := by decide +kernel
theorem c00_6 : chk2 0 true (row.cornerPoly 0 0 ⟨(-7187500000000000), 937500000000000, 0, 0⟩) = true := by decide +kernel
theorem c00_7 : chk2 0 true (row.cornerPoly 0 0 ⟨(-6250000000000000), 937500000000000, 0, 0⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N22m9_p00
