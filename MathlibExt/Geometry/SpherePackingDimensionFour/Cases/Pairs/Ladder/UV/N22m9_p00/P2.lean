/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m9_p00.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N22m9_p00

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c00_16 : chk2 1 true (row.cornerPoly 0 0 ⟨1718750000000000, 468750000000000, 0, 1⟩) = true := by decide +kernel
theorem c00_17 : chk2 0 true (row.cornerPoly 0 0 ⟨2187500000000000, 937500000000000, 0, 0⟩) = true := by decide +kernel
theorem c00_18 : chk2 0 true (row.cornerPoly 0 0 ⟨3125000000000000, 937500000000000, 0, 0⟩) = true := by decide +kernel
theorem c00_19 : chk2 0 true (row.cornerPoly 0 0 ⟨4062500000000000, 234375000000000, 0, 0⟩) = true := by decide +kernel
theorem c00_20 : chk2 1 true (row.cornerPoly 0 0 ⟨4296875000000000, 117187500000000, 0, 1⟩) = true := by decide +kernel
theorem c00_21 : chk2 0 true (row.cornerPoly 0 0 ⟨4414062500000000, 117187500000000, 0, 0⟩) = true := by decide +kernel
theorem c00_22 : chk2 0 true (row.cornerPoly 0 0 ⟨4531250000000000, 468750000000000, 0, 0⟩) = true := by decide +kernel
theorem c02_0 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨(-10000000000000000), 1911015699540000, 0, 1⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N22m9_p00
