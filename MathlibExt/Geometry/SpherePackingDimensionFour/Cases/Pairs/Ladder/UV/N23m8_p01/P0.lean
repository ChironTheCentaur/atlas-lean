/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m8_p01.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N23m8_p01

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c00_0 : chk2 1 true (row.cornerPoly 0 0 ⟨(-1000000000000), 382203000000, 0, 1⟩) = true := by decide +kernel
theorem c00_1 : chk2 0 true (row.cornerPoly 0 0 ⟨(-617797000000), 382203000000, 0, 0⟩) = true := by decide +kernel
theorem c00_2 : chk2 1 true (row.cornerPoly 0 0 ⟨(-235594000000), 764406000000, 0, 1⟩) = true := by decide +kernel
theorem c02_0 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨(-1000000000000), 410375189460, 0, 1⟩) = true := by decide +kernel
theorem c02_1 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨(-589624810540), 410375189461, 0, 0⟩) = true := by decide +kernel
theorem c02_2 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨(-179249621079), 820750378921, 0, 1⟩) = true := by decide +kernel
theorem c10_0 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-1000000000000), 97062552087, 0, 0⟩) = true := by decide +kernel
theorem c10_1 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-902937447913), 97062552087, 0, 1⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N23m8_p01
