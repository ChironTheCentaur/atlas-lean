/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m3_p00.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N23m3_p00

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c10_19 : chk2 0 true (row.cornerPoly row.H1 0 ⟨433261937348, 95550795824, 0, 0⟩) = true := by decide +kernel
theorem c12_0 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨(-1000000000000), 48531281250, 0, 0⟩) = true := by decide +kernel
theorem c12_1 : chk2 1 true (row.cornerPoly row.H1 row.H2 ⟨(-951468718750), 24265640625, 0, 1⟩) = true := by decide +kernel
theorem c12_2 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨(-927203078125), 24265640625, 0, 0⟩) = true := by decide +kernel
theorem c12_3 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨(-902937437500), 97062562500, 0, 0⟩) = true := by decide +kernel
theorem c12_4 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨(-805874875000), 194125125000, 0, 0⟩) = true := by decide +kernel
theorem c12_5 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨(-611749750000), 388250250000, 0, 0⟩) = true := by decide +kernel
theorem c12_6 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨(-223499500000), 776500500000, 0, 0⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N23m3_p00
