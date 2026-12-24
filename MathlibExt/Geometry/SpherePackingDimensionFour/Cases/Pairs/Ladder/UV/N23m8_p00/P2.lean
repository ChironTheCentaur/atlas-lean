/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m8_p00.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N23m8_p00

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c12_1 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨(-951468718750), 24265640625, 0, 0⟩) = true := by decide +kernel
theorem c12_2 : chk2 1 true (row.cornerPoly row.H1 row.H2 ⟨(-927203078125), 12132820312, 0, 1⟩) = true := by decide +kernel
theorem c12_3 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨(-915070257813), 12132820313, 0, 0⟩) = true := by decide +kernel
theorem c12_4 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨(-902937437500), 97062562500, 0, 0⟩) = true := by decide +kernel
theorem c12_5 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨(-805874875000), 194125125000, 0, 0⟩) = true := by decide +kernel
theorem c12_6 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨(-611749750000), 388250250000, 0, 0⟩) = true := by decide +kernel
theorem c12_7 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨(-223499500000), 194125125000, 0, 0⟩) = true := by decide +kernel
theorem c12_8 : chk2 1 true (row.cornerPoly row.H1 row.H2 ⟨(-29374375000), 194125125000, 0, 1⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N23m8_p00
