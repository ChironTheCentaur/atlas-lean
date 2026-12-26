/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m5_p01.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N23m5_p01

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c10_2 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-611749807255), 388250192745, 0, 1⟩) = true := by decide +kernel
theorem c10_3 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-223499614510), 194125096372, 0, 0⟩) = true := by decide +kernel
theorem c10_4 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-29374518138), 194125096373, 0, 1⟩) = true := by decide +kernel
theorem c10_5 : chk2 0 true (row.cornerPoly row.H1 0 ⟨164750578235, 388250192745, 0, 0⟩) = true := by decide +kernel
theorem c12_0 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨(-1000000000000), 51426093750, 0, 0⟩) = true := by decide +kernel
theorem c12_1 : chk2 1 true (row.cornerPoly row.H1 row.H2 ⟨(-948573906250), 25713046875, 0, 1⟩) = true := by decide +kernel
theorem c12_2 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨(-922860859375), 25713046875, 0, 0⟩) = true := by decide +kernel
theorem c12_3 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨(-897147812500), 102852187500, 0, 0⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N23m5_p01
