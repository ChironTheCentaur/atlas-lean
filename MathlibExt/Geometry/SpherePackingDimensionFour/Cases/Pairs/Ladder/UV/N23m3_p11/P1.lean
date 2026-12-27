/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m3_p11.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N23m3_p11

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c10_0 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-1000000000000), 406494024452, 0, 1⟩) = true := by decide +kernel
theorem c10_1 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-593505975548), 406494024453, 0, 0⟩) = true := by decide +kernel
theorem c10_2 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-187011951095), 812988048905, 0, 1⟩) = true := by decide +kernel
theorem cE_0 : chk2 0 true (row.edgePoly ⟨(-1000000000000), 103872187500, 0, 0⟩) = true := by decide +kernel
theorem cE_1 : chk2 3 true (row.edgePoly ⟨(-896127812500), 103872187500, 0, 3⟩) = true := by decide +kernel
theorem cE_2 : chk2 0 true (row.edgePoly ⟨(-792255625000), 207744375000, 0, 0⟩) = true := by decide +kernel
theorem cE_3 : chk2 0 true (row.edgePoly ⟨(-584511250000), 415488750000, 0, 0⟩) = true := by decide +kernel
theorem cE_4 : chk2 3 true (row.edgePoly ⟨(-169022500000), 830977500000, 0, 3⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N23m3_p11
