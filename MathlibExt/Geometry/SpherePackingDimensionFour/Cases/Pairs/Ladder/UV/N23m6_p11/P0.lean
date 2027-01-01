/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m6_p11.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N23m6_p11

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c00_0 : chk2 1 true (row.cornerPoly 0 0 ⟨(-1000000000000), 388250000000, 0, 1⟩) = true := by decide +kernel
theorem c00_1 : chk2 0 true (row.cornerPoly 0 0 ⟨(-611750000000), 388250000000, 0, 0⟩) = true := by decide +kernel
theorem c00_2 : chk2 1 true (row.cornerPoly 0 0 ⟨(-223500000000), 776500000000, 0, 1⟩) = true := by decide +kernel
theorem c02_0 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨(-1000000000000), 824023077195, 0, 1⟩) = true := by decide +kernel
theorem c02_1 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨(-175976922805), 824023077195, 0, 0⟩) = true := by decide +kernel
theorem c10_0 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-1000000000000), 824023077195, 0, 1⟩) = true := by decide +kernel
theorem c10_1 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-175976922805), 824023077195, 0, 0⟩) = true := by decide +kernel
theorem c12_0 : chk2 1 true (row.cornerPoly row.H1 row.H2 ⟨(-1000000000000), 846934500000, 0, 1⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N23m6_p11
