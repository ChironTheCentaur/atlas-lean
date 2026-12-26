/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m5_p11.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N23m5_p11

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c00_0 : chk2 1 true (row.cornerPoly 0 0 ⟨(-1000000000000), 194125000000, 0, 1⟩) = true := by decide +kernel
theorem c00_1 : chk2 0 true (row.cornerPoly 0 0 ⟨(-805875000000), 194125000000, 0, 0⟩) = true := by decide +kernel
theorem c00_2 : chk2 0 true (row.cornerPoly 0 0 ⟨(-611750000000), 388250000000, 0, 0⟩) = true := by decide +kernel
theorem c00_3 : chk2 1 true (row.cornerPoly 0 0 ⟨(-223500000000), 776500000000, 0, 1⟩) = true := by decide +kernel
theorem c02_0 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨(-1000000000000), 411408949738, 0, 1⟩) = true := by decide +kernel
theorem c02_1 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨(-588591050262), 411408949739, 0, 0⟩) = true := by decide +kernel
theorem c02_2 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨(-177182100523), 411408949739, 0, 1⟩) = true := by decide +kernel
theorem c02_3 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨234226849216, 411408949739, 0, 0⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N23m5_p11
