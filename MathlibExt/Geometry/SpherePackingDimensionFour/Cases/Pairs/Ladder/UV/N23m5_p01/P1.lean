/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m5_p01.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N23m5_p01

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c00_8 : chk2 0 true (row.cornerPoly 0 0 ⟨337710500000, 191101500000, 0, 0⟩) = true := by decide +kernel
theorem c02_0 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨(-1000000000000), 409062694403, 0, 1⟩) = true := by decide +kernel
theorem c02_1 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨(-590937305597), 409062694404, 0, 1⟩) = true := by decide +kernel
theorem c02_2 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨(-181874611193), 204531347202, 0, 0⟩) = true := by decide +kernel
theorem c02_3 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨22656736009, 204531347202, 0, 1⟩) = true := by decide +kernel
theorem c02_4 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨227188083211, 409062694404, 0, 0⟩) = true := by decide +kernel
theorem c10_0 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-1000000000000), 194125096372, 0, 1⟩) = true := by decide +kernel
theorem c10_1 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-805874903628), 194125096373, 0, 1⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N23m5_p01
