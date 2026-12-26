/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m6_p01.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N23m6_p01

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c02_4 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨229250517777, 409750172593, 0, 0⟩) = true := by decide +kernel
theorem c10_0 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-1000000000000), 194125097934, 0, 1⟩) = true := by decide +kernel
theorem c10_1 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-805874902066), 194125097934, 0, 0⟩) = true := by decide +kernel
theorem c10_2 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-611749804132), 388250195868, 0, 0⟩) = true := by decide +kernel
theorem c10_3 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-223499608264), 388250195868, 0, 1⟩) = true := by decide +kernel
theorem c10_4 : chk2 0 true (row.cornerPoly row.H1 0 ⟨164750587604, 388250195868, 0, 0⟩) = true := by decide +kernel
theorem c12_0 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨(-1000000000000), 824023000000, 0, 0⟩) = true := by decide +kernel
theorem c12_1 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨(-175977000000), 412011500000, 0, 0⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N23m6_p01
