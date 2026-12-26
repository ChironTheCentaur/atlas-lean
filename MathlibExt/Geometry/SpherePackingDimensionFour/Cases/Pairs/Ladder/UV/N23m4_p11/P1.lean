/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m4_p11.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N23m4_p11

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c10_1 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-7196734030), 32803265971, 0, 1⟩) = true := by decide +kernel
theorem c12_0 : chk2 1 true (row.cornerPoly row.H1 row.H2 ⟨(-40000000000), 8425300000, 0, 1⟩) = true := by decide +kernel
theorem c12_1 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨(-31574700000), 8425300000, 0, 0⟩) = true := by decide +kernel
theorem c12_2 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨(-23149400000), 16850600000, 0, 0⟩) = true := by decide +kernel
theorem c12_3 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨(-6298800000), 8425300000, 0, 0⟩) = true := by decide +kernel
theorem c12_4 : chk2 1 true (row.cornerPoly row.H1 row.H2 ⟨2126500000, 8425300000, 0, 1⟩) = true := by decide +kernel
theorem c12_5 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨10551800000, 8425300000, 0, 0⟩) = true := by decide +kernel
theorem c12_6 : chk2 1 true (row.cornerPoly row.H1 row.H2 ⟨18977100000, 8425300000, 0, 1⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N23m4_p11
