/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m3_p01.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N23m3_p01

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c02_0 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨(-250000000000), 50429721066, 0, 0⟩) = true := by decide +kernel
theorem c02_1 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨(-199570278934), 50429721066, 0, 1⟩) = true := by decide +kernel
theorem c02_2 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨(-149140557868), 100859442132, 0, 1⟩) = true := by decide +kernel
theorem c02_3 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨(-48281115736), 100859442132, 0, 1⟩) = true := by decide +kernel
theorem c02_4 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨52578326396, 50429721066, 0, 0⟩) = true := by decide +kernel
theorem c02_5 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨103008047462, 25214860533, 0, 0⟩) = true := by decide +kernel
theorem c02_6 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨128222907995, 25214860533, 0, 1⟩) = true := by decide +kernel
theorem c10_0 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-250000000000), 24265637311, 0, 0⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N23m3_p01
