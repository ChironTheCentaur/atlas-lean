/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m6_p00.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N22m6_p00

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c02_14 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨504924963195, 11943848914, 0, 0⟩) = true := by decide +kernel
theorem c02_15 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨516868812109, 5971924457, 0, 0⟩) = true := by decide +kernel
theorem c02_16 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨522840736566, 5971924458, 0, 1⟩) = true := by decide +kernel
theorem c10_0 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-1000000000000), 47775395657, 0, 0⟩) = true := by decide +kernel
theorem c10_1 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-952224604343), 47775395657, 0, 1⟩) = true := by decide +kernel
theorem c10_2 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-904449208686), 95550791314, 0, 1⟩) = true := by decide +kernel
theorem c10_3 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-808898417372), 95550791314, 0, 1⟩) = true := by decide +kernel
theorem c10_4 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-713347626058), 95550791314, 0, 0⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N22m6_p00
