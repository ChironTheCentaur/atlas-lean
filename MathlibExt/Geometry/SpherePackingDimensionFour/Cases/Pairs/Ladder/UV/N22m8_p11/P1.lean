/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m8_p11.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N22m8_p11

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c02_0 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨(-1000000000000), 204938395043, 0, 1⟩) = true := by decide +kernel
theorem c02_1 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨(-795061604957), 204938395043, 0, 0⟩) = true := by decide +kernel
theorem c02_2 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨(-590123209914), 409876790086, 0, 0⟩) = true := by decide +kernel
theorem c02_3 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨(-180246419828), 409876790086, 0, 1⟩) = true := by decide +kernel
theorem c02_4 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨229630370258, 409876790086, 0, 0⟩) = true := by decide +kernel
theorem c10_0 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-1000000000000), 204938395043, 0, 1⟩) = true := by decide +kernel
theorem c10_1 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-795061604957), 204938395043, 0, 0⟩) = true := by decide +kernel
theorem c10_2 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-590123209914), 409876790086, 0, 0⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N22m8_p11
