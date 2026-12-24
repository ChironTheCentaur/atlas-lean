/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m8_p01.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N22m8_p01

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c02_8 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨2219382508520000, 4073127502840000, 0, 1⟩) = true := by decide +kernel
theorem c10_0 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-10000000000000000), 970625502281875, 0, 0⟩) = true := by decide +kernel
theorem c10_1 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-9029374497718125), 970625502281875, 0, 1⟩) = true := by decide +kernel
theorem c10_2 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-8058748995436250), 1941251004563750, 0, 0⟩) = true := by decide +kernel
theorem c10_3 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-6117497990872500), 3882502009127500, 0, 1⟩) = true := by decide +kernel
theorem c10_4 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-2234995981745000), 1941251004563750, 0, 0⟩) = true := by decide +kernel
theorem c10_5 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-293744977181250), 1941251004563750, 0, 1⟩) = true := by decide +kernel
theorem c10_6 : chk2 0 true (row.cornerPoly row.H1 0 ⟨1647506027382500, 3882502009127500, 0, 0⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N22m8_p01
