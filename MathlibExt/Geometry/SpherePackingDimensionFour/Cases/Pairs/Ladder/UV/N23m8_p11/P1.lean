/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m8_p11.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N23m8_p11

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c02_1 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨(-146860060469), 103139939532, 0, 0⟩) = true := by decide +kernel
theorem c02_2 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨(-43720120937), 51569969765, 0, 1⟩) = true := by decide +kernel
theorem c02_3 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨7849848828, 51569969766, 0, 0⟩) = true := by decide +kernel
theorem c02_4 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨59419818594, 103139939532, 0, 0⟩) = true := by decide +kernel
theorem c10_0 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-250000000000), 103139939531, 0, 1⟩) = true := by decide +kernel
theorem c10_1 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-146860060469), 103139939532, 0, 0⟩) = true := by decide +kernel
theorem c10_2 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-43720120937), 51569969765, 0, 1⟩) = true := by decide +kernel
theorem c10_3 : chk2 0 true (row.cornerPoly row.H1 0 ⟨7849848828, 51569969766, 0, 0⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N23m8_p11
