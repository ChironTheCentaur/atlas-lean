/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m9_p00.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N22m9_p00

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c02_1 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨(-8088984300460000), 1911015699540000, 0, 1⟩) = true := by decide +kernel
theorem c02_2 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨(-6177968600920000), 3822031399080000, 0, 1⟩) = true := by decide +kernel
theorem c02_3 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨(-2355937201840000), 1911015699540000, 0, 1⟩) = true := by decide +kernel
theorem c02_4 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨(-444921502300000), 1911015699540000, 0, 1⟩) = true := by decide +kernel
theorem c02_5 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨1466094197240000, 3822031399080000, 0, 0⟩) = true := by decide +kernel
theorem c10_0 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-10000000000000000), 1911015699540000, 0, 1⟩) = true := by decide +kernel
theorem c10_1 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-8088984300460000), 1911015699540000, 0, 1⟩) = true := by decide +kernel
theorem c10_2 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-6177968600920000), 3822031399080000, 0, 1⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N22m9_p00
