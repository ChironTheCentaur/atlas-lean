/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m9_p00.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N22m9_p00

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c10_3 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-2355937201840000), 1911015699540000, 0, 1⟩) = true := by decide +kernel
theorem c10_4 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-444921502300000), 1911015699540000, 0, 1⟩) = true := by decide +kernel
theorem c10_5 : chk2 0 true (row.cornerPoly row.H1 0 ⟨1466094197240000, 3822031399080000, 0, 0⟩) = true := by decide +kernel
theorem c12_0 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨(-10000000000000000), 970625625000000, 0, 0⟩) = true := by decide +kernel
theorem c12_1 : chk2 1 true (row.cornerPoly row.H1 row.H2 ⟨(-9029374375000000), 970625625000000, 0, 1⟩) = true := by decide +kernel
theorem c12_2 : chk2 1 true (row.cornerPoly row.H1 row.H2 ⟨(-8058748750000000), 1941251250000000, 0, 1⟩) = true := by decide +kernel
theorem c12_3 : chk2 1 true (row.cornerPoly row.H1 row.H2 ⟨(-6117497500000000), 3882502500000000, 0, 1⟩) = true := by decide +kernel
theorem c12_4 : chk2 1 true (row.cornerPoly row.H1 row.H2 ⟨(-2234995000000000), 1941251250000000, 0, 1⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N22m9_p00
