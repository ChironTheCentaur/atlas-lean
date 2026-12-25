/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m6_p00.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N22m6_p00

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c00_16 : chk2 1 true (row.cornerPoly 0 0 ⟨265625000000, 46875000000, 0, 1⟩) = true := by decide +kernel
theorem c00_17 : chk2 0 true (row.cornerPoly 0 0 ⟨312500000000, 187500000000, 0, 0⟩) = true := by decide +kernel
theorem c02_0 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨(-1000000000000), 47775395657, 0, 0⟩) = true := by decide +kernel
theorem c02_1 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨(-952224604343), 47775395657, 0, 1⟩) = true := by decide +kernel
theorem c02_2 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨(-904449208686), 95550791314, 0, 1⟩) = true := by decide +kernel
theorem c02_3 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨(-808898417372), 95550791314, 0, 1⟩) = true := by decide +kernel
theorem c02_4 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨(-713347626058), 95550791314, 0, 0⟩) = true := by decide +kernel
theorem c02_5 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨(-617796834744), 191101582628, 0, 1⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N22m6_p00
