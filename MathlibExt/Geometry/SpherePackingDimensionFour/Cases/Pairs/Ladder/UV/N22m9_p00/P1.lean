/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m9_p00.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N22m9_p00

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c00_8 : chk2 1 true (row.cornerPoly 0 0 ⟨(-5312500000000000), 468750000000000, 0, 1⟩) = true := by decide +kernel
theorem c00_9 : chk2 0 true (row.cornerPoly 0 0 ⟨(-4843750000000000), 468750000000000, 0, 0⟩) = true := by decide +kernel
theorem c00_10 : chk2 0 true (row.cornerPoly 0 0 ⟨(-4375000000000000), 937500000000000, 0, 0⟩) = true := by decide +kernel
theorem c00_11 : chk2 1 true (row.cornerPoly 0 0 ⟨(-3437500000000000), 937500000000000, 0, 1⟩) = true := by decide +kernel
theorem c00_12 : chk2 1 true (row.cornerPoly 0 0 ⟨(-2500000000000000), 1875000000000000, 0, 1⟩) = true := by decide +kernel
theorem c00_13 : chk2 1 true (row.cornerPoly 0 0 ⟨(-625000000000000), 937500000000000, 0, 1⟩) = true := by decide +kernel
theorem c00_14 : chk2 0 true (row.cornerPoly 0 0 ⟨312500000000000, 937500000000000, 0, 0⟩) = true := by decide +kernel
theorem c00_15 : chk2 0 true (row.cornerPoly 0 0 ⟨1250000000000000, 468750000000000, 0, 0⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N22m9_p00
