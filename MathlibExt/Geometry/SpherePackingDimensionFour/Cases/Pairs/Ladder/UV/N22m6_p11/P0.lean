/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m6_p11.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N22m6_p11

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c00_0 : chk2 0 true (row.cornerPoly 0 0 ⟨(-1000000000000), 388250000000, 0, 0⟩) = true := by decide +kernel
theorem c00_1 : chk2 0 true (row.cornerPoly 0 0 ⟨(-611750000000), 194125000000, 0, 0⟩) = true := by decide +kernel
theorem c00_2 : chk2 0 true (row.cornerPoly 0 0 ⟨(-417625000000), 97062500000, 0, 0⟩) = true := by decide +kernel
theorem c00_3 : chk2 1 true (row.cornerPoly 0 0 ⟨(-320562500000), 97062500000, 0, 1⟩) = true := by decide +kernel
theorem c00_4 : chk2 0 true (row.cornerPoly 0 0 ⟨(-223500000000), 388250000000, 0, 0⟩) = true := by decide +kernel
theorem c00_5 : chk2 0 true (row.cornerPoly 0 0 ⟨164750000000, 194125000000, 0, 0⟩) = true := by decide +kernel
theorem c00_6 : chk2 0 true (row.cornerPoly 0 0 ⟨358875000000, 97062500000, 0, 0⟩) = true := by decide +kernel
theorem c00_7 : chk2 1 true (row.cornerPoly 0 0 ⟨455937500000, 97062500000, 0, 1⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N22m6_p11
