/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m6_p01.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N22m6_p01

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c02_4 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨(-594687302980), 405312697020, 0, 1⟩) = true := by decide +kernel
theorem c02_5 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨(-189374605960), 405312697020, 0, 1⟩) = true := by decide +kernel
theorem c02_6 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨215938091060, 405312697020, 0, 1⟩) = true := by decide +kernel
theorem c10_0 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-1000000000000), 388250190790, 0, 1⟩) = true := by decide +kernel
theorem c10_1 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-611749809210), 388250190790, 0, 0⟩) = true := by decide +kernel
theorem c10_2 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-223499618420), 388250190790, 0, 1⟩) = true := by decide +kernel
theorem c10_3 : chk2 0 true (row.cornerPoly row.H1 0 ⟨164750572370, 97062547697, 0, 0⟩) = true := by decide +kernel
theorem c10_4 : chk2 0 true (row.cornerPoly row.H1 0 ⟨261813120067, 48531273849, 0, 0⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N22m6_p01
