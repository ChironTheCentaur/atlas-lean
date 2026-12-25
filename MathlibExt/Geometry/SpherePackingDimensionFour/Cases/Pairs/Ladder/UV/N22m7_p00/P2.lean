/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m7_p00.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N22m7_p00

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c02_4 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨(-808898417422), 191101582578, 0, 0⟩) = true := by decide +kernel
theorem c02_5 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨(-617796834844), 382203165156, 0, 0⟩) = true := by decide +kernel
theorem c02_6 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨(-235593669688), 382203165156, 0, 1⟩) = true := by decide +kernel
theorem c02_7 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨146609495468, 191101582578, 0, 0⟩) = true := by decide +kernel
theorem c02_8 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨337711078046, 95550791289, 0, 0⟩) = true := by decide +kernel
theorem c02_9 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨433261869335, 47775395645, 0, 0⟩) = true := by decide +kernel
theorem c02_10 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨481037264980, 23887697822, 0, 0⟩) = true := by decide +kernel
theorem c02_11 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨504924962802, 23887697823, 0, 1⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N22m7_p00
