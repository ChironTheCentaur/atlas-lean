/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m7_p00.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N22m7_p00

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c10_8 : chk2 0 true (row.cornerPoly row.H1 0 ⟨337711078046, 95550791289, 0, 0⟩) = true := by decide +kernel
theorem c10_9 : chk2 0 true (row.cornerPoly row.H1 0 ⟨433261869335, 47775395645, 0, 0⟩) = true := by decide +kernel
theorem c10_10 : chk2 0 true (row.cornerPoly row.H1 0 ⟨481037264980, 23887697822, 0, 0⟩) = true := by decide +kernel
theorem c10_11 : chk2 1 true (row.cornerPoly row.H1 0 ⟨504924962802, 23887697823, 0, 1⟩) = true := by decide +kernel
theorem c12_0 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨(-1000000000000), 1553001000000, 0, 0⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N22m7_p00
