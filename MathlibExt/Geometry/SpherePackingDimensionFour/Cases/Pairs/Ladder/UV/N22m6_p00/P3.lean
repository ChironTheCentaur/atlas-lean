/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m6_p00.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N22m6_p00

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c02_6 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨(-426695252116), 191101582628, 0, 1⟩) = true := by decide +kernel
theorem c02_7 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨(-235593669488), 191101582628, 0, 1⟩) = true := by decide +kernel
theorem c02_8 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨(-44492086860), 95550791314, 0, 0⟩) = true := by decide +kernel
theorem c02_9 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨51058704454, 95550791314, 0, 1⟩) = true := by decide +kernel
theorem c02_10 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨146609495768, 191101582628, 0, 0⟩) = true := by decide +kernel
theorem c02_11 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨337711078396, 95550791314, 0, 0⟩) = true := by decide +kernel
theorem c02_12 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨433261869710, 47775395657, 0, 0⟩) = true := by decide +kernel
theorem c02_13 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨481037265367, 23887697828, 0, 0⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N22m6_p00
