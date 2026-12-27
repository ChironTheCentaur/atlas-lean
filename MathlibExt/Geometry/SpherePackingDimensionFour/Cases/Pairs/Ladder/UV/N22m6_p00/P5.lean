/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m6_p00.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N22m6_p00

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c10_5 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-617796834744), 191101582628, 0, 1⟩) = true := by decide +kernel
theorem c10_6 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-426695252116), 191101582628, 0, 1⟩) = true := by decide +kernel
theorem c10_7 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-235593669488), 191101582628, 0, 1⟩) = true := by decide +kernel
theorem c10_8 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-44492086860), 95550791314, 0, 0⟩) = true := by decide +kernel
theorem c10_9 : chk2 1 true (row.cornerPoly row.H1 0 ⟨51058704454, 95550791314, 0, 1⟩) = true := by decide +kernel
theorem c10_10 : chk2 0 true (row.cornerPoly row.H1 0 ⟨146609495768, 191101582628, 0, 0⟩) = true := by decide +kernel
theorem c10_11 : chk2 0 true (row.cornerPoly row.H1 0 ⟨337711078396, 95550791314, 0, 0⟩) = true := by decide +kernel
theorem c10_12 : chk2 0 true (row.cornerPoly row.H1 0 ⟨433261869710, 47775395657, 0, 0⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N22m6_p00
