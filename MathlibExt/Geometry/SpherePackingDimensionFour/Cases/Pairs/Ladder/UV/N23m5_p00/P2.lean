/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m5_p00.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N23m5_p00

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c02_4 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨337711089134, 95550792081, 0, 0⟩) = true := by decide +kernel
theorem c02_5 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨433261881215, 95550792081, 0, 1⟩) = true := by decide +kernel
theorem c10_0 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-1000000000000), 382203168324, 0, 1⟩) = true := by decide +kernel
theorem c10_1 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-617796831676), 382203168324, 0, 0⟩) = true := by decide +kernel
theorem c10_2 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-235593663352), 382203168324, 0, 0⟩) = true := by decide +kernel
theorem c10_3 : chk2 0 true (row.cornerPoly row.H1 0 ⟨146609504972, 191101584162, 0, 0⟩) = true := by decide +kernel
theorem c10_4 : chk2 0 true (row.cornerPoly row.H1 0 ⟨337711089134, 95550792081, 0, 0⟩) = true := by decide +kernel
theorem c10_5 : chk2 1 true (row.cornerPoly row.H1 0 ⟨433261881215, 95550792081, 0, 1⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N23m5_p00
