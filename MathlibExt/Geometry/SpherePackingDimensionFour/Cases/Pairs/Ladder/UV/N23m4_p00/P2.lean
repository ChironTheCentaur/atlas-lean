/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m4_p00.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N23m4_p00

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c10_1 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-808898420032), 191101579968, 0, 1⟩) = true := by decide +kernel
theorem c10_2 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-617796840064), 382203159936, 0, 0⟩) = true := by decide +kernel
theorem c10_3 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-235593680128), 191101579968, 0, 0⟩) = true := by decide +kernel
theorem c10_4 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-44492100160), 191101579968, 0, 1⟩) = true := by decide +kernel
theorem c10_5 : chk2 0 true (row.cornerPoly row.H1 0 ⟨146609479808, 382203159936, 0, 0⟩) = true := by decide +kernel
theorem c12_0 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨(-1000000000000), 48531281250, 0, 0⟩) = true := by decide +kernel
theorem c12_1 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨(-951468718750), 24265640625, 0, 0⟩) = true := by decide +kernel
theorem c12_2 : chk2 1 true (row.cornerPoly row.H1 row.H2 ⟨(-927203078125), 24265640625, 0, 1⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N23m4_p00
