/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m4_p00.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N23m4_p00

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c00_8 : chk2 0 true (row.cornerPoly 0 0 ⟨406250000000, 93750000000, 0, 0⟩) = true := by decide +kernel
theorem c02_0 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨(-1000000000000), 191101579968, 0, 0⟩) = true := by decide +kernel
theorem c02_1 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨(-808898420032), 191101579968, 0, 1⟩) = true := by decide +kernel
theorem c02_2 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨(-617796840064), 382203159936, 0, 0⟩) = true := by decide +kernel
theorem c02_3 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨(-235593680128), 191101579968, 0, 0⟩) = true := by decide +kernel
theorem c02_4 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨(-44492100160), 191101579968, 0, 1⟩) = true := by decide +kernel
theorem c02_5 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨146609479808, 382203159936, 0, 0⟩) = true := by decide +kernel
theorem c10_0 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-1000000000000), 191101579968, 0, 0⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N23m4_p00
