/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m8_p00.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N23m8_p00

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c02_1 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨(-617796831082), 382203168919, 0, 1⟩) = true := by decide +kernel
theorem c02_2 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨(-235593662163), 382203168919, 0, 1⟩) = true := by decide +kernel
theorem c02_3 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨146609506756, 382203168919, 0, 0⟩) = true := by decide +kernel
theorem c10_0 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-1000000000000), 382203168918, 0, 1⟩) = true := by decide +kernel
theorem c10_1 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-617796831082), 382203168919, 0, 1⟩) = true := by decide +kernel
theorem c10_2 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-235593662163), 382203168919, 0, 1⟩) = true := by decide +kernel
theorem c10_3 : chk2 0 true (row.cornerPoly row.H1 0 ⟨146609506756, 382203168919, 0, 0⟩) = true := by decide +kernel
theorem c12_0 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨(-1000000000000), 48531281250, 0, 0⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N23m8_p00
