/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m4_p01.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N23m4_p01

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c02_3 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨(-184999676258), 407500161871, 0, 1⟩) = true := by decide +kernel
theorem c02_4 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨222500485613, 203750080936, 0, 1⟩) = true := by decide +kernel
theorem c02_5 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨426250566549, 203750080936, 0, 0⟩) = true := by decide +kernel
theorem c10_0 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-1000000000000), 97062540336, 0, 1⟩) = true := by decide +kernel
theorem c10_1 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-902937459664), 97062540336, 0, 0⟩) = true := by decide +kernel
theorem c10_2 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-805874919328), 194125080672, 0, 1⟩) = true := by decide +kernel
theorem c10_3 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-611749838656), 388250161344, 0, 1⟩) = true := by decide +kernel
theorem c10_4 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-223499677312), 388250161344, 0, 0⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N23m4_p01
