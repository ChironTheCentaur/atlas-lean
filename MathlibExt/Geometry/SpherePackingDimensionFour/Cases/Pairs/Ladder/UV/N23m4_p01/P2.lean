/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m4_p01.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N23m4_p01

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c10_5 : chk2 0 true (row.cornerPoly row.H1 0 ⟨164750484032, 194125080672, 0, 0⟩) = true := by decide +kernel
theorem c10_6 : chk2 0 true (row.cornerPoly row.H1 0 ⟨358875564704, 97062540336, 0, 0⟩) = true := by decide +kernel
theorem c10_7 : chk2 0 true (row.cornerPoly row.H1 0 ⟨455938105040, 48531270168, 0, 0⟩) = true := by decide +kernel
theorem c10_8 : chk2 1 true (row.cornerPoly row.H1 0 ⟨504469375208, 48531270168, 0, 1⟩) = true := by decide +kernel
theorem c12_0 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨(-1000000000000), 102510187500, 0, 0⟩) = true := by decide +kernel
theorem c12_1 : chk2 1 true (row.cornerPoly row.H1 row.H2 ⟨(-897489812500), 25627546875, 0, 1⟩) = true := by decide +kernel
theorem c12_2 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨(-871862265625), 25627546875, 0, 0⟩) = true := by decide +kernel
theorem c12_3 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨(-846234718750), 51255093750, 0, 0⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N23m4_p01
