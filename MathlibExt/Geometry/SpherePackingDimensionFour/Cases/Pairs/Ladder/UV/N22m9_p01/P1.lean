/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m9_p01.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N22m9_p01

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c02_5 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨225313212021, 204218868670, 0, 0⟩) = true := by decide +kernel
theorem c02_6 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨429532080691, 102109434335, 0, 0⟩) = true := by decide +kernel
theorem c02_7 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨531641515026, 102109434336, 0, 1⟩) = true := by decide +kernel
theorem c10_0 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-1000000000000), 194125086428, 0, 0⟩) = true := by decide +kernel
theorem c10_1 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-805874913572), 97062543214, 0, 1⟩) = true := by decide +kernel
theorem c10_2 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-708812370358), 97062543214, 0, 0⟩) = true := by decide +kernel
theorem c10_3 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-611749827144), 194125086428, 0, 1⟩) = true := by decide +kernel
theorem c10_4 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-417624740716), 194125086428, 0, 1⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N22m9_p01
