/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m7_p01.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N22m7_p01

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c02_4 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨421875923290, 101562565949, 0, 0⟩) = true := by decide +kernel
theorem c02_5 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨523438489239, 101562565950, 0, 1⟩) = true := by decide +kernel
theorem c10_0 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-1000000000000), 194125106349, 0, 1⟩) = true := by decide +kernel
theorem c10_1 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-805874893651), 194125106349, 0, 0⟩) = true := by decide +kernel
theorem c10_2 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-611749787302), 388250212699, 0, 1⟩) = true := by decide +kernel
theorem c10_3 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-223499574603), 388250212699, 0, 1⟩) = true := by decide +kernel
theorem c10_4 : chk2 1 true (row.cornerPoly row.H1 0 ⟨164750638096, 194125106349, 0, 1⟩) = true := by decide +kernel
theorem c10_5 : chk2 0 true (row.cornerPoly row.H1 0 ⟨358875744445, 194125106350, 0, 0⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N22m7_p01
