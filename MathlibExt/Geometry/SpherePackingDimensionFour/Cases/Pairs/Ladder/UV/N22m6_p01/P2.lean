/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m6_p01.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N22m6_p01

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c10_5 : chk2 1 true (row.cornerPoly row.H1 0 ⟨310344393916, 24265636924, 0, 1⟩) = true := by decide +kernel
theorem c10_6 : chk2 0 true (row.cornerPoly row.H1 0 ⟨334610030840, 24265636925, 0, 0⟩) = true := by decide +kernel
theorem c10_7 : chk2 0 true (row.cornerPoly row.H1 0 ⟨358875667765, 194125095395, 0, 0⟩) = true := by decide +kernel
theorem c12_0 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨(-1000000000000), 1632516000000, 0, 0⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N22m6_p01
