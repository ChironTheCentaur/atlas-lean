/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m6_p11.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N22m6_p11

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c12_4 : chk2 1 true (row.cornerPoly row.H1 row.H2 ⟨178526093750, 26189468750, 0, 1⟩) = true := by decide +kernel
theorem c12_5 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨204715562500, 52378937500, 0, 0⟩) = true := by decide +kernel
theorem c12_6 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨257094500000, 419031500000, 0, 0⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N22m6_p11
