/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m8_p11.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N23m8_p11

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c12_7 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨15039062500, 26503906250, 0, 0⟩) = true := by decide +kernel
theorem c12_8 : chk2 1 true (row.cornerPoly row.H1 row.H2 ⟨41542968750, 26503906250, 0, 1⟩) = true := by decide +kernel
theorem c12_9 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨68046875000, 106015625000, 0, 0⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N23m8_p11
