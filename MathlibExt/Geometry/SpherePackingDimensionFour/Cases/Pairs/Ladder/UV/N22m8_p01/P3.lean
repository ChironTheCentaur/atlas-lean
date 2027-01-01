/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m8_p01.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N22m8_p01

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c12_0 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨(-10000000000000000), 16395070000000000, 0, 0⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N22m8_p01
