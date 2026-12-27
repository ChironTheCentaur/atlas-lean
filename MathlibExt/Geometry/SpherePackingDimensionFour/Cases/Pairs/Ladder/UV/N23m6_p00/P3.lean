/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m6_p00.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N23m6_p00

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c12_5 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨504469718750, 24265640625, 0, 0⟩) = true := by decide +kernel
theorem c12_6 : chk2 1 true (row.cornerPoly row.H1 row.H2 ⟨528735359375, 24265640625, 0, 1⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N23m6_p00
