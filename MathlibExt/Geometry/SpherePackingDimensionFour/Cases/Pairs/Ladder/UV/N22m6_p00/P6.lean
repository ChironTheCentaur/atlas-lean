/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m6_p00.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N22m6_p00

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c10_13 : chk2 0 true (row.cornerPoly row.H1 0 ⟨481037265367, 23887697828, 0, 0⟩) = true := by decide +kernel
theorem c10_14 : chk2 0 true (row.cornerPoly row.H1 0 ⟨504924963195, 11943848914, 0, 0⟩) = true := by decide +kernel
theorem c10_15 : chk2 0 true (row.cornerPoly row.H1 0 ⟨516868812109, 5971924457, 0, 0⟩) = true := by decide +kernel
theorem c10_16 : chk2 1 true (row.cornerPoly row.H1 0 ⟨522840736566, 5971924458, 0, 1⟩) = true := by decide +kernel
theorem c12_0 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨(-1000000000000), 1553001000000, 0, 0⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N22m6_p00
