/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m8_p00.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N22m8_p00

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c02_14 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨146609503033, 382203167678, 0, 0⟩) = true := by decide +kernel
theorem c10_0 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-1000000000000), 2985962247, 0, 1⟩) = true := by decide +kernel
theorem c10_1 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-997014037753), 2985962247, 0, 0⟩) = true := by decide +kernel
theorem c10_2 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-994028075506), 5971924495, 0, 0⟩) = true := by decide +kernel
theorem c10_3 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-988056151011), 11943848990, 0, 0⟩) = true := by decide +kernel
theorem c10_4 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-976112302021), 23887697980, 0, 0⟩) = true := by decide +kernel
theorem c10_5 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-952224604041), 47775395960, 0, 0⟩) = true := by decide +kernel
theorem c10_6 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-904449208081), 47775395959, 0, 1⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N22m8_p00
