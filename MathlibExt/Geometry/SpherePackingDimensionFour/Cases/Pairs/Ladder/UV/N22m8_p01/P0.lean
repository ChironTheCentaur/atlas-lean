/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m8_p01.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N22m8_p01

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c00_0 : chk2 0 true (row.cornerPoly 0 0 ⟨(-10000000000000000), 955507500000000, 0, 0⟩) = true := by decide +kernel
theorem c00_1 : chk2 1 true (row.cornerPoly 0 0 ⟨(-9044492500000000), 955507500000000, 0, 1⟩) = true := by decide +kernel
theorem c00_2 : chk2 0 true (row.cornerPoly 0 0 ⟨(-8088985000000000), 1911015000000000, 0, 0⟩) = true := by decide +kernel
theorem c00_3 : chk2 0 true (row.cornerPoly 0 0 ⟨(-6177970000000000), 3822030000000000, 0, 0⟩) = true := by decide +kernel
theorem c00_4 : chk2 1 true (row.cornerPoly 0 0 ⟨(-2355940000000000), 3822030000000000, 0, 1⟩) = true := by decide +kernel
theorem c00_5 : chk2 0 true (row.cornerPoly 0 0 ⟨1466090000000000, 1911015000000000, 0, 0⟩) = true := by decide +kernel
theorem c00_6 : chk2 0 true (row.cornerPoly 0 0 ⟨3377105000000000, 955507500000000, 0, 0⟩) = true := by decide +kernel
theorem c00_7 : chk2 1 true (row.cornerPoly 0 0 ⟨4332612500000000, 955507500000000, 0, 1⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N22m8_p01
