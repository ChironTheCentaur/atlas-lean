/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m6_p01.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N22m6_p01

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c00_0 : chk2 1 true (row.cornerPoly 0 0 ⟨(-1000000000000), 191101500000, 0, 1⟩) = true := by decide +kernel
theorem c00_1 : chk2 0 true (row.cornerPoly 0 0 ⟨(-808898500000), 191101500000, 0, 0⟩) = true := by decide +kernel
theorem c00_2 : chk2 0 true (row.cornerPoly 0 0 ⟨(-617797000000), 382203000000, 0, 0⟩) = true := by decide +kernel
theorem c00_3 : chk2 1 true (row.cornerPoly 0 0 ⟨(-235594000000), 764406000000, 0, 1⟩) = true := by decide +kernel
theorem c02_0 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨(-1000000000000), 50664087127, 0, 1⟩) = true := by decide +kernel
theorem c02_1 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨(-949335912873), 50664087128, 0, 0⟩) = true := by decide +kernel
theorem c02_2 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨(-898671825745), 101328174255, 0, 0⟩) = true := by decide +kernel
theorem c02_3 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨(-797343651490), 202656348510, 0, 0⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N22m6_p01
