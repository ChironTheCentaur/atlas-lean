/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m3_p00.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N23m3_p00

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c02_7 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨(-426695225061), 191101591647, 0, 0⟩) = true := by decide +kernel
theorem c02_8 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨(-235593633414), 95550795823, 0, 1⟩) = true := by decide +kernel
theorem c02_9 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨(-140042837591), 95550795823, 0, 0⟩) = true := by decide +kernel
theorem c02_10 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨(-44492041768), 47775397911, 0, 0⟩) = true := by decide +kernel
theorem c02_11 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨3283356143, 47775397912, 0, 1⟩) = true := by decide +kernel
theorem c02_12 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨51058754055, 95550795824, 0, 0⟩) = true := by decide +kernel
theorem c02_13 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨146609549879, 191101591646, 0, 0⟩) = true := by decide +kernel
theorem c02_14 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨337711141525, 23887698955, 0, 0⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N23m3_p00
