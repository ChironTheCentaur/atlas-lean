/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m3_p00.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N23m3_p00

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c10_3 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-761123010443), 47775397912, 0, 0⟩) = true := by decide +kernel
theorem c10_4 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-713347612531), 95550795824, 0, 0⟩) = true := by decide +kernel
theorem c10_5 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-617796816707), 95550795823, 0, 0⟩) = true := by decide +kernel
theorem c10_6 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-522246020884), 95550795823, 0, 1⟩) = true := by decide +kernel
theorem c10_7 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-426695225061), 191101591647, 0, 0⟩) = true := by decide +kernel
theorem c10_8 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-235593633414), 95550795823, 0, 1⟩) = true := by decide +kernel
theorem c10_9 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-140042837591), 95550795823, 0, 0⟩) = true := by decide +kernel
theorem c10_10 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-44492041768), 47775397911, 0, 0⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N23m3_p00
