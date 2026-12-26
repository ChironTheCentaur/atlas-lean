/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m3_p00.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N23m3_p00

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c00_16 : chk2 0 true (row.cornerPoly 0 0 ⟨406250000000, 93750000000, 0, 0⟩) = true := by decide +kernel
theorem c02_0 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨(-1000000000000), 191101591646, 0, 0⟩) = true := by decide +kernel
theorem c02_1 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨(-808898408354), 23887698955, 0, 1⟩) = true := by decide +kernel
theorem c02_2 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨(-785010709399), 23887698956, 0, 0⟩) = true := by decide +kernel
theorem c02_3 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨(-761123010443), 47775397912, 0, 0⟩) = true := by decide +kernel
theorem c02_4 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨(-713347612531), 95550795824, 0, 0⟩) = true := by decide +kernel
theorem c02_5 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨(-617796816707), 95550795823, 0, 0⟩) = true := by decide +kernel
theorem c02_6 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨(-522246020884), 95550795823, 0, 1⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N23m3_p00
