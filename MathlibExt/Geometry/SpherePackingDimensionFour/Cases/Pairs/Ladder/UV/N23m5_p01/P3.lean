/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m5_p01.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N23m5_p01

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c12_4 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨(-794295625000), 205704375000, 0, 0⟩) = true := by decide +kernel
theorem c12_5 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨(-588591250000), 411408750000, 0, 0⟩) = true := by decide +kernel
theorem c12_6 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨(-177182500000), 411408750000, 0, 0⟩) = true := by decide +kernel
theorem c12_7 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨234226250000, 102852187500, 0, 0⟩) = true := by decide +kernel
theorem c12_8 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨337078437500, 51426093750, 0, 0⟩) = true := by decide +kernel
theorem c12_9 : chk2 1 true (row.cornerPoly row.H1 row.H2 ⟨388504531250, 51426093750, 0, 1⟩) = true := by decide +kernel
theorem c12_10 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨439930625000, 205704375000, 0, 0⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N23m5_p01
