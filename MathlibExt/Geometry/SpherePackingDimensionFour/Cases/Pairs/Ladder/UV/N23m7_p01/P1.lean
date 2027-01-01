/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m7_p01.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N23m7_p01

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c12_1 : chk2 1 true (row.cornerPoly row.H1 row.H2 ⟨(-175209500000), 412395250000, 0, 1⟩) = true := by decide +kernel
theorem c12_2 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨237185750000, 103098812500, 0, 0⟩) = true := by decide +kernel
theorem c12_3 : chk2 1 true (row.cornerPoly row.H1 row.H2 ⟨340284562500, 103098812500, 0, 1⟩) = true := by decide +kernel
theorem c12_4 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨443383375000, 206197625000, 0, 0⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N23m7_p01
