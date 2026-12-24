/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m8_p00.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N23m8_p00

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c12_9 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨164750750000, 194125125000, 0, 0⟩) = true := by decide +kernel
theorem c12_10 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨358875875000, 97062562500, 0, 0⟩) = true := by decide +kernel
theorem c12_11 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨455938437500, 48531281250, 0, 0⟩) = true := by decide +kernel
theorem c12_12 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨504469718750, 24265640625, 0, 0⟩) = true := by decide +kernel
theorem c12_13 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨528735359375, 12132820312, 0, 0⟩) = true := by decide +kernel
theorem c12_14 : chk2 1 true (row.cornerPoly row.H1 row.H2 ⟨540868179687, 12132820313, 0, 1⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N23m8_p00
